/* Descriptors and errors: `std::io`'s reads, writes, opens and closes, the
 * standard streams (input through the C library's, output by descriptor),
 * and the description and kind of an errno. */
#include "common.h"
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>

/* The C library's description of errno `code`, as `strerror` gives it, into
 * `out`: how many bytes, at most `cap`, and no NUL. Thread-safe: it reads
 * through `strerror_r`, the GNU form under glibc (which returns the text)
 * and the POSIX one elsewhere (which fills the buffer). */
uintptr_t kur_libc_error_message(int32_t code, uint8_t *out, uintptr_t cap) {
    char text[256];
#if defined(__GLIBC__) && defined(_GNU_SOURCE)
    const char *description = strerror_r(code, text, sizeof text);
#else
    const char *description = strerror_r(code, text, sizeof text) == 0 ? text : "Unknown error";
#endif
    size_t n = strlen(description);
    if (n > cap) n = cap;
    memcpy(out, description, n);
    return n;
}

/* The kinds of errno, as `libc::io`'s `KIND_` constants number them; the
 * two lists are this package's and change together. */
#define KIND_OTHER 0
#define KIND_NOT_FOUND 1
#define KIND_PERMISSION_DENIED 2
#define KIND_ALREADY_EXISTS 3
#define KIND_IS_A_DIRECTORY 4
#define KIND_NOT_A_DIRECTORY 5
#define KIND_DIRECTORY_NOT_EMPTY 6
#define KIND_INVALID_INPUT 7
#define KIND_BROKEN_PIPE 8
#define KIND_INTERRUPTED 9
#define KIND_WOULD_BLOCK 10
#define KIND_TIMED_OUT 11
#define KIND_BUSY 12
#define KIND_STORAGE_FULL 13
#define KIND_OUT_OF_MEMORY 14
#define KIND_UNSUPPORTED 15

/* The kind of errno `code`, so that no host's errno numbers are written in
 * Kursal code; KIND_OTHER for any other. */
int32_t kur_libc_error_kind(int32_t code) {
    switch (code) {
    case ENOENT: return KIND_NOT_FOUND;
    case EACCES: case EPERM: return KIND_PERMISSION_DENIED;
    case EEXIST: return KIND_ALREADY_EXISTS;
    case EISDIR: return KIND_IS_A_DIRECTORY;
    case ENOTDIR: return KIND_NOT_A_DIRECTORY;
    case ENOTEMPTY: return KIND_DIRECTORY_NOT_EMPTY;
    case EINVAL: return KIND_INVALID_INPUT;
    case EPIPE: return KIND_BROKEN_PIPE;
    case EINTR: return KIND_INTERRUPTED;
    case EAGAIN: return KIND_WOULD_BLOCK;
#if EWOULDBLOCK != EAGAIN
    case EWOULDBLOCK: return KIND_WOULD_BLOCK;
#endif
    case ETIMEDOUT: return KIND_TIMED_OUT;
    case EBUSY: return KIND_BUSY;
    case ENOSPC: return KIND_STORAGE_FULL;
    case ENOMEM: return KIND_OUT_OF_MEMORY;
    case ENOSYS: return KIND_UNSUPPORTED;
#if ENOTSUP != ENOSYS
    case ENOTSUP: return KIND_UNSUPPORTED;
#endif
    default: return KIND_OTHER;
    }
}

/* A fresh descriptor on success; negative errno on failure. */
int32_t kur_libc_fs_open_read(const uint8_t *path, uintptr_t len) {
    int bad = text_ok(path, len);
    if (bad) return -bad;
    int fd = open((const char *)path, O_RDONLY | O_CLOEXEC);
    return fd < 0 ? -errno : fd;
}

/* Creates the file or empties it, for writing: a fresh descriptor on
 * success, negative errno on failure. A new file gets mode 0644, less the
 * umask. */
int32_t kur_libc_fs_create(const uint8_t *path, uintptr_t len) {
    int bad = text_ok(path, len);
    if (bad) return -bad;
    int fd = open((const char *)path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0644);
    return fd < 0 ? -errno : fd;
}

/* read(2), retried while a signal interrupts it: the count, 0 at EOF, or a
 * negative errno. */
intptr_t kur_libc_fs_read(int32_t fd, uint8_t *buf, uintptr_t len) {
    ssize_t n;
    do n = read(fd, buf, len); while (n < 0 && errno == EINTR);
    return n < 0 ? -(intptr_t)errno : (intptr_t)n;
}

/* write(2), retried while a signal interrupts it: the count or a negative
 * errno. */
intptr_t kur_libc_fs_write(int32_t fd, const uint8_t *buf, uintptr_t len) {
    ssize_t n;
    do n = write(fd, buf, len); while (n < 0 && errno == EINTR);
    return n < 0 ? -(intptr_t)errno : (intptr_t)n;
}

/* close(2): 0 or errno. Not retried on EINTR: Linux has released the
 * descriptor by then, and a retry could close one another thread opened. */
int32_t kur_libc_fs_close(int32_t fd) {
    return close(fd) == 0 ? 0 : errno;
}

/* The size of the regular file open on `fd`, in `*size` (64 bits, as a
 * file can outgrow the address space): 0, or the errno: EISDIR for a
 * directory, EINVAL for anything else that is not a regular file. */
int32_t kur_libc_fs_regular_size(int32_t fd, uint64_t *size) {
    struct stat info;
    if (fstat(fd, &info) != 0) return errno;
    if (S_ISDIR(info.st_mode)) return EISDIR;
    if (!S_ISREG(info.st_mode)) return EINVAL;
    *size = info.st_size < 0 ? 0 : (uint64_t)info.st_size;
    return 0;
}

/* How many bytes reading `fd` to its end is likely to give, for a buffer
 * to hold them: a regular file's size, 0 for a pipe, device or socket,
 * whose size says nothing about it; or a negative errno: EISDIR for a
 * directory, EFBIG for a size an intptr_t cannot hold. */
intptr_t kur_libc_fs_size_hint(int32_t fd) {
    struct stat info;
    if (fstat(fd, &info) != 0) return -(intptr_t)errno;
    if (S_ISDIR(info.st_mode)) return -(intptr_t)EISDIR;
    if (!S_ISREG(info.st_mode)) return 0;
    if (info.st_size < 0 || (uintmax_t)info.st_size > (uintmax_t)INTPTR_MAX) return -(intptr_t)EFBIG;
    return (intptr_t)info.st_size;
}

/* Standard output (1) and error (2), written by descriptor rather than
 * through the C library's `stdout` and `stderr`. Standard error is
 * unbuffered: each write goes out at once. Standard output gathers in one
 * buffer in static storage, so printing allocates nothing, shared by every
 * thread and every `Output!` under a lock, so bytes come out in the order
 * they were written whichever writer or thread wrote them, and no one write
 * lands inside another. The lock is skipped while the process has only the
 * one thread (`one_thread`). It goes out when the buffer fills, at each `flush`
 * (`std::io` flushes at the end of every `print` and `Output!`), when the
 * program exits, before a read of standard input when it is by line, and,
 * on a terminal, at each newline. */
static struct {
    pthread_mutex_t lock;
    uintptr_t len;
    uint8_t bytes[8192];
} stdout_pending = { PTHREAD_MUTEX_INITIALIZER, 0, {0} };

/* Whether the process has only its first thread, so no lock is needed:
 * under glibc, its `__libc_single_threaded`, which stays true until any
 * thread is created, by Kursal or by foreign code, and is false before the
 * second thread runs; elsewhere, never assumed. */
#if defined(__GLIBC__) && (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 32))
#include <sys/single_threaded.h>
static inline int one_thread(void) { return __libc_single_threaded; }
#else
static inline int one_thread(void) { return 0; }
#endif

/* Whether standard output goes out at each newline: on a terminal, as the
 * C library buffers it there. Set once by `kur_libc_stream_start`, before
 * any thread but the first runs. */
static int stdout_by_line;

void kur_libc_stream_start(void) {
    stdout_by_line = isatty(1);
}

/* Writes all of `buf[0..len)` to descriptor `fd`, again after a signal or
 * a short write: 0, or the errno. */
static int32_t write_out(int fd, const uint8_t *buf, uintptr_t len) {
    while (len != 0) {
        ssize_t n = write(fd, buf, len);
        if (n < 0) {
            if (errno == EINTR) continue;
            return errno ? errno : EIO;
        }
        buf += n;
        len -= (uintptr_t)n;
    }
    return 0;
}

/* Writes what standard output holds, and empties it whether or not the
 * write succeeds, with its lock held or with one thread: 0, or the errno. */
static int32_t drain_locked(void) {
    uintptr_t n = stdout_pending.len;
    stdout_pending.len = 0;
    return write_out(1, stdout_pending.bytes, n);
}

int32_t kur_libc_stdout_drain(void) {
    if (one_thread()) return drain_locked();
    pthread_mutex_lock(&stdout_pending.lock);
    int32_t e = drain_locked();
    pthread_mutex_unlock(&stdout_pending.lock);
    return e;
}

/* Writes what standard output holds, as a trap stops the process: only if
 * its lock is free, since the thread that holds it may never let it go (the
 * trap may even be on that thread, though no Kursal code runs inside it). */
void kur_libc_stdout_try_drain(void) {
    if (one_thread()) {
        drain_locked();
    } else if (pthread_mutex_trylock(&stdout_pending.lock) == 0) {
        drain_locked();
        pthread_mutex_unlock(&stdout_pending.lock);
    }
}

/* Puts `buf[0..len)` in standard output's buffer, with its lock held or
 * with one thread: 0, or
 * the errno of a write that failed. A run at least as long as the buffer is
 * written where it lies, after what the buffer holds. */
static int32_t gather_locked(const uint8_t *buf, uintptr_t len) {
    uintptr_t room = sizeof stdout_pending.bytes - stdout_pending.len;
    if (len >= room) {
        int32_t e = drain_locked();
        if (e != 0) return e;
        if (len >= sizeof stdout_pending.bytes) return write_out(1, buf, len);
    }
    memcpy(stdout_pending.bytes + stdout_pending.len, buf, len);
    stdout_pending.len += len;
    if (stdout_by_line && memchr(buf, '\n', len)) return drain_locked();
    return 0;
}

/* Writes `buf[0..len)` to standard output (1), into its buffer, or to
 * standard error (2): 0, or the errno of a write that failed. */
int32_t kur_libc_stream_write(int32_t which, const uint8_t *buf, uintptr_t len) {
    if (which == 2) return write_out(2, buf, len);
    if (one_thread()) return gather_locked(buf, len);
    pthread_mutex_lock(&stdout_pending.lock);
    int32_t e = gather_locked(buf, len);
    pthread_mutex_unlock(&stdout_pending.lock);
    return e;
}

/* Puts one byte in standard output's buffer, with its lock held or with
 * one thread: 0, or the errno of a write that failed. */
static int32_t gather_byte_locked(uint8_t byte) {
    if (stdout_pending.len == sizeof stdout_pending.bytes) {
        int32_t e = drain_locked();
        if (e != 0) return e;
    }
    stdout_pending.bytes[stdout_pending.len++] = byte;
    if (stdout_by_line && byte == '\n') return drain_locked();
    return 0;
}

/* Writes one byte to standard output (1) or error (2): 0, or the errno. */
int32_t kur_libc_stream_write_byte(int32_t which, uint8_t byte) {
    if (which == 2) return write_out(2, &byte, 1);
    if (one_thread()) return gather_byte_locked(byte);
    pthread_mutex_lock(&stdout_pending.lock);
    int32_t e = gather_byte_locked(byte);
    pthread_mutex_unlock(&stdout_pending.lock);
    return e;
}

/* Writes what standard output (1) holds; standard error (2) holds nothing.
 * 0, or the errno. */
int32_t kur_libc_stream_flush(int32_t which) {
    return which == 2 ? 0 : kur_libc_stdout_drain();
}

/* The errno of a failed stdio read, EIO when the C library set none, with
 * the stream's sticky error cleared so that the next call starts afresh. */
static int32_t stream_failure(FILE *f) {
    int e = errno ? errno : EIO;
    clearerr(f);
    return e;
}

/* The errno of a failed read of standard input that came after some bytes:
 * the read returns those bytes, and the next one reports it. Only touched
 * with `stdin` locked. */
static int32_t stdin_pending;

/* The end of a read of standard input that took `n` bytes, with `stdin`
 * locked: `n`, or after a failure the negative errno, or `n` again with the
 * errno kept for the next read when `n` bytes came before it. */
static intptr_t stdin_result(uintptr_t n) {
    if (!ferror(stdin)) return (intptr_t)n;
    int32_t e = stream_failure(stdin);
    if (n == 0) return -(intptr_t)e;
    stdin_pending = e;
    return (intptr_t)n;
}

/* Reads standard input into `buf`, at most `len` bytes, stopping after a
 * newline: the count, which ends in the newline when one was read, 0 at the
 * end of the input (or for a `len` of 0), or a negative errno. Bytes the C
 * library reads ahead stay in its buffer for the next read; a failure after
 * some bytes returns them, and the next read reports it. */
intptr_t kur_libc_stdin_read_line(uint8_t *buf, uintptr_t len) {
    uintptr_t n = 0;
    /* A prompt on a terminal is out before the read waits, as the C library
     * flushes its line-buffered streams. */
    if (stdout_by_line) kur_libc_stdout_drain();
    flockfile(stdin);
    if (stdin_pending != 0) {
        int32_t e = stdin_pending;
        stdin_pending = 0;
        funlockfile(stdin);
        return -(intptr_t)e;
    }
    errno = 0;
    while (n < len) {
        int c = getc_unlocked(stdin);
        if (c == EOF) break;
        buf[n++] = (uint8_t)c;
        if (c == '\n') break;
    }
    intptr_t result = stdin_result(n);
    funlockfile(stdin);
    return result;
}

/* Reads standard input into `buf` until `len` bytes or the end: the count,
 * fewer only at the end of the input or before a failure, which the next
 * read reports; or a negative errno. */
intptr_t kur_libc_stdin_read(uint8_t *buf, uintptr_t len) {
    if (stdout_by_line) kur_libc_stdout_drain();
    flockfile(stdin);
    if (stdin_pending != 0) {
        int32_t e = stdin_pending;
        stdin_pending = 0;
        funlockfile(stdin);
        return -(intptr_t)e;
    }
    errno = 0;
    size_t n = fread(buf, 1, len, stdin);
    intptr_t result = stdin_result(n);
    funlockfile(stdin);
    return result;
}
