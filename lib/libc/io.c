/* Descriptors and errors: `std::io`'s reads, writes, opens and closes, the
 * standard streams through the C library's, and the description and kind
 * of an errno. */
#include "common.h"
#include <fcntl.h>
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

/* The kind of errno `code`, numbered as `std::io::ErrorKind` orders its
 * variants from 1, so that no host's errno numbers are written in Kursal
 * code: 1 NotFound, 2 PermissionDenied, 3 AlreadyExists, 4 IsADirectory,
 * 5 NotADirectory, 6 DirectoryNotEmpty, 7 InvalidInput, 8 BrokenPipe,
 * 9 Interrupted, 10 WouldBlock, 11 TimedOut, 12 Busy, 13 StorageFull,
 * 14 OutOfMemory, 15 Unsupported; 0 for any other. */
int32_t kur_libc_error_kind(int32_t code) {
    switch (code) {
    case ENOENT: return 1;
    case EACCES: case EPERM: return 2;
    case EEXIST: return 3;
    case EISDIR: return 4;
    case ENOTDIR: return 5;
    case ENOTEMPTY: return 6;
    case EINVAL: return 7;
    case EPIPE: return 8;
    case EINTR: return 9;
    case EAGAIN: return 10;
#if EWOULDBLOCK != EAGAIN
    case EWOULDBLOCK: return 10;
#endif
    case ETIMEDOUT: return 11;
    case EBUSY: return 12;
    case ENOSPC: return 13;
    case ENOMEM: return 14;
    case ENOSYS: return 15;
#if ENOTSUP != ENOSYS
    case ENOTSUP: return 15;
#endif
    default: return 0;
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

/* The standard streams, by the descriptor number Kursal names them with:
 * C's `stdin`, `stdout` (1) and `stderr` (2). Their buffering is the C
 * library's: `std::io` keeps no buffer of its own for them. */
static FILE *output_stream(int32_t which) {
    return which == 2 ? stderr : stdout;
}

/* The errno of a failed stdio call, EIO when the C library set none, with
 * the stream's sticky error cleared so that the next call starts afresh. */
static int32_t stream_failure(FILE *f) {
    int e = errno ? errno : EIO;
    clearerr(f);
    return e;
}

/* Writes `buf[0..len)` to standard output (1) or error (2), into the C
 * library's buffer: 0, or the errno. */
int32_t kur_libc_stream_write(int32_t which, const uint8_t *buf, uintptr_t len) {
    FILE *f = output_stream(which);
    errno = 0;
    if (len != 0 && fwrite(buf, 1, len, f) != len) return stream_failure(f);
    return 0;
}

/* Writes one byte to standard output (1) or error (2): 0, or the errno. */
int32_t kur_libc_stream_write_byte(int32_t which, uint8_t byte) {
    FILE *f = output_stream(which);
    errno = 0;
    if (putc(byte, f) == EOF) return stream_failure(f);
    return 0;
}

/* Writes what the C library holds for standard output (1) or error (2):
 * 0, or the errno. */
int32_t kur_libc_stream_flush(int32_t which) {
    FILE *f = output_stream(which);
    errno = 0;
    if (fflush(f) != 0) return stream_failure(f);
    return 0;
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
