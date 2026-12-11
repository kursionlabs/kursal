/* What the C `main` of an executable calls: start-up, which readies the
 * standard descriptors, SIGPIPE, SIGCHLD and the hash seed, and the report of an
 * error the entry returned; and the hash seed start-up drew. */
#include "common.h"
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/random.h>
#endif

/* The process's hash seed, which `kur_libc_process_start` draws from the
 * operating system before any Kursal code runs and nothing changes after,
 * so threads read it without a lock. */
static uint64_t hash_seed[2];

/* The C library's buffer for standard output. */
static char stdout_buffer[BUFSIZ];
static int hash_seed_drawn;

/* Readies the process for an executable's Kursal code; the C `main` the
 * compiler writes for `kursal build` calls it before anything else. Each of
 * the standard descriptors 0, 1 and 2 the process started without is opened
 * on /dev/null, so no file the program opens later takes its number and
 * receives what `print`, `eprint` or `stdin` mean for the standard
 * streams; the process aborts when one cannot be opened. SIGPIPE is ignored,
 * so a write to a closed pipe fails with EPIPE, which the output functions
 * return, instead of ending the process (`kur_libc_process_spawn` gives
 * children the default back). Standard output buffers in static storage;
 * standard error stays unbuffered. The hash seed's 16 bytes are drawn with
 * `getentropy`; the process aborts when the operating system has none to
 * give. */
void kur_libc_process_start(void) {
    for (int fd = 0; fd < 3; fd++) {
        if (fcntl(fd, F_GETFD) == -1 && errno == EBADF) {
            /* The lowest free number: `fd`, since 0 to fd - 1 are open. */
            if (open("/dev/null", O_RDWR) != fd) abort();
        }
    }
    /* Standard output buffers in static storage, so printing never
     * allocates, in the C library's mode: by line on a terminal, fully
     * otherwise; `std::io` flushes at the end of each `print` and
     * `Output!`. Standard error keeps the C library's default, unbuffered,
     * so what is written to it is out at once. */
    setvbuf(stdout, stdout_buffer, isatty(1) ? _IOLBF : _IOFBF, sizeof stdout_buffer);
    signal(SIGPIPE, SIG_IGN);
    /* A parent may have left SIGCHLD ignored, or set SA_NOCLDWAIT, both of
     * which `execve` keeps: the kernel would then reap children by itself,
     * and a `std::process::Child!`'s pid could name another process by the
     * time it is waited for or signalled. The default action reaps nothing. */
    struct sigaction child = {0};
    child.sa_handler = SIG_DFL;
    sigemptyset(&child.sa_mask);
    if (sigaction(SIGCHLD, &child, NULL) != 0) abort();
    if (getentropy(hash_seed, sizeof hash_seed) != 0) abort();
    hash_seed_drawn = 1;
}

/* Word `word` (0 or 1) of the process's hash seed, `std::process::hash_seed`.
 * The process aborts, saying why, when `kur_libc_process_start` has not
 * drawn the seed: a program whose C `main` is not the one `kursal build`
 * writes calls it first. */
uint64_t kur_libc_process_hash_seed(uint32_t word) {
    if (!hash_seed_drawn) {
        fputs("error: the hash seed is read before kur_libc_process_start drew it\n", stderr);
        abort();
    }
    return hash_seed[word & 1u];
}

/* Reports the `std::io::Error` an executable's entry returned, its errno
 * `code`, on stderr: `error: ` and the C library's description of the
 * errno, then the errno itself, as `error: No such file or directory
 * (error 2)`. The C `main` the compiler writes for an entry returning
 * `Result[(), std::io::Error]` calls it before exiting with status 1. */
void kur_libc_process_report_error(int32_t code) {
    /* `strerror` may share a buffer between threads, and other threads may
     * still run here, so the description is read thread-safely. */
    uint8_t text[256];
    uintptr_t n = kur_libc_error_message(code, text, sizeof text);
    fprintf(stderr, "error: %.*s (error %d)\n", (int)n, (const char *)text, (int)code);
}
