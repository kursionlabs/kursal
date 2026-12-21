/* What the C `main` of an executable calls: start-up, which readies the
 * standard descriptors, SIGPIPE and SIGCHLD; and the process's hash seed,
 * drawn the first time it is read. */
#include "common.h"
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/random.h>
#endif

/* The process's hash seed, drawn from the operating system the first time
 * it is read (`hash_seed_once`) and never changed after. */
static uint64_t hash_seed[2];

static pthread_once_t hash_seed_once = PTHREAD_ONCE_INIT;

/* Readies the process for an executable's Kursal code; the C `main` the
 * compiler writes for `kursal build` calls it before anything else. Each of
 * the standard descriptors 0, 1 and 2 the process started without is opened
 * on /dev/null, so no file the program opens later takes its number and
 * receives what `print`, `eprint` or `stdin` mean for the standard
 * streams; the process aborts when one cannot be opened. SIGPIPE is ignored,
 * so a write to a closed pipe fails with EPIPE, which the output functions
 * return, instead of ending the process (`kur_libc_process_spawn` gives
 * children the default back). Standard output buffers in static storage, by
 * line on a terminal (`kur_libc_stream_start`); standard error stays
 * unbuffered. */
void kur_libc_process_start(void) {
    for (int fd = 0; fd < 3; fd++) {
        if (fcntl(fd, F_GETFD) == -1 && errno == EBADF) {
            /* The lowest free number: `fd`, since 0 to fd - 1 are open. */
            if (open("/dev/null", O_RDWR) != fd) abort();
        }
    }
    kur_libc_stream_start();
    signal(SIGPIPE, SIG_IGN);
    /* A parent may have left SIGCHLD ignored, or set SA_NOCLDWAIT, both of
     * which `execve` keeps: the kernel would then reap children by itself,
     * and a `std::process::Child!`'s pid could name another process by the
     * time it is waited for or signalled. The default action reaps nothing. */
    struct sigaction child = {0};
    child.sa_handler = SIG_DFL;
    sigemptyset(&child.sa_mask);
    if (sigaction(SIGCHLD, &child, NULL) != 0) abort();
}

/* Draws the hash seed's 16 bytes with `getentropy`; the process aborts,
 * saying why, when the operating system has none to give. */
static void draw_hash_seed(void) {
    if (getentropy(hash_seed, sizeof hash_seed) != 0) {
        fputs("error: the operating system gave no entropy for the hash seed\n", stderr);
        abort();
    }
}

/* Word `word` (0 or 1) of the process's hash seed, `std::process::hash_seed`.
 * The first read draws it, so a program that never hashes never asks the
 * operating system for entropy, which may block early in boot or be denied
 * by a sandbox. `pthread_once` draws it exactly once: a thread that reads it
 * while another draws it waits for the seed, and every later read is a
 * load. */
uint64_t kur_libc_process_hash_seed(uint32_t word) {
    if (pthread_once(&hash_seed_once, draw_hash_seed) != 0) abort();
    return hash_seed[word & 1u];
}
