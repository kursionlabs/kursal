/* Locks, for `libc::sync`: a binary lock any thread may release. */
#include "common.h"
#include <stdlib.h>

/* Read immediately after a failed `kur_libc_sync_lock_new` or
 * `kur_libc_sync_cond_new`. */
int32_t kur_libc_sync_error(void) { return errno; }

#ifdef __linux__

/* On Linux, a lock is one futex word, and so is a condition. A futex has no
 * owner, so any thread may release the lock, which the Kursal side needs:
 * `std::sync::Held!` is a value like any other and may move to another
 * thread before it is given back. */
#include <limits.h>
#include <linux/futex.h>
#include <stdatomic.h>
#include <sys/syscall.h>
#include <unistd.h>

/* Sleeps while `*word` is `expected`. Returns on a wake, at once when the
 * word already differs, or spuriously (a signal): callers recheck. */
static void futex_wait(_Atomic uint32_t *word, uint32_t expected) {
    syscall(SYS_futex, word, FUTEX_WAIT_PRIVATE, expected, NULL, NULL, 0);
}

/* Wakes up to `count` threads sleeping on `word`. */
static void futex_wake(_Atomic uint32_t *word, int count) {
    syscall(SYS_futex, word, FUTEX_WAKE_PRIVATE, count, NULL, NULL, 0);
}

/* A hint to the processor that this thread is spinning. */
static inline void spin_hint(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield");
#endif
}

/* The lock's word: FREE; HELD, with no thread asleep waiting for it; or
 * CONTENDED, held, with threads that may be asleep, so its release wakes
 * one. Taking it is an acquire and freeing it a release, which orders every
 * write made before a release before the next taking. */
enum { FREE = 0, HELD = 1, CONTENDED = 2 };

typedef struct {
    _Atomic uint32_t state;
} kur_lock;

uint8_t *kur_libc_sync_lock_new(void) {
    kur_lock *lock = malloc(sizeof *lock);
    if (!lock) { errno = ENOMEM; return NULL; }
    atomic_init(&lock->state, FREE);
    return (uint8_t *)lock;
}

/* Takes the lock as CONTENDED, sleeping until it is free: for a thread that
 * has found it held, and for a woken condition waiter, which cannot tell
 * whether others sleep on the lock and so must wake one when it frees it. */
static void lock_contended(kur_lock *lock) {
    while (atomic_exchange_explicit(&lock->state, CONTENDED, memory_order_acquire) != FREE)
        futex_wait(&lock->state, CONTENDED);
}

/* Waits until the lock is free and takes it: 0. A thread that finds it held
 * spins a while first, as long as nobody sleeps on it, since a holder
 * usually frees it soon and a sleep costs two system calls. */
int32_t kur_libc_sync_lock_acquire(uint8_t *handle) {
    kur_lock *lock = (kur_lock *)handle;
    uint32_t state = FREE;
    if (atomic_compare_exchange_strong_explicit(&lock->state, &state, HELD,
                                                memory_order_acquire, memory_order_relaxed))
        return 0;
    for (int spins = 0; spins < 100 && state == HELD; spins++) {
        spin_hint();
        state = atomic_load_explicit(&lock->state, memory_order_relaxed);
        if (state == FREE &&
            atomic_compare_exchange_weak_explicit(&lock->state, &state, HELD,
                                                  memory_order_acquire, memory_order_relaxed))
            return 0;
    }
    lock_contended(lock);
    return 0;
}

/* Takes the lock if it is free: 1 when it did, 0 when it is held. */
int32_t kur_libc_sync_lock_try(uint8_t *handle) {
    kur_lock *lock = (kur_lock *)handle;
    uint32_t state = FREE;
    return atomic_compare_exchange_strong_explicit(&lock->state, &state, HELD,
                                                   memory_order_acquire, memory_order_relaxed);
}

/* Frees the lock, and wakes one waiter if any may sleep: 0. */
int32_t kur_libc_sync_lock_release(uint8_t *handle) {
    kur_lock *lock = (kur_lock *)handle;
    if (atomic_exchange_explicit(&lock->state, FREE, memory_order_release) == CONTENDED)
        futex_wake(&lock->state, 1);
    return 0;
}

/* Frees the lock's memory. */
void kur_libc_sync_lock_free(uint8_t *handle) {
    free(handle);
}

/* A condition is a sequence number every notify advances. A waiter reads it
 * while it still holds the lock, then frees the lock and sleeps only while
 * the number is unchanged: a notify that follows a change made under the
 * lock comes after that reading, so it either finds the waiter asleep or
 * stops it from sleeping. Either way none is lost. Wrapping all the way
 * round while a waiter is between the two would lose its wake, which takes
 * 2^32 notifies in that gap. */
typedef struct {
    _Atomic uint32_t seq;
} kur_cond;

uint8_t *kur_libc_sync_cond_new(void) {
    kur_cond *cond = malloc(sizeof *cond);
    if (!cond) { errno = ENOMEM; return NULL; }
    atomic_init(&cond->seq, 0);
    return (uint8_t *)cond;
}

/* Frees the held lock and sleeps on the condition, losing no notify between
 * the two; once woken, takes the lock again: 0. */
int32_t kur_libc_sync_cond_wait(uint8_t *cond_handle, uint8_t *lock_handle) {
    kur_cond *cond = (kur_cond *)cond_handle;
    kur_lock *lock = (kur_lock *)lock_handle;
    uint32_t seq = atomic_load_explicit(&cond->seq, memory_order_relaxed);
    kur_libc_sync_lock_release(lock_handle);
    futex_wait(&cond->seq, seq);
    lock_contended(lock);
    return 0;
}

/* Wakes one thread waiting on the condition, or all of them (`all`): 0.
 * Takes no lock. */
int32_t kur_libc_sync_cond_notify(uint8_t *cond_handle, uint8_t all) {
    kur_cond *cond = (kur_cond *)cond_handle;
    atomic_fetch_add_explicit(&cond->seq, 1, memory_order_relaxed);
    futex_wake(&cond->seq, all ? INT_MAX : 1);
    return 0;
}

/* Frees the condition's memory. */
void kur_libc_sync_cond_free(uint8_t *cond_handle) {
    free(cond_handle);
}

#else

/* Elsewhere, over pthreads. A pthread mutex must be unlocked by the thread
 * that locked it, but the Kursal side lets a held lock pass to another
 * thread. So `held` is the lock, and `m` guards only `held`: each call
 * below holds `m` for its own duration, on its own thread, and releases it
 * before it returns. `c` wakes the threads waiting for `held` to clear.
 * Acquiring and releasing both go through `m`, which orders every write
 * made before a release before the next acquire. */
#include <pthread.h>
#include <stdbool.h>

typedef struct {
    pthread_mutex_t m;
    pthread_cond_t c;
    bool held;
} kur_lock;

uint8_t *kur_libc_sync_lock_new(void) {
    kur_lock *lock = malloc(sizeof *lock);
    if (!lock) { errno = ENOMEM; return NULL; }
    int status = pthread_mutex_init(&lock->m, NULL);
    if (status != 0) { free(lock); errno = status; return NULL; }
    status = pthread_cond_init(&lock->c, NULL);
    if (status != 0) { pthread_mutex_destroy(&lock->m); free(lock); errno = status; return NULL; }
    lock->held = false;
    return (uint8_t *)lock;
}

/* Waits until the lock is free and takes it: 0, or the errno. */
int32_t kur_libc_sync_lock_acquire(uint8_t *handle) {
    kur_lock *lock = (kur_lock *)handle;
    int status = pthread_mutex_lock(&lock->m);
    if (status != 0) return status;
    while (lock->held) {
        status = pthread_cond_wait(&lock->c, &lock->m);
        if (status != 0) { pthread_mutex_unlock(&lock->m); return status; }
    }
    lock->held = true;
    return pthread_mutex_unlock(&lock->m);
}

/* Takes the lock if it is free: 1 when it did, 0 when it is held, or the
 * negated errno. */
int32_t kur_libc_sync_lock_try(uint8_t *handle) {
    kur_lock *lock = (kur_lock *)handle;
    int status = pthread_mutex_lock(&lock->m);
    if (status != 0) return -status;
    bool took = !lock->held;
    lock->held = true;
    status = pthread_mutex_unlock(&lock->m);
    if (status != 0) return -status;
    return took ? 1 : 0;
}

/* Frees the lock and wakes one waiter: 0, or the errno. */
int32_t kur_libc_sync_lock_release(uint8_t *handle) {
    kur_lock *lock = (kur_lock *)handle;
    int status = pthread_mutex_lock(&lock->m);
    if (status != 0) return status;
    lock->held = false;
    status = pthread_cond_signal(&lock->c);
    int unlocked = pthread_mutex_unlock(&lock->m);
    return status != 0 ? status : unlocked;
}

/* Destroys the lock and frees its memory. */
void kur_libc_sync_lock_free(uint8_t *handle) {
    kur_lock *lock = (kur_lock *)handle;
    pthread_cond_destroy(&lock->c);
    pthread_mutex_destroy(&lock->m);
    free(lock);
}

/* A condition threads wait on under a lock: one `pthread_cond_t`, at a fixed
 * address, since a condition is shared by its address (the futex words of
 * glibc's live in it) and a copy is not the same condition. It is always
 * waited on with its lock's `m`, so every wait on it uses the same mutex. */
typedef struct {
    pthread_cond_t c;
} kur_cond;

uint8_t *kur_libc_sync_cond_new(void) {
    kur_cond *cond = malloc(sizeof *cond);
    if (!cond) { errno = ENOMEM; return NULL; }
    int status = pthread_cond_init(&cond->c, NULL);
    if (status != 0) { free(cond); errno = status; return NULL; }
    return (uint8_t *)cond;
}

/* Frees the held lock and sleeps on the condition, as one step under the
 * lock's `m`, so no notify between the two is lost; once woken, waits until
 * the lock is free and takes it again: 0, or the errno. */
int32_t kur_libc_sync_cond_wait(uint8_t *cond_handle, uint8_t *lock_handle) {
    kur_cond *cond = (kur_cond *)cond_handle;
    kur_lock *lock = (kur_lock *)lock_handle;
    int status = pthread_mutex_lock(&lock->m);
    if (status != 0) return status;
    lock->held = false;
    status = pthread_cond_signal(&lock->c);
    if (status == 0) status = pthread_cond_wait(&cond->c, &lock->m);
    while (status == 0 && lock->held) status = pthread_cond_wait(&lock->c, &lock->m);
    if (status == 0) lock->held = true;
    int unlocked = pthread_mutex_unlock(&lock->m);
    return status != 0 ? status : unlocked;
}

/* Wakes one thread waiting on the condition, or all of them (`all`): 0, or
 * the errno. Takes no lock: a waiter frees its lock and starts sleeping in
 * one step under the lock's `m`, so a thread that changed the state under
 * the lock signals after the waiter sleeps. */
int32_t kur_libc_sync_cond_notify(uint8_t *cond_handle, uint8_t all) {
    kur_cond *cond = (kur_cond *)cond_handle;
    return all ? pthread_cond_broadcast(&cond->c) : pthread_cond_signal(&cond->c);
}

/* Destroys the condition and frees its memory. */
void kur_libc_sync_cond_free(uint8_t *cond_handle) {
    kur_cond *cond = (kur_cond *)cond_handle;
    pthread_cond_destroy(&cond->c);
    free(cond);
}

#endif
