/* Locks, for `libc::sync`: a binary lock any thread may release. */
#include "common.h"
#include <pthread.h>
#include <stdbool.h>
#include <stdlib.h>

/* A pthread mutex must be unlocked by the thread that locked it, but the
 * Kursal side lets a held lock pass to another thread (`std::sync::Held!` is
 * a value like any other). So `held` is the lock, and `m` guards only `held`:
 * each call below holds `m` for its own duration, on its own thread, and
 * releases it before it returns. `c` wakes the threads waiting for `held` to
 * clear. Acquiring and releasing both go through `m`, which orders every
 * write made before a release before the next acquire. */
typedef struct {
    pthread_mutex_t m;
    pthread_cond_t c;
    bool held;
} kur_lock;

/* Read immediately after a failed `kur_libc_sync_lock_new`. */
int32_t kur_libc_sync_error(void) { return errno; }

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
