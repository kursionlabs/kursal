/* Waiting on a word, for `libc::sync`: the platform's half of `core::park`,
 * whose locks and conditions are written in Kursal over it. */
#include "common.h"

#ifdef __linux__

/* On Linux, a futex. */
#include <limits.h>
#include <linux/futex.h>
#include <sys/syscall.h>
#include <unistd.h>

/* Sleeps while `*word` is `expected`. Returns on a wake, at once when the
 * word already differs, or spuriously (a signal): callers check again. */
void kur_libc_park_wait(uint32_t *word, uint32_t expected) {
    syscall(SYS_futex, word, FUTEX_WAIT_PRIVATE, expected, NULL, NULL, 0);
}

/* Wakes up to `count` threads asleep on `word`. */
void kur_libc_park_wake(uint32_t *word, uint32_t count) {
    syscall(SYS_futex, word, FUTEX_WAKE_PRIVATE, count > INT_MAX ? INT_MAX : (int)count, NULL, NULL, 0);
}

#else

/* Elsewhere, a fixed table of buckets, each a pthread mutex and condition
 * variable, that words hash to by address: no lock or condition has a
 * pthread object of its own. A waiter checks the word under its bucket's
 * mutex and sleeps on the bucket's condition, which frees the mutex in the
 * same step; a waker, which changed the word before it calls, takes the
 * mutex and wakes the whole bucket. So the waker either takes the mutex
 * before the waiter does, and the waiter then sees the word changed, or
 * after the waiter is asleep, and wakes it. A bucket's other words' waiters
 * wake too, and check again, as on any spurious return. */
#include <pthread.h>
#include <stdatomic.h>

typedef struct {
    pthread_mutex_t m;
    pthread_cond_t c;
} kur_park_bucket;

#define KUR_BUCKET { PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER }
#define KUR_BUCKETS8 KUR_BUCKET, KUR_BUCKET, KUR_BUCKET, KUR_BUCKET, KUR_BUCKET, KUR_BUCKET, KUR_BUCKET, KUR_BUCKET
static kur_park_bucket kur_park_buckets[64] = {
    KUR_BUCKETS8, KUR_BUCKETS8, KUR_BUCKETS8, KUR_BUCKETS8,
    KUR_BUCKETS8, KUR_BUCKETS8, KUR_BUCKETS8, KUR_BUCKETS8,
};

static kur_park_bucket *kur_park_bucket_of(uint32_t *word) {
    uintptr_t a = (uintptr_t)word;
    return &kur_park_buckets[((a >> 2) ^ (a >> 8) ^ (a >> 14)) % 64];
}

void kur_libc_park_wait(uint32_t *word, uint32_t expected) {
    kur_park_bucket *b = kur_park_bucket_of(word);
    pthread_mutex_lock(&b->m);
    if (atomic_load_explicit((_Atomic uint32_t *)word, memory_order_relaxed) == expected)
        pthread_cond_wait(&b->c, &b->m);
    pthread_mutex_unlock(&b->m);
}

void kur_libc_park_wake(uint32_t *word, uint32_t count) {
    (void)count;
    kur_park_bucket *b = kur_park_bucket_of(word);
    pthread_mutex_lock(&b->m);
    pthread_cond_broadcast(&b->c);
    pthread_mutex_unlock(&b->m);
}

#endif
