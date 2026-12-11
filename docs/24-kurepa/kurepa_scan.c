/* kurepa_scan.c -- the left factorial and the alternating factorial sum on every odd prime shell below N.
   For each odd prime p < N: K = sum_{k<p} k!  and  A = sum_{k<p} (-1)^k k!  modulo p, by the walk k! = k (k-1)!.
   Exact integer arithmetic (64-bit; p < 2^31).  Output: one line "p K A" per prime.
   Build: cc -O2 -fopenmp kurepa_scan.c -o kurepa_scan      Run: ./kurepa_scan N > scan.txt */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
    uint32_t N = argc > 1 ? (uint32_t)atol(argv[1]) : 1000000;
    char *sieve = calloc(N + 1, 1);
    for (uint64_t i = 2; i * i <= N; i++) if (!sieve[i]) for (uint64_t j = i * i; j <= N; j += i) sieve[j] = 1;
    uint32_t np = 0; for (uint32_t i = 3; i < N; i++) if (!sieve[i]) np++;
    uint32_t *P = malloc(4 * np), *K = malloc(4 * np), *A = malloc(4 * np); np = 0;
    for (uint32_t i = 3; i < N; i++) if (!sieve[i]) P[np++] = i;
    #pragma omp parallel for schedule(dynamic, 64)
    for (long t = 0; t < (long)np; t++) {
        uint64_t p = P[t], f = 1, s = 1, a = 1;            /* k = 0: 0! = 1 */
        uint64_t m = UINT64_MAX / p;                        /* Barrett constant */
        for (uint64_t k = 1; k < p; k++) {
            uint64_t x = f * k;                             /* < 2^62 */
            uint64_t q = (uint64_t)(((unsigned __int128)x * m) >> 64);
            f = x - q * p; while (f >= p) f -= p;
            s += f; if (s >= p) s -= p;
            if (k & 1) { a = a >= f ? a - f : a + p - f; } else { a += f; if (a >= p) a -= p; }
        }
        K[t] = (uint32_t)s; A[t] = (uint32_t)a;
    }
    for (uint32_t t = 0; t < np; t++) printf("%u %u %u\n", P[t], K[t], A[t]);
    return 0;
}
