/* 只用减法的素数判定（C89，无 %、无 /、无库） */
int is_prime_sub(unsigned n) {
    if (n < 3) return 0;                      /* 域外：0/1/2 拒 */
    unsigned d = 3, r;
    if (n - (n >> 1) - (n >> 1) == 0) return 0;  /* 偶数退出（移位仅作加速） */
    while (d * d <= n) {
        r = n;
        while (r >= d) r -= d;                /* 反复减法求余 */
        if (r == 0) return 0;
        d += 2;
    }
    return 1;
}
#ifdef DEMO
#include <stdio.h>
int main(void) {
    unsigned n; int bad = 0;
    for (n = 3; n <= 200000; ++n) {           /* 与乘法试除对拍，仅用于自证 */
        int a = 1, d; for (d = 2; d * d <= n; ++d) if (n - (n / d) * d == 0) { a = 0; break; }
        if (n == 2) a = 0;
        if (a != is_prime_sub(n)) ++bad;
    }
    printf("is_prime_sub vs 试除: 不一致=%d\n", bad);
    return 0;
}
#endif
