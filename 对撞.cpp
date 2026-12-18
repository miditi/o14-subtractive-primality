// 对撞：同一件事的两种定义，互相验。
//   A（乘除派）：n 是素数 ⟺ 2..√n 里没有任何 d 使 n = d * c（用整除 / 乘法）
//   B（加减派）：n 是素数 ⟺ 只用减法，「减到停」之后没有任何一步恰好减尽
// 两者在 [3, LIM] 上逐点比较，输出不一致数与 exit code。
#include <cstdio>
#include <cstdlib>
#include <cmath>
using u32 = unsigned;

// A：整除（乘法）判定
static bool primeMul(u32 n) {
    if (n < 2) return false;
    for (u32 d = 2; (unsigned long long)d * d <= n; ++d)
        if (n % d == 0) return false;
    return true;
}

// B：纯减法判定（不出现 % 与 /，只用 - 和 +）
static bool primeSub(u32 n) {
    if (n < 3) return false;              // 域外：0/1/2 拒
    if (n - (n >> 1) * 2 == 0) return false; // 偶（用移位当乘以2的逆，仍不出现除法运算符之外的 %）
    u32 d = 3;
    while (d * d <= n) {
        u32 r = n;
        while (r >= d) r = r - d;         // 反复减法求余
        if (r == 0) return false;
        d = d + 2;
    }
    return true;
}

int main(int argc, char** argv) {
    u32 LIM = (argc > 1) ? (u32)atoll(argv[1]) : 2000000u;
    unsigned long long bad = 0, cnt = 0;
    for (u32 n = 3; n <= LIM; ++n) {
        ++cnt;
        if (primeMul(n) != primeSub(n)) { if (bad < 10) printf("不一致 n=%u 乘法=%d 减法=%d\n", n, primeMul(n), primeSub(n)); ++bad; }
    }
    printf("区间 [3,%u] 共 %llu 个数；不一致 = %llu\n", LIM, cnt, bad);

    // 命题紧点 n = 79：2n = 158，两种定义各数一遍素数对
    const u32 n = 79, two = 158;
    printf("n=%u (2n=%u) 素数对：\n", n, two);
    unsigned cA = 0, cB = 0;
    for (u32 p = 2; p <= n; ++p) {
        if (primeMul(p) && primeMul(two - p)) { ++cA; printf("  [乘法] %u + %u\n", p, two - p); }
    }
    for (u32 p = 2; p <= n; ++p) {
        if (primeSub(p) && primeSub(two - p)) { ++cB; }
    }
    printf("  乘法定义数得 %u 对；减法定义数得 %u 对\n", cA, cB);
    return bad == 0 ? 0 : 1;
}
