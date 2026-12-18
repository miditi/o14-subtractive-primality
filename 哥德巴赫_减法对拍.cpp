// 用「减法判据」为 goldbach.tech 上一条已发布命题的有限段做独立数值对拍。
// 命题：L-goldbach-anfo-comet-multiplicity-five-sharp-conjecture
//   ∀ n ≥ 77, 5 ≤ #{ p ∈ [2, 2n] : p 素数 ∧ (2n − p) 素数 }
// 本程序只对 n ∈ [77, N] 检验（有限枚举，按该平台规则不算贡献，只作对拍）。
#include <cstdio>
#include <vector>
using u32 = unsigned;

// 减法判据：n 是否是素数，只做减法（n<3 域外 → 拒；2 域外 → 拒）。
// 语义对齐 O14.isPrimeSub：3 ≤ n 且奇数，m 从 3 起、每步 +2，反复减直到余数 < m。
static bool isPrimeSub(u32 n) {
    if (n < 3) return false;            // 域外
    if (n % 2 == 0) return n == 2 ? false : false;
    u32 m = 3;
    while (m * m <= n) {
        u32 r = n;
        while (r >= m) r -= m;          // 纯减法求余
        if (r == 0) return false;
        m += 2;
    }
    return true;
}

int main(int argc, char** argv) {
    u32 N = (argc > 1) ? (u32)atoi(argv[1]) : 20000;
    u32 lim = 2 * N + 2;
    std::vector<char> pr(lim + 1, 0);
    for (u32 i = 3; i <= lim; ++i) if (isPrimeSub(i)) pr[i] = 1;
    unsigned minc = 0; u32 argmin = 0; unsigned long long tot = 0; u32 cnt = 0;
    for (u32 n = 77; n <= N; ++n) {
        u32 two = 2 * n; unsigned c = 0;
        for (u32 p = 3; p <= n; ++p) if (pr[p] && pr[two - p]) ++c;
        if (cnt == 0 || c < minc) { minc = c; argmin = n; }
        tot += c; ++cnt;
    }
    printf("区间 n∈[77,%u] 共 %u 个; 最小对数=%u @ n=%u; 平均对数=%.2f\n",
           N, cnt, minc, argmin, (double)tot / (double)cnt);
    return 0;
}
