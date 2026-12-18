// 对撞判素.cpp —— 完全不看 Lean 的第三套实现（C++），与内核 #eval 逐点比。
//
// 口径（必须先声明域）：O8 减法定义域里 n<3 全拒（0/1/2 都不算素数，与标准数论的 2 不同）。
//   pairsFrom 数的是 p ∈ [2, n] 且 p 与 2n-p 都判素。
//
// 用法：cc -O2 -std=c++17 -o 对撞判素_cpp 对撞判素.cpp && ./对撞判素_cpp [--max 200] [--inject]
//   --max N   最大点数（默认 60），另固定加 76/77/79 三个紧点
//   --inject  负样本：故意把域边界写成 n<4，必须 exit 1 并指名分歧点
// 退出码：0 全部一致 / 1 有分歧 / 2 Lean 侧跑不起来（结果作废，不当作通过）
//
// 为什么还要 C++：Python 那份是"语言 1"，这份是"运行时 2"——整数宽度、除零/溢出、边界
// 循环写法都不同，两套都能与内核逐点相同，才排除"某一种语言的默认语义在偷偷帮忙"。
// 它不节省时间：本步 99% 的耗时在 Lean 子进程（见末尾实测行），C++ 自算不到 1 ms。
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <chrono>

static bool g_inject = false;

// 反复减法计商：subCnt m n = n 里还能减掉几个 m（不用 %/÷，保持"纯减法"这条线）
static long long sub_cnt(long long m, long long n) {
    long long c = 0;
    while (n >= m) { n -= m; ++c; }
    return c;
}
// 整除 = 商乘回原数
static bool dvd(long long m, long long n) { return sub_cnt(m, n) * m == n; }

static bool is_prime_s(long long n) {
    if (n < (g_inject ? 4 : 3)) return false;   // 域外一律 false
    if (dvd(2, n)) return false;                // 偶数先斩
    for (long long m = 3; m * m <= n; m += 2)   // 3 起每步 +2，到 m*m>n
        if (dvd(m, n)) return false;
    return true;
}

static long long pairs_from(long long n) {      // p ∈ [2, n]
    long long c = 0;
    for (long long p = 2; p <= n; ++p)
        if (is_prime_s(p) && is_prime_s(2 * n - p)) ++c;
    return c;
}

static std::string run(const char* cmd) {
    std::string out;
#ifdef _WIN32
    FILE* f = _popen(cmd, "rb");
#else
    FILE* f = popen(cmd, "r");
#endif
    if (!f) return out;
    char buf[4096];
    size_t k;
    while ((k = fread(buf, 1, sizeof buf, f)) > 0) out.append(buf, k);
#ifdef _WIN32
    _pclose(f);
#else
    pclose(f);
#endif
    return out;
}

int main(int argc, char** argv) {
    long long mx = 60;
    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--max") && i + 1 < argc) mx = atoll(argv[++i]);
        // 开关一律用 ASCII：Windows 给子进程的中文 argv 会被 ANSI 化，UTF-8 字面量比不中（已踩）
        else if (!strcmp(argv[i], "--inject")) g_inject = true;
    }

    std::vector<long long> pts;
    for (long long n = 3; n <= mx; ++n) pts.push_back(n);
    pts.push_back(76); pts.push_back(77); pts.push_back(79);

    printf("对撞点：%zu 个（n = 3..%lld，另加 [76, 77, 79]）\n", pts.size(), mx);
    printf("口径：n<3 一律 false（域外）；pairsFrom 数的是 p ∈ [2, n] 且 p 与 2n-p 都判素\n\n");

    std::vector<std::pair<bool, long long> > mine;
    for (size_t i = 0; i < pts.size(); ++i) mine.push_back(std::make_pair(is_prime_s(pts[i]), pairs_from(pts[i])));

    // 探针文件名一律 ASCII：Windows 侧中文名会被 ANSI 化，Lean 找不到文件
    FILE* fp = fopen("_xcpp.lean", "wb");
    if (!fp) { printf("写探针失败\n"); return 2; }
    fprintf(fp, "-- 由 对撞判素.cpp 生成，用完即删\nimport O14\nopen O14\n\n#eval List.map (fun n => (isPrimeS n, pairsFrom n 2 n)) [");
    for (size_t i = 0; i < pts.size(); ++i) fprintf(fp, "%s%lld", i ? ", " : "", pts[i]);
    fprintf(fp, "]\n");
    fclose(fp);

    std::chrono::steady_clock::time_point t0 = std::chrono::steady_clock::now();
#ifdef _WIN32
    std::string out = run("lake env lean _xcpp.lean 2>&1");   // 需在包目录内执行
#else
    std::string out = run("lake env lean _xcpp.lean 2>&1");
#endif
    double lean_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    // 解析 [(true, 5), (false, 0), ...]
    std::vector<std::pair<bool, long long> > theirs;
    for (size_t i = 0; i + 1 < out.size(); ++i) {
        if (out[i] != '(') continue;
        size_t p = i + 1;
        while (p < out.size() && (out[p] == ' ' || out[p] == '\t')) ++p;
        bool val;
        if (out.compare(p, 4, "true") == 0) { val = true; p += 4; }
        else if (out.compare(p, 5, "false") == 0) { val = false; p += 5; }
        else continue;
        while (p < out.size() && (out[p] == ' ' || out[p] == ',')) ++p;
        long long num = 0; bool got = false;
        while (p < out.size() && out[p] >= '0' && out[p] <= '9') { num = num * 10 + (out[p] - '0'); ++p; got = true; }
        if (got) theirs.push_back(std::make_pair(val, num));
    }

    if (theirs.size() != mine.size()) {
        printf("Lean 侧跑不起来或输出不全（解析到 %zu / 应有 %zu）——本机结果作废\n", theirs.size(), mine.size());
        printf("%s\n", out.substr(0, 600).c_str());
        remove("_xcpp.lean");
        return 2;
    }

    size_t bad = 0;
    for (size_t i = 0; i < pts.size(); ++i) {
        if (mine[i] != theirs[i]) {
            if (++bad <= 8)
                printf("  n=%-4lld cpp(isPrimeS=%-5s, pairs=%lld)  lean(isPrimeS=%-5s, pairs=%lld)\n",
                       pts[i], mine[i].first ? "true" : "false", mine[i].second,
                       theirs[i].first ? "true" : "false", theirs[i].second);
        }
    }
    remove("_xcpp.lean");
    if (bad) {
        printf("\n共 %zu / %zu 点分歧。\n", bad, pts.size());
        printf("结论：REFUSE —— 两套实现不是同一套语义，本机结果作废\n");
        return 1;
    }
    printf("逐点一致：%zu/%zu\n", pts.size(), pts.size());
    printf("紧点：n=79 → %lld 对；n=76 → %lld 对\n", pairs_from(79), pairs_from(76));
    printf("\n结论：ACCEPT —— 一份完全不看 Lean 的实现在这批点上算出同一个数\n");
    printf("（C++ 侧自算 < 1 ms；Lean 子进程 %.1f s，是这一步的几乎全部成本）\n", lean_s);
    return 0;
}
