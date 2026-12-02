/* Exact decision of Zhu-box goodness B(n^k) (mu-form) by DFS with bitset forward checking.
   Classes c in {0,1}^k; each class gets a vector mu_c in [n]^k containing n.  Pair (c,d) compatible iff some i with
   c_i != d_i has mu_{c,i} + mu_{d,i} in {n, n+1}.  Case: class 0 := s (sorted ascending); every class's sorted vector
   >=lex s (class 0 lex-minimal: valid by XOR-translation + coordinate permutation).  MRV + forward checking.
   usage: boxdfs n k s_1..s_k   prints GOOD (with verified packing of coC_{2n+1}^k, 2^k+1 corners) or NOT GOOD */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXV 4096
#define W ((MAXV + 63) / 64)
typedef uint64_t u64;
static int n, k, K, NVv, V[MAXV][8], s[8], nw;
static u64 *comp;            /* comp[(p * NVv + v) * nw ...] : vectors w compatible with v under pattern p */
static long long nodes = 0;
static int assigned[64], val[64];
static int cmpint(const void *a, const void *b) { return *(int *)a - *(int *)b; }
static int sorted_ge_s(int *v) { int t[8]; memcpy(t, v, sizeof(int) * k); qsort(t, k, sizeof(int), cmpint);
  for (int i = 0; i < k; i++) { if (t[i] != s[i]) return t[i] > s[i]; } return 1; }
static int dfs(u64 dom[64][W], int depth) {
  nodes++;
  if (depth == K) return 1;
  int c = -1, best = 1 << 30;
  for (int x = 0; x < K; x++) if (!assigned[x]) { int pc = 0; for (int w = 0; w < nw; w++) pc += __builtin_popcountll(dom[x][w]); if (pc < best) { best = pc; c = x; } }
  if (best == 0) return 0;
  static u64 nd[64][64][W];   /* per depth */
  assigned[c] = 1;
  for (int w = 0; w < nw; w++) { u64 m = dom[c][w];
    while (m) { int b = __builtin_ctzll(m); m &= m - 1; int v = w * 64 + b; val[c] = v;
      int ok = 1;
      for (int d = 0; d < K && ok; d++) { if (assigned[d]) { memcpy(nd[depth][d], dom[d], sizeof(u64) * nw); continue; }
        u64 *cm = comp + ((size_t)(c ^ d) * NVv + v) * nw; int any = 0;
        for (int x = 0; x < nw; x++) { nd[depth][d][x] = dom[d][x] & cm[x]; any |= nd[depth][d][x] != 0; }
        if (!any) ok = 0; }
      if (ok) { memset(nd[depth][c], 0, sizeof(u64) * nw); nd[depth][c][v / 64] = 1ULL << (v % 64);
        if (dfs(nd[depth], depth + 1)) { assigned[c] = 0; return 1; } }
    } }
  assigned[c] = 0;
  return 0;
}
int main(int argc, char **argv) {
  n = atoi(argv[1]); k = atoi(argv[2]); K = 1 << k;
  for (int i = 0; i < k; i++) s[i] = atoi(argv[3 + i]);
  int tot = 1; for (int i = 0; i < k; i++) tot *= n;
  NVv = 0;
  for (int code = 0; code < tot; code++) { int t = code, has = 0, v[8];
    for (int i = 0; i < k; i++) { v[i] = 1 + t % n; t /= n; if (v[i] == n) has = 1; }
    if (has) { memcpy(V[NVv], v, sizeof(int) * k); NVv++; } }
  nw = (NVv + 63) / 64;
  comp = calloc((size_t)K * NVv * nw, sizeof(u64));
  for (int p = 1; p < K; p++) for (int a = 0; a < NVv; a++) for (int b = 0; b < NVv; b++) {
    int ok = 0; for (int i = 0; i < k; i++) if (((p >> i) & 1) && (V[a][i] + V[b][i] == n || V[a][i] + V[b][i] == n + 1)) { ok = 1; break; }
    if (ok) comp[((size_t)p * NVv + a) * nw + b / 64] |= 1ULL << (b % 64); }
  static u64 dom[64][W]; memset(dom, 0, sizeof dom);
  int s_idx = -1; for (int a = 0; a < NVv; a++) { int eq = 1; for (int i = 0; i < k; i++) if (V[a][i] != s[i]) eq = 0; if (eq) s_idx = a; }
  if (s_idx < 0) { printf("bad case\n"); return 1; }
  for (int c = 0; c < K; c++) for (int a = 0; a < NVv; a++) if (c == 0 ? a == s_idx : sorted_ge_s(V[a])) dom[c][a / 64] |= 1ULL << (a % 64);
  int r = dfs(dom, 0);
  printf("B(%d^%d) case", n, k); for (int i = 0; i < k; i++) printf(" %d", s[i]);
  if (r) {
    int q = 2 * n + 1, P[64][8], ok = 1, N = K + 1;
    for (int i = 0; i < k; i++) P[0][i] = 0;
    for (int c = 0; c < K; c++) for (int i = 0; i < k; i++) { int m = V[val[c]][i]; P[c + 1][i] = ((c >> i) & 1) ? (q - m) % q : m; }
    for (int x = 0; x < N; x++) for (int y = x + 1; y < N; y++) { int f = 0; for (int i = 0; i < k; i++) { int d = ((P[x][i] - P[y][i]) % q + q) % q; if (d == n || d == n + 1) f = 1; } if (!f) ok = 0; }
    printf(": GOOD (nodes=%lld) packing verified=%d:", nodes, ok);
    for (int x = 0; x < N; x++) { printf(" ("); for (int i = 0; i < k; i++) printf("%d%s", P[x][i], i < k - 1 ? "," : ""); printf(")"); }
    printf("\n");
  } else printf(": NOT GOOD (nodes=%lld)\n", nodes);
  return 0;
}
