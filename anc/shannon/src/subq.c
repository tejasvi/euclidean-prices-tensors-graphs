/* q-general version of sub18f.c (q = 2n+1 <= 11): exact (x3,x4) assignment for a fixed (x1,x2) count matrix.
   Cubes of side n in Z_q^4; compatible iff some coordinate difference is +-n.  (x1,x2)-near pairs (cyclic distance <= n-1
   in both, same cell included) must be far in (x3,x4).  x3/x4 profiles: value counts in [LB,CAP], n-windows <= WCAP.
   Symmetry: cube 0 := (0,0); a singleton-cell cube near cube 0 := (n, 0..n); strictly increasing p = q*x3+x4 in a cell.
   usage: subq q start stride LB CAP WCAP < matrices ("E m00 ... m_{q-1,q-1}") */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
#define MQ 11
static int q, n, NV, N, cj[40], ck[40], cid[40], cix[40], assigned[40], val[40], deg[40], nb[40][40], nnb[40], mlo[40], mhi[40];
static int inW[MQ][MQ], LB, CAP, WCAP; static long long nodes;
static u128 FULL, far_[MQ * MQ], x3m[MQ], x4m[MQ], w3m[MQ], w4m[MQ], ONE = 1;
typedef struct { u128 dom[40]; signed char c3[MQ], c4[MQ], w3[MQ], w4[MQ]; } St;
static int dq(int x, int y) { int t = ((x - y) % q + q) % q; return t < q - t ? t : q - t; }
static int farv(int x, int y) { int t = ((x - y) % q + q) % q; return t == n || t == n + 1; }
static void report(void) {
  int ok = 1;
  for (int s = 0; s < N; s++) for (int t = s + 1; t < N; t++) {
    int A[4] = {cj[s], ck[s], val[s] / q, val[s] % q}, B[4] = {cj[t], ck[t], val[t] / q, val[t] % q}, c = 0;
    for (int i = 0; i < 4; i++) if (farv(A[i], B[i])) c = 1;
    if (!c) ok = 0; }
  printf("FOUND %d %s:", N, ok ? "verified" : "VERIFY-FAILED");
  for (int s = 0; s < N; s++) printf(" (%d,%d,%d,%d)", cj[s], ck[s], val[s] / q, val[s] % q);
  printf("\n"); fflush(stdout);
}
static inline int pc128(u128 x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
static inline int ctz128(u128 x) { uint64_t lo = (uint64_t)x; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64)); }
static inline int proj3(u128 d) { int r = 0; for (int t = 0; t < q; t++) if (d & x3m[t]) r |= 1 << t; return r; }
static inline int proj4(u128 d) { int r = 0; for (int t = 0; t < q; t++) if (d & x4m[t]) r |= 1 << t; return r; }
static u128 below(int p) { return p == 0 ? 0 : ((ONE << p) - 1); }           /* values < p */
static int apply(St *S, int u, int p) {
  int t3 = p / q, t4 = p % q;
  S->dom[u] = ONE << p;
  u128 f = far_[p];
  for (int i = 0; i < nnb[u]; i++) { int w = nb[u][i]; if (!assigned[w]) S->dom[w] &= f; }
  for (int w = mlo[u]; w < mhi[u]; w++) if (w != u && !assigned[w]) S->dom[w] &= (w > u) ? (FULL & ~below(p + 1)) : below(p);
  u128 kill = 0;
  if (++S->c3[t3] > CAP || ++S->c4[t4] > CAP) return 0;
  if (S->c3[t3] == CAP) kill |= x3m[t3];
  if (S->c4[t4] == CAP) kill |= x4m[t4];
  for (int w = 0; w < q; w++) {
    if (inW[w][t3]) { if (++S->w3[w] > WCAP) return 0; if (S->w3[w] == WCAP) kill |= w3m[w]; }
    if (inW[w][t4]) { if (++S->w4[w] > WCAP) return 0; if (S->w4[w] == WCAP) kill |= w4m[w]; }
  }
  int a1 = 0, a2 = 0, b1 = 0, b2 = 0, rem = 0;
  for (int w = 0; w < N; w++) if (!assigned[w] && w != u) {
    u128 d = S->dom[w] & ~kill; S->dom[w] = d; if (!d) return 0; rem++;
    int q3 = proj3(d), q4 = proj4(d);
    a2 |= a1 & q3; a1 |= q3; b2 |= b1 & q4; b1 |= q4;
  }
  int need3 = 0, need4 = 0;
  for (int t = 0; t < q; t++) {
    int n3 = LB - S->c3[t], n4 = LB - S->c4[t];
    if (n3 > 0) { need3 += n3; if (!((a1 >> t) & 1) || (n3 >= 2 && !((a2 >> t) & 1))) return 0; }
    if (n4 > 0) { need4 += n4; if (!((b1 >> t) & 1) || (n4 >= 2 && !((b2 >> t) & 1))) return 0; }
  }
  if (need3 > rem || need4 > rem) return 0;
  return 1;
}
static int dfs(St *S, int depth) {
  nodes++;
  if (depth == N) { report(); return 1; }
  int u = -1, best = 999, bdeg = -1;
  for (int s = 0; s < N; s++) if (!assigned[s]) { int c = pc128(S->dom[s]); if (c < best || (c == best && deg[s] > bdeg)) { best = c; bdeg = deg[s]; u = s; } }
  u128 d = S->dom[u]; St T;
  assigned[u] = 1;
  while (d) {
    int p = ctz128(d); d &= d - 1;
    T = *S;
    if (!apply(&T, u, p)) continue;
    val[u] = p;
    if (dfs(&T, depth + 1)) { assigned[u] = 0; return 1; }
  }
  assigned[u] = 0;
  return 0;
}
int main(int argc, char **argv) {
  q = atoi(argv[1]); n = (q - 1) / 2; NV = q * q;
  int start = atoi(argv[2]), stride = atoi(argv[3]); LB = atoi(argv[4]); CAP = atoi(argv[5]); WCAP = atoi(argv[6]);
  FULL = (NV == 128) ? ~(u128)0 : ((ONE << NV) - 1);
  for (int w = 0; w < q; w++) for (int t = 0; t < q; t++) inW[w][t] = ((t - w + q) % q) <= n - 1;
  for (int p = 0; p < NV; p++) { far_[p] = 0; for (int r = 0; r < NV; r++) if (farv(p / q, r / q) || farv(p % q, r % q)) far_[p] |= ONE << r; }
  for (int t = 0; t < q; t++) { x3m[t] = x4m[t] = 0; for (int p = 0; p < NV; p++) { if (p / q == t) x3m[t] |= ONE << p; if (p % q == t) x4m[t] |= ONE << p; } }
  for (int w = 0; w < q; w++) { w3m[w] = w4m[w] = 0; for (int t = 0; t < q; t++) if (inW[w][t]) { w3m[w] |= x3m[t]; w4m[w] |= x4m[t]; } }
  static char line[4096]; long long idx = -1, done = 0, sat = 0;
  while (fgets(line, sizeof line, stdin)) {
    idx++; if (idx % stride != start) continue;
    int E, m[MQ * MQ]; char *ptr = line; int off;
    if (sscanf(ptr, "%d%n", &E, &off) != 1) continue; ptr += off;
    for (int i = 0; i < NV; i++) { sscanf(ptr, "%d%n", &m[i], &off); ptr += off; }
    N = 0; int cc[MQ * MQ] = {0}, first[MQ * MQ];
    for (int c = 0; c < NV; c++) { first[c] = N; for (int t = 0; t < m[c]; t++) { cj[N] = c / q; ck[N] = c % q; cid[N] = c; cix[N] = t; assigned[N] = 0; N++; cc[c]++; } }
    for (int s = 0; s < N; s++) { nnb[s] = 0; deg[s] = 0; mlo[s] = first[cid[s]]; mhi[s] = first[cid[s]] + cc[cid[s]];
      for (int t = 0; t < N; t++) if (s != t && dq(cj[s], cj[t]) <= n - 1 && dq(ck[s], ck[t]) <= n - 1) { nb[s][nnb[s]++] = t; deg[s]++; } }
    St S; memset(&S, 0, sizeof S);
    for (int s = 0; s < N; s++) S.dom[s] = FULL;
    S.dom[0] = ONE;
    for (int u = 1; u < N; u++) if (cc[cid[u]] == 1 && cid[u] != cid[0] && dq(cj[0], cj[u]) <= n - 1 && dq(ck[0], ck[u]) <= n - 1) {
      u128 msk = 0; for (int t = 0; t <= n; t++) msk |= ONE << (n * q + t); S.dom[u] = msk; break; }
    int r = dfs(&S, 0);
    done++; if (r > 0) sat++;
    if (done % 20000 == 0) fprintf(stderr, "progress done=%lld sat=%lld nodes=%lld line=%lld\n", done, sat, nodes, idx);
  }
  printf("END q=%d start=%d stride=%d done=%lld sat=%lld nodes=%lld\n", q, start, stride, done, sat, nodes);
  return 0;
}
