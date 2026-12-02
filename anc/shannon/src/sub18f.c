/* Lean per-count-matrix exact solver (same problem as sub18.c; only the pruning that actually removes nodes):
   forward checking on (x1,x2)-near pairs (must be far in (x3,x4)); x3/x4 value counts <= CAP, 3-windows <= WCAP,
   every value reachable >= LB times; symmetry: vertex 0 := (0,0), singleton-cell vertex near vertex 0 :=
   (3,0..3), strictly increasing p = 7*x3+x4 inside a cell.  MRV with degree tie-break.
   usage: sub18f start stride [LB CAP WCAP] < matrices ("E n00..n66" per line) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static u64 FULL = (1ULL << 49) - 1, far_[49];
static int N, cj[32], ck[32], cid[32], cix[32], assigned[32], val[32], deg[32];
static int nb[32][32], nnb[32];           /* near neighbours (including cell-mates) */
static int mate_lo[32], mate_hi[32];      /* cell-mates range [lo,hi) in vertex order */
static int inW[7][7], LB = 2, CAP = 4, WCAP = 8;
static long long nodes;
typedef struct { u64 dom[32]; signed char c3[7], c4[7], w3[7], w4[7]; } St;
static int d7(int x, int y) { int d = ((x - y) % 7 + 7) % 7; return d < 7 - d ? d : 7 - d; }
static u64 x3m[7], x4m[7], w3m[7], w4m[7];
static void report(void) {
  int ok = 1;
  for (int s = 0; s < N; s++) for (int t = s + 1; t < N; t++) {
    int a[4] = {cj[s], ck[s], val[s] / 7, val[s] % 7}, b[4] = {cj[t], ck[t], val[t] / 7, val[t] % 7}, c = 0;
    for (int i = 0; i < 4; i++) { int d = ((a[i] - b[i]) % 7 + 7) % 7; if (d == 3 || d == 4) c = 1; }
    if (!c) ok = 0; }
  printf("FOUND %d %s:", N, ok ? "verified" : "VERIFY-FAILED");
  for (int s = 0; s < N; s++) printf(" (%d,%d,%d,%d)", cj[s], ck[s], val[s] / 7, val[s] % 7);
  printf("\n"); fflush(stdout);
}
static inline int proj3(u64 d) { int r = 0; for (int t = 0; t < 7; t++) if ((d >> (7 * t)) & 0x7F) r |= 1 << t; return r; }
static inline int proj4(u64 d) { u64 g = 0; for (int t = 0; t < 7; t++) g |= d >> (7 * t); return (int)(g & 0x7F); }
static int apply(St *S, int u, int p) {
  int t3 = p / 7, t4 = p % 7;
  S->dom[u] = 1ULL << p;
  u64 f = far_[p];
  for (int i = 0; i < nnb[u]; i++) { int w = nb[u][i]; if (assigned[w]) continue; S->dom[w] &= f; }
  for (int w = mate_lo[u]; w < mate_hi[u]; w++) if (w != u && !assigned[w]) S->dom[w] &= (w > u) ? (FULL & ~((2ULL << p) - 1)) : ((1ULL << p) - 1);
  u64 kill = 0;
  if (++S->c3[t3] > CAP || ++S->c4[t4] > CAP) return 0;
  if (S->c3[t3] == CAP) kill |= x3m[t3];
  if (S->c4[t4] == CAP) kill |= x4m[t4];
  for (int w = 0; w < 7; w++) {
    if (inW[w][t3]) { if (++S->w3[w] > WCAP) return 0; if (S->w3[w] == WCAP) kill |= w3m[w]; }
    if (inW[w][t4]) { if (++S->w4[w] > WCAP) return 0; if (S->w4[w] == WCAP) kill |= w4m[w]; }
  }
  int a1 = 0, a2 = 0, b1 = 0, b2 = 0, rem = 0;
  for (int w = 0; w < N; w++) if (!assigned[w] && w != u) {
    u64 d = S->dom[w] & ~kill; S->dom[w] = d; if (!d) return 0; rem++;
    int q3 = proj3(d), q4 = proj4(d);
    a2 |= a1 & q3; a1 |= q3; b2 |= b1 & q4; b1 |= q4;
  }
  /* lower bounds: value t needs max(0, LB - count) more vertices able to take it */
  int need3 = 0, need4 = 0;
  for (int t = 0; t < 7; t++) {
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
  int u = -1, best = 99, bdeg = -1;
  for (int s = 0; s < N; s++) if (!assigned[s]) { int c = __builtin_popcountll(S->dom[s]); if (c < best || (c == best && deg[s] > bdeg)) { best = c; bdeg = deg[s]; u = s; } }
  u64 d = S->dom[u];
  St T;
  assigned[u] = 1;
  while (d) {
    int p = __builtin_ctzll(d); d &= d - 1;
    T = *S;
    if (!apply(&T, u, p)) continue;
    val[u] = p;
    if (dfs(&T, depth + 1)) { assigned[u] = 0; return 1; }
  }
  assigned[u] = 0;
  return 0;
}
int main(int argc, char **argv) {
  int start = atoi(argv[1]), stride = atoi(argv[2]);
  if (argc > 5) { LB = atoi(argv[3]); CAP = atoi(argv[4]); WCAP = atoi(argv[5]); }
  for (int w = 0; w < 7; w++) for (int t = 0; t < 7; t++) inW[w][t] = ((t - w + 7) % 7) <= 2;
  for (int p = 0; p < 49; p++) { far_[p] = 0; for (int q = 0; q < 49; q++) {
    int d1 = ((p / 7 - q / 7) % 7 + 7) % 7, d2 = ((p % 7 - q % 7) % 7 + 7) % 7;
    if (d1 == 3 || d1 == 4 || d2 == 3 || d2 == 4) far_[p] |= 1ULL << q; } }
  for (int t = 0; t < 7; t++) { x3m[t] = x4m[t] = 0; for (int p = 0; p < 49; p++) { if (p / 7 == t) x3m[t] |= 1ULL << p; if (p % 7 == t) x4m[t] |= 1ULL << p; } }
  for (int w = 0; w < 7; w++) { w3m[w] = w4m[w] = 0; for (int t = 0; t < 7; t++) if (inW[w][t]) { w3m[w] |= x3m[t]; w4m[w] |= x4m[t]; } }
  char line[1024]; long long idx = -1, done = 0, sat = 0;
  while (fgets(line, sizeof line, stdin)) {
    idx++; if (idx % stride != start) continue;
    int E, n[49]; char *ptr = line; int off;
    if (sscanf(ptr, "%d%n", &E, &off) != 1) continue; ptr += off;
    for (int i = 0; i < 49; i++) { sscanf(ptr, "%d%n", &n[i], &off); ptr += off; }
    N = 0; int cellcount[49] = {0}, first[49];
    for (int c = 0; c < 49; c++) { first[c] = N; for (int t = 0; t < n[c]; t++) { cj[N] = c / 7; ck[N] = c % 7; cid[N] = c; cix[N] = t; assigned[N] = 0; N++; cellcount[c]++; } }
    for (int s = 0; s < N; s++) { nnb[s] = 0; deg[s] = 0; mate_lo[s] = first[cid[s]]; mate_hi[s] = first[cid[s]] + cellcount[cid[s]];
      for (int t = 0; t < N; t++) if (s != t && d7(cj[s], cj[t]) <= 2 && d7(ck[s], ck[t]) <= 2) { nb[s][nnb[s]++] = t; deg[s]++; } }
    St S; memset(&S, 0, sizeof S);
    for (int s = 0; s < N; s++) S.dom[s] = FULL;
    S.dom[0] = 1ULL;
    for (int u = 1; u < N; u++) if (cellcount[cid[u]] == 1 && cid[u] != cid[0] && d7(cj[0], cj[u]) <= 2 && d7(ck[0], ck[u]) <= 2) { S.dom[u] = (1ULL << 21) | (1ULL << 22) | (1ULL << 23) | (1ULL << 24); break; }
    int r = dfs(&S, 0);
    done++; if (r > 0) sat++;
    if (done % 20000 == 0) { fprintf(stderr, "progress done=%lld sat=%lld nodes=%lld line=%lld\n", done, sat, nodes, idx); }
  }
  printf("END start=%d stride=%d done=%lld sat=%lld nodes=%lld\n", start, stride, done, sat, nodes);
  return 0;
}
