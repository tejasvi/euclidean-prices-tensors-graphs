/* Independent row-wise re-enumeration (different algorithm from cntcanonq.c): q x q count matrices with row sums a,
   column sums b, every cyclic n x n window <= 4, E <= Emax.  Rows are chosen from precomputed compositions; windows and E
   are accumulated row by row (wrap-around rows handled at the end).  Prints only orbit-minimal matrices (lex-min,
   row-major) under row reflections fixing a, column reflections fixing b, transpose if a == b.
   usage: verify_rows q Emax a_0..a_{q-1} b_0..b_{q-1}  > canonical list ("E m00 ...") */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MQ 11
static int q, n, Emax, a[MQ], b[MQ], rows[MQ][MQ], cs[MQ];
static int ncomp[16]; static int (*comp[16])[MQ];
static int G_r[2 * MQ][MQ], G_c[2 * MQ][MQ], ngr, ngc, gt;
static long long found = 0;
static int dq(int x, int y) { int t = ((x - y) % q + q) % q; return t < q - t ? t : q - t; }
static void gen_comps(int s) {
  int cap = 1; for (int i = 0; i < q; i++) cap *= 5;
  comp[s] = malloc(sizeof(int[MQ]) * 20000); ncomp[s] = 0;
  int c[MQ];
  for (int code = 0; code < cap; code++) { int t = code, sum = 0;
    for (int i = 0; i < q; i++) { c[i] = t % 5; t /= 5; sum += c[i]; }
    if (sum == s) { memcpy(comp[s][ncomp[s]], c, sizeof(int) * MQ); ncomp[s]++; } }
}
static int pairsE(int *r1, int *r2, int same) {
  int e = 0;
  for (int k1 = 0; k1 < q; k1++) { if (!r1[k1]) continue;
    if (same) e += r1[k1] * (r1[k1] - 1) / 2;
    for (int k2 = 0; k2 < q; k2++) if (r2[k2] && (same ? k2 > k1 : 1) && dq(k1, k2) <= n - 1) e += r1[k1] * r2[k2]; }
  return e;
}
static int winrows(int first, int cnt) {      /* rows first..first+cnt-1 (mod q): all column windows <= 4 */
  for (int k = 0; k < q; k++) { int s = 0;
    for (int x = 0; x < cnt; x++) for (int y = 0; y < n; y++) s += rows[(first + x) % q][(k + y) % q];
    if (s > 4) return 0; }
  return 1;
}
static int lexless(int *A, int *B) { for (int i = 0; i < q * q; i++) { if (A[i] != B[i]) return A[i] < B[i]; } return 0; }
static void finish(int E) {
  for (int k = 0; k < q; k++) if (cs[k] != b[k]) return;
  for (int s = q - n + 1; s < q; s++) if (!winrows(s, n)) return;
  for (int r1 = 0; r1 < q; r1++) for (int r2 = r1 + 1; r2 < q; r2++) if (r2 - r1 > n - 1 && dq(r1, r2) <= n - 1) E += pairsE(rows[r1], rows[r2], 0);
  if (E > Emax) return;
  int M[MQ * MQ], T[MQ * MQ];
  for (int j = 0; j < q; j++) for (int k = 0; k < q; k++) M[q * j + k] = rows[j][k];
  for (int t = 0; t <= gt; t++) for (int r = 0; r < ngr; r++) for (int c = 0; c < ngc; c++) {
    for (int j = 0; j < q; j++) for (int k = 0; k < q; k++) { int jj = G_r[r][j], kk = G_c[c][k]; if (t) T[q * kk + jj] = M[q * j + k]; else T[q * jj + kk] = M[q * j + k]; }
    if (lexless(T, M)) return; }
  found++; printf("%d", E); for (int i = 0; i < q * q; i++) printf(" %d", M[i]); printf("\n");
}
static void dfs(int j, int E) {
  if (j == q) { finish(E); return; }
  for (int t = 0; t < ncomp[a[j]]; t++) {
    int *r = comp[a[j]][t], ok = 1;
    for (int k = 0; k < q; k++) if (cs[k] + r[k] > b[k]) { ok = 0; break; }
    if (!ok) continue;
    memcpy(rows[j], r, sizeof(int) * MQ);
    int E2 = E + pairsE(r, r, 1);
    for (int i = (j - (n - 1) > 0 ? j - (n - 1) : 0); i < j; i++) E2 += pairsE(rows[i], r, 0);
    if (E2 > Emax) continue;
    if (j >= n - 1 ? !winrows(j - (n - 1), n) : !winrows(0, j + 1)) continue;
    for (int k = 0; k < q; k++) cs[k] += r[k];
    dfs(j + 1, E2);
    for (int k = 0; k < q; k++) cs[k] -= r[k];
  }
}
static int stabmaps(int *p, int G[2 * MQ][MQ]) {
  int cnt = 0;
  for (int f = 0; f < 2; f++) for (int r = 0; r < q; r++) { int m[MQ], ok = 1;
    for (int j = 0; j < q; j++) m[j] = f ? ((r - j) % q + q) % q : (j + r) % q;
    for (int j = 0; j < q; j++) if (p[m[j]] != p[j]) { ok = 0; break; }
    if (ok) { memcpy(G[cnt], m, sizeof(int) * MQ); cnt++; } }
  return cnt;
}
int main(int argc, char **argv) {
  q = atoi(argv[1]); n = (q - 1) / 2; Emax = atoi(argv[2]); int same = 1;
  for (int i = 0; i < q; i++) { a[i] = atoi(argv[3 + i]); b[i] = atoi(argv[3 + q + i]); if (a[i] != b[i]) same = 0; }
  for (int i = 0; i < q; i++) if (!comp[a[i]]) gen_comps(a[i]);
  ngr = stabmaps(a, G_r); ngc = stabmaps(b, G_c); gt = same;
  memset(cs, 0, sizeof cs);
  dfs(0, 0);
  fprintf(stderr, "canonical=%lld\n", found);
  return 0;
}
