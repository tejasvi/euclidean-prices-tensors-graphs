/* cntcanon + near-pair filter: dump canonical count matrices with E <= Emax (E = #pairs of cubes in cells within
   cyclic distance <= 2 in both coordinates, same cell included).  usage: cntcanonE a0..a6 b0..b6 Emax  (prints E then 49 numbers) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int a[7], b[7], n[7][7], colrem[7], rmap[2][7], cmap[2][7], nrg, ncg, sym_t, Emax; static long long nmat = 0, nrep = 0, nkeep = 0;
static int dist7(int x, int y) { int d = ((x - y) % 7 + 7) % 7; return d < 7 - d ? d : 7 - d; }
static int is_canon(void) {
  int m[7][7];
  for (int t = 0; t <= sym_t; t++) for (int r = 0; r < nrg; r++) for (int c = 0; c < ncg; c++) {
    if (!t && !r && !c) continue;
    for (int j = 0; j < 7; j++) for (int k = 0; k < 7; k++) { int jj = rmap[r][j], kk = cmap[c][k]; if (t) m[kk][jj] = n[j][k]; else m[jj][kk] = n[j][k]; }
    for (int j = 0, done = 0; j < 7 && !done; j++) for (int k = 0; k < 7; k++)
      if (m[j][k] != n[j][k]) { if (m[j][k] < n[j][k]) return 0; done = 1; break; }
  }
  return 1;
}
static int nearE(void) {
  int E = 0;
  for (int c1 = 0; c1 < 49; c1++) { int j1 = c1 / 7, k1 = c1 % 7; if (!n[j1][k1]) continue;
    E += n[j1][k1] * (n[j1][k1] - 1) / 2;
    for (int c2 = c1 + 1; c2 < 49; c2++) { int j2 = c2 / 7, k2 = c2 % 7; if (dist7(j1, j2) <= 2 && dist7(k1, k2) <= 2) E += n[j1][k1] * n[j2][k2]; } }
  return E;
}
static int okcell(int r, int c) {
  for (int dj = 0; dj < 3; dj++) for (int dk = 0; dk < 3; dk++) {
    int j = (r - dj + 7) % 7, k = (c - dk + 7) % 7, s = 0;
    for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) { int rr = (j + x) % 7, cc = (k + y) % 7; if (rr < r || (rr == r && cc <= c)) s += n[rr][cc]; }
    if (s > 4) return 0; }
  return 1;
}
static void enumm(int r, int c, int rowrem) {
  if (c == 7) { if (rowrem) return;
    if (r == 6) { nmat++; if (is_canon()) { nrep++; int E = nearE(); if (E <= Emax) { nkeep++; printf("%d", E); for (int j = 0; j < 7; j++) for (int k = 0; k < 7; k++) printf(" %d", n[j][k]); printf("\n"); } } return; }
    enumm(r + 1, 0, a[r + 1]); return; }
  int lo = 0, hi = rowrem < colrem[c] ? rowrem : colrem[c]; if (hi > 4) hi = 4;
  if (c == 6) { lo = rowrem; if (rowrem > hi) return; hi = rowrem; }
  for (int v = lo; v <= hi; v++) { if (r == 6 && v != colrem[c]) continue; n[r][c] = v; colrem[c] -= v; if (okcell(r, c)) enumm(r, c + 1, rowrem - v); colrem[c] += v; n[r][c] = 0; }
}
static int stab(int *p, int maps[2][7]) {
  int cnt = 0;
  for (int f = 0; f < 2; f++) for (int r = 0; r < 7; r++) { int m[7], ok = 1;
    for (int j = 0; j < 7; j++) m[j] = f ? ((r - j) % 7 + 7) % 7 : (j + r) % 7;
    for (int j = 0; j < 7; j++) if (p[m[j]] != p[j]) ok = 0;
    if (ok && cnt < 2) { memcpy(maps[cnt], m, sizeof m); cnt++; } }
  return cnt;
}
int main(int argc, char **argv) {
  int same = 1;
  for (int i = 0; i < 7; i++) { a[i] = atoi(argv[1 + i]); b[i] = atoi(argv[8 + i]); colrem[i] = b[i]; if (a[i] != b[i]) same = 0; }
  Emax = atoi(argv[15]);
  nrg = stab(a, rmap); ncg = stab(b, cmap); sym_t = same;
  enumm(0, 0, a[0]);
  fprintf(stderr, "matrices=%lld canonical=%lld kept(E<=%d)=%lld\n", nmat, nrep, Emax, nkeep);
  return 0;
}
