/* Enumerate all packings of size K of side-3 cubes in Z_7^3 (cliques in the compatibility graph:
   p~q iff some coordinate difference mod 7 is in {3,4}).  Counts cliques containing vertex 0, and writes
   them (as sorted index lists) to stdout if argv[2]=="w".  usage: pack3d8 K [w] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 343
#define W 6
typedef struct { uint64_t b[W]; } bs;
static bs adj[N];
static int K, wr; static long long cnt = 0; static int cur[16];
static int cx(int v, int i) { int t = v; for (int j = 0; j < i; j++) t /= 7; return t % 7; }
static void dfs(int depth, bs cand) {
  if (depth == K) { cnt++; if (wr) { for (int i = 0; i < K; i++) printf("%d%c", cur[i], i + 1 < K ? ' ' : '\n'); } return; }
  for (int w = 0; w < W; w++) {
    uint64_t m = cand.b[w];
    while (m) {
      int t = __builtin_ctzll(m); m &= m - 1; int v = w * 64 + t;
      bs nc; for (int x = 0; x < W; x++) nc.b[x] = cand.b[x] & adj[v].b[x];
      /* only vertices > v */
      for (int x = 0; x < W; x++) { if (x < w) nc.b[x] = 0; else if (x == w) nc.b[x] &= (t == 63) ? 0 : (~0ULL << (t + 1)); }
      /* bound: popcount */
      int pc = 0; for (int x = 0; x < W; x++) pc += __builtin_popcountll(nc.b[x]);
      if (pc < K - depth - 1) continue;
      cur[depth] = v; dfs(depth + 1, nc);
    }
  }
}
int main(int argc, char **argv) {
  K = atoi(argv[1]); wr = argc > 2 && argv[2][0] == 'w';
  memset(adj, 0, sizeof adj);
  for (int p = 0; p < N; p++) for (int q = 0; q < N; q++) {
    int ok = 0; for (int i = 0; i < 3; i++) { int d = ((cx(p, i) - cx(q, i)) % 7 + 7) % 7; if (d == 3 || d == 4) ok = 1; }
    if (ok) adj[p].b[q / 64] |= 1ULL << (q % 64);
  }
  bs c0 = adj[0]; cur[0] = 0; dfs(1, c0);
  fprintf(stderr, "K=%d cliques with min vertex 0: %lld\n", K, cnt);
  return 0;
}
