/* remap-lrat K N MAP < CORE.lrat > FULL.lrat
 *
 * Rewrites an ASCII LRAT proof of a core formula (input clauses 1..K) into a proof of the full
 * formula (input clauses 1..N).  Input id i <= K becomes MAP[i] (from coremap.py); a lemma id
 * j > K becomes j - K + N.  Literals are copied verbatim.  RAT hints (negative ids) are rejected.
 * Untrusted helper: cake_lpr re-checks the output against the full formula.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long K, N, *map;

static long id(long x) {
  if (x <= 0) { fprintf(stderr, "bad id %ld\n", x); exit(2); }
  return x <= K ? map[x] : x - K + N;
}

int main(int argc, char **argv) {
  if (argc != 4) { fprintf(stderr, "usage: remap-lrat K N MAP\n"); return 2; }
  K = atol(argv[1]); N = atol(argv[2]);
  map = calloc(K + 1, sizeof(long));
  FILE *m = fopen(argv[3], "r");
  for (long i = 1; i <= K; i++)
    if (fscanf(m, "%ld", &map[i]) != 1 || map[i] < 1 || map[i] > N) { fprintf(stderr, "bad map line %ld\n", i); return 2; }
  long extra;
  if (fscanf(m, "%ld", &extra) == 1) { fprintf(stderr, "map longer than K\n"); return 2; }
  fclose(m);
  static char obuf[1 << 20];
  setvbuf(stdout, obuf, _IOFBF, sizeof obuf);
  char *line = NULL; size_t cap = 0; ssize_t len; long lines = 0, adds = 0, dels = 0, last = 0;
  while ((len = getline(&line, &cap, stdin)) > 0) {
    char *p = line, *e;
    long step = strtol(p, &e, 10);
    if (e == p) { fprintf(stderr, "parse error line %ld\n", lines + 1); return 2; }
    p = e; while (*p == ' ') p++;
    if (*p == 'd') {
      p++;
      printf("%ld d", step <= K ? N : step - K + N);
      for (;;) {
        long x = strtol(p, &e, 10);
        if (e == p) { fprintf(stderr, "unterminated deletion line %ld\n", lines + 1); return 2; }
        p = e;
        if (x == 0) break;
        printf(" %ld", id(x));
      }
      printf(" 0\n"); dels++;
    } else {
      if (step <= K || step <= last) { fprintf(stderr, "bad lemma id %ld line %ld\n", step, lines + 1); return 2; }
      last = step;
      printf("%ld", step - K + N);
      for (;;) {
        long x = strtol(p, &e, 10);
        if (e == p) { fprintf(stderr, "unterminated clause line %ld\n", lines + 1); return 2; }
        p = e; printf(" %ld", x);
        if (x == 0) break;
      }
      for (;;) {
        long x = strtol(p, &e, 10);
        if (e == p) { fprintf(stderr, "unterminated hints line %ld\n", lines + 1); return 2; }
        p = e;
        if (x == 0) break;
        if (x < 0) { fprintf(stderr, "RAT hint at line %ld\n", lines + 1); return 2; }
        printf(" %ld", id(x));
      }
      printf(" 0\n"); adds++;
    }
    lines++;
  }
  fflush(stdout);
  fprintf(stderr, "remap-lrat K=%ld N=%ld lines=%ld additions=%ld deletions=%ld\n", K, N, lines, adds, dels);
  return ferror(stdout) ? 1 : 0;
}
