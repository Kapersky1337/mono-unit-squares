/* Small LRAT checker: RUP steps only (a RAT hint is reported as an error).
 * usage: lratc formula.cnf proof.lrat
 * Reads text LRAT ("<id> <lits> 0 <hints> 0", "<id> d <ids> 0") or binary LRAT ('a' / 'd' records with
 * variable-length numbers 2|x| + sign). Prints "VERIFIED ..." and exits 0 only when the empty clause is
 * derived and every addition before it passed its RUP check.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int *lits; int n; } Clause;
static Clause *cls = NULL; static long cap = 0;
static signed char *val = NULL; static long nvars = 0;

static void ensure(long id) {
    if (id < cap) return;
    long nc = cap ? cap : 1024;
    while (nc <= id) nc *= 2;
    cls = realloc(cls, nc * sizeof(Clause));
    memset(cls + cap, 0, (nc - cap) * sizeof(Clause));
    cap = nc;
}
static void ensure_var(long v) {
    if (v < nvars) return;
    long nn = nvars ? nvars : 1024;
    while (nn <= v) nn *= 2;
    val = realloc(val, nn);
    memset(val + nvars, 0, nn - nvars);
    nvars = nn;
}
static inline int litval(int l) { signed char x = val[abs(l)]; return l > 0 ? x : -x; }
static inline void setlit(int l) { val[abs(l)] = l > 0 ? 1 : -1; }

static unsigned char *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    unsigned char *b = malloc(n + 1);
    if (fread(b, 1, n, f) != (size_t)n) { fclose(f); return NULL; }
    fclose(f); b[n] = 0; *len = n; return b;
}

/* text tokens */
static unsigned char *T; static size_t TL, TP;
static int tnext(long *x) { /* 1 number, 2 'd', 0 end */
    while (TP < TL && (T[TP] == ' ' || T[TP] == '\n' || T[TP] == '\r' || T[TP] == '\t')) TP++;
    if (TP >= TL) return 0;
    if (T[TP] == 'd') { TP++; return 2; }
    int s = 1; long v = 0;
    if (T[TP] == '-') { s = -1; TP++; }
    if (TP >= TL || T[TP] < '0' || T[TP] > '9') { fprintf(stdout, "parse error at byte %zu\n", TP); exit(1); }
    while (TP < TL && T[TP] >= '0' && T[TP] <= '9') v = v * 10 + (T[TP++] - '0');
    *x = s * v; return 1;
}
/* binary numbers */
static int bnext(long *x) {
    unsigned long u = 0; int shift = 0;
    while (TP < TL) {
        unsigned char b = T[TP++];
        u |= (unsigned long)(b & 0x7f) << shift;
        if (!(b & 0x80)) { *x = (u & 1) ? -(long)(u >> 1) : (long)(u >> 1); return 1; }
        shift += 7;
        if (shift > 56) break;
    }
    printf("truncated binary number\n"); exit(1);
}

static int *buf; static long bufcap = 1 << 20;
static int *trail;

static void add_clause(long id, int *lits, int n) {
    ensure(id);
    if (cls[id].lits) free(cls[id].lits);
    cls[id].lits = malloc(sizeof(int) * (n ? n : 1));
    memcpy(cls[id].lits, lits, sizeof(int) * n); cls[id].n = n;
    for (int i = 0; i < n; i++) ensure_var(abs(lits[i]));
}

int main(int argc, char **argv) {
    if (argc < 3) { printf("usage: lratc formula.cnf proof.lrat\n"); return 2; }
    buf = malloc(sizeof(int) * bufcap); trail = malloc(sizeof(int) * bufcap);
    size_t n;
    T = slurp(argv[1], &n); if (!T) { printf("cannot read cnf\n"); return 2; }
    TL = n; TP = 0;
    long id = 0; int bn = 0;
    while (TP < TL) {   /* DIMACS: skip comment and header lines */
        while (TP < TL && (T[TP] == ' ' || T[TP] == '\n' || T[TP] == '\r' || T[TP] == '\t')) TP++;
        if (TP < TL && (T[TP] == 'c' || T[TP] == 'p')) { while (TP < TL && T[TP] != '\n') TP++; continue; }
        long x; if (!tnext(&x)) break;
        if (x == 0) { add_clause(++id, buf, bn); bn = 0; }
        else { if (bn >= bufcap) { printf("clause too long\n"); return 2; } buf[bn++] = (int)x; }
    }
    long ninput = id; free(T);
    T = slurp(argv[2], &n); if (!T) { printf("cannot read proof\n"); return 2; }
    TL = n; TP = 0;
    int binary = TL > 0 && (T[0] == 'a' || T[0] == 'd');
    long steps = 0, last = ninput;
    for (;;) {
        long cid, x; int kind;
        if (binary) {
            if (TP >= TL) break;
            unsigned char t = T[TP++];
            if (t == 'd') { for (;;) { bnext(&x); if (x == 0) break;
                    if (x > 0 && x < cap && cls[x].lits) { free(cls[x].lits); cls[x].lits = NULL; } } continue; }
            if (t != 'a') { printf("bad binary record byte %d at %zu\n", t, TP - 1); return 1; }
            bnext(&cid);
        } else {
            kind = tnext(&cid); if (!kind) break;
            if (kind != 1) { printf("parse error\n"); return 1; }
            long save = TP; kind = tnext(&x);
            if (kind == 2) { for (;;) { kind = tnext(&x); if (kind != 1 || x == 0) break;
                    if (x > 0 && x < cap && cls[x].lits) { free(cls[x].lits); cls[x].lits = NULL; } } continue; }
            TP = save;
        }
        if (cid <= last) { printf("clause id %ld not increasing\n", cid); return 1; }
        last = cid;
        bn = 0;
        for (;;) { if (binary) bnext(&x); else if (tnext(&x) != 1) { printf("parse error\n"); return 1; }
            if (x == 0) break; if (bn >= bufcap) { printf("clause too long\n"); return 1; } buf[bn++] = (int)x; }
        int tn = 0, conflict = 0;
        for (int i = 0; i < bn; i++) {
            ensure_var(abs(buf[i]));
            int v = litval(buf[i]);
            if (v == 1) conflict = 1;                 /* clause contains l and -l */
            else if (v == 0) { setlit(-buf[i]); trail[tn++] = buf[i]; }
        }
        for (;;) {
            long h; if (binary) bnext(&h); else if (tnext(&h) != 1) { printf("parse error\n"); return 1; }
            if (h == 0) break;
            if (conflict) continue;
            if (h < 0) { printf("RAT hint at step %ld: unsupported\n", cid); return 1; }
            if (h >= cap || !cls[h].lits) { printf("missing hint clause %ld at step %ld\n", h, cid); return 1; }
            Clause *C = &cls[h]; int unassigned = 0, unit = 0, sat = 0;
            for (int i = 0; i < C->n; i++) {
                int v = litval(C->lits[i]);
                if (v == 1) { sat = 1; break; }
                if (v == 0) { unassigned++; unit = C->lits[i]; }
            }
            if (sat) { printf("hint %ld satisfied at step %ld\n", h, cid); return 1; }
            if (unassigned == 0) { conflict = 1; continue; }
            if (unassigned > 1) { printf("hint %ld not unit at step %ld\n", h, cid); return 1; }
            setlit(unit); trail[tn++] = -unit;
            if (tn >= bufcap) { printf("trail overflow\n"); return 1; }
        }
        for (int i = 0; i < tn; i++) val[abs(trail[i])] = 0;
        if (!conflict) { printf("step %ld: hints do not reach a conflict\n", cid); return 1; }
        add_clause(cid, buf, bn);
        steps++;
        if (bn == 0) {
            printf("VERIFIED - empty clause at step %ld; %ld checked additions over %ld input clauses (%s LRAT)\n",
                   cid, steps, ninput, binary ? "binary" : "text");
            return 0;
        }
    }
    printf("NOT VERIFIED - no empty clause (%ld steps)\n", steps);
    return 1;
}
