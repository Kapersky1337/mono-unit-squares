"""Second verifier for d(3) <= 7, in the coordinates where the 56 points are signed edges of K8.

The points. For 1 <= i < j <= 8 let p(ij) = e_i + e_j - (1/4)(1, ..., 1) in R^8, and take the 56 points
+p(ij) and -p(ij). They lie in the hyperplane x1 + ... + x8 = 0 (a copy of R^7), and scaled by 1/sqrt(2)
they are the 56 vertices of the Gosset polytope 3_21 with edge length 1 (the same point set as verify56.py,
in other coordinates). A set of points is a pair of graphs on {1..8}: G = edges ij with +p(ij) chosen,
H = edges ij with -p(ij) chosen.

Lemma (checked in step 1). Four of the points form a unit square exactly when, as signed edges, they are
  (a) a 4-cycle of K8 with all four edges of the same sign, or
  (b) a 4-cycle of K8 whose two edges at one corner are + and whose two edges at the opposite corner are -, or
  (c) a perfect matching of K8 with two edges + and two edges -.
So (G, H) is square-free when G and H have no 4-cycle, no pair of vertices has a common neighbour in G and a
different common neighbour in H, and no four disjoint edges are two from G and two from H.

Claim A. |G| + |H| <= 18 for every square-free pair, i.e. every 19 points contain a unit square.
Equality: G = H = three triangles sharing a vertex (the friendship graph on 7 vertices).
Claim B. Every 3-coloring of the 56 points has a monochromatic unit square (follows from A; checked anyway).

Each claim is an unsatisfiable formula; symmetry breaking uses the 28 transpositions of coordinates and the
map x -> -x (lex-leader, as in verify56.py). CaDiCaL writes an LRAT proof and ./lratc checks it.
usage: python3 verify_graph.py [--solver cadical] [--checker ./lratc] [--text-lrat] [--keep DIR]
"""
import itertools, os, subprocess, sys, tempfile, time
from fractions import Fraction as Fr

args = sys.argv[1:]
HERE = os.path.dirname(os.path.abspath(__file__))
SOLVER = args[args.index('--solver') + 1] if '--solver' in args else 'cadical'
CHECKER = args[args.index('--checker') + 1] if '--checker' in args else os.path.join(HERE, 'lratc')
LOG = os.path.join(HERE, 'verify_graph.log')
TEXT = '--text-lrat' in args
KEEP = args[args.index('--keep') + 1] if '--keep' in args else None

def log(msg):
    print(msg, flush=True)
    with open(LOG, 'a') as f:
        f.write(msg + '\n')

# ---------- 1. points, squares, and the lemma ----------
edges = list(itertools.combinations(range(8), 2))
labels = [(s, e) for s in (1, -1) for e in edges]                    # point k is s * p(e)
pts = [tuple(s * ((1 if t in e else 0) - Fr(1, 4)) for t in range(8)) for s, e in labels]
n = len(pts)
dist2 = lambda p, q: sum((a - b) ** 2 for a, b in zip(p, q))
assert n == 56 and all(sum(p) == 0 and dist2(p, (0,) * 8) == Fr(3, 2) for p in pts)
counts = {}
for p, q in itertools.combinations(pts, 2):
    counts[dist2(p, q)] = counts.get(dist2(p, q), 0) + 1
assert counts == {2: 756, 4: 756, 6: 28}, counts
squares = []
for quad in itertools.combinations(range(n), 4):
    P = [pts[i] for i in quad]
    for a, b, c, d in ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)):
        cyc = (P[a], P[b], P[c], P[d])
        if all(dist2(cyc[k], cyc[(k + 1) % 4]) == 2 for k in range(4)) and \
           dist2(cyc[0], cyc[2]) == 4 and dist2(cyc[1], cyc[3]) == 4:
            squares.append(quad)
            break
index = {lab: k for k, lab in enumerate(labels)}
E = lambda u, v: (min(u, v), max(u, v))
pattern = {'a': set(), 'b': set(), 'c': set()}
for x, y, w, z in itertools.permutations(range(8), 4):               # 4-cycle x - y - w - z - x
    cyc = [E(x, y), E(y, w), E(w, z), E(z, x)]
    for s in (1, -1):
        pattern['a'].add(tuple(sorted(index[(s, e)] for e in cyc)))
    # the two edges at x are +, the two edges at the opposite corner w are -
    pattern['b'].add(tuple(sorted([index[(1, E(x, y))], index[(1, E(x, z))],
                                   index[(-1, E(w, y))], index[(-1, E(w, z))]])))
for perm in itertools.permutations(range(8)):
    m = [E(perm[0], perm[1]), E(perm[2], perm[3]), E(perm[4], perm[5]), E(perm[6], perm[7])]
    pattern['c'].add(tuple(sorted([index[(1, m[0])], index[(1, m[1])], index[(-1, m[2])], index[(-1, m[3])]])))
sizes = {k: len(v) for k, v in pattern.items()}
assert sizes == {'a': 420, 'b': 840, 'c': 630}, sizes
assert set(squares) == pattern['a'] | pattern['b'] | pattern['c'] and len(squares) == 1890
log(f'step 1: 56 points, 1890 unit squares by brute force; they are exactly the 420 one-sign 4-cycles, '
    f'the 840 split 4-cycles and the 630 two-and-two perfect matchings')

# the friendship graph: triangles {2,3,8}, {4,5,8}, {6,7,8} (1-indexed), taken with both signs
F = [E(a - 1, b - 1) for a, b in ((2, 3), (2, 8), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8))]
I = {index[(s, e)] for s in (1, -1) for e in F}
assert len(I) == 18 and not any(set(q) <= I for q in squares)
log('step 2: the friendship graph taken with both signs is a square-free set of 18 points')

# ---------- symmetries: 28 transpositions of coordinates and x -> -x ----------
sqset = set(squares)
gens = []
for i, j in edges:
    sw = lambda t: j if t == i else i if t == j else t
    gens.append([index[(s, E(sw(e[0]), sw(e[1])))] for s, e in labels])
gens.append([index[(-s, e)] for s, e in labels])
for g in gens:
    assert sorted(g) == list(range(n)) and all(tuple(sorted(g[i] for i in q)) in sqset for q in squares)

# ---------- CNF helpers (same as verify56.py) ----------
def at_most(lits, m, nv, cl):
    k = len(lits)
    R = [[0] * (m + 1) for _ in range(k)]
    for i in range(k - 1):
        for j in range(1, m + 1):
            nv += 1; R[i][j] = nv
    cl.append([-lits[0], R[0][1]])
    for j in range(2, m + 1):
        cl.append([-R[0][j]])
    for i in range(1, k - 1):
        cl.append([-lits[i], R[i][1]])
        cl.append([-R[i - 1][1], R[i][1]])
        for j in range(2, m + 1):
            cl.append([-lits[i], -R[i - 1][j - 1], R[i][j]])
            cl.append([-R[i - 1][j], R[i][j]])
        cl.append([-lits[i], -R[i - 1][m]])
    cl.append([-lits[k - 1], -R[k - 2][m]])
    return nv

def lex(vec_eq_clauses, nv, cl, gen_list, cmp_clauses):
    for img in gen_list:
        eq = None
        for t, w in enumerate(img):
            if w == t:
                continue
            pre = [] if eq is None else [-eq]
            for clause in cmp_clauses(t, w):
                cl.append(pre + clause)
            nv += 1; nxt = nv
            for clause in vec_eq_clauses(t, w):
                cl.append(pre + clause + [nxt])
            if eq is not None:
                cl.append([-nxt, eq])
            eq = nxt
    return nv

def write(path, nv, cl):
    with open(path, 'w') as f:
        f.write(f'p cnf {nv} {len(cl)}\n')
        for x in cl:
            f.write(' '.join(map(str, x)) + ' 0\n')

def solve(cnf, prf):
    cmd = [SOLVER, '--lrat=true'] + (['--no-binary'] if TEXT else []) + ['-q', cnf, prf]
    t = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode, time.time() - t

def check(cnf, prf):
    r = subprocess.run([CHECKER, cnf, prf], capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip().splitlines()
    ok = r.returncode == 0 and any('VERIFIED' in l for l in out) and not any('NOT VERIFIED' in l for l in out)
    return ok, out[-1] if out else ''

tmp = KEEP or tempfile.mkdtemp(prefix='gosset56g_')
os.makedirs(tmp, exist_ok=True)

# ---------- 3. Claim A ----------
s = lambda i: i + 1
nv, cl = n, [[-s(i) for i in q] for q in squares]
nv = at_most([-s(i) for i in range(n)], n - 19, nv, cl)                 # at least 19 chosen
nv = lex(lambda t, w: [[-s(t), -s(w)], [s(t), s(w)]], nv, cl, gens, lambda t, w: [[s(t), -s(w)]])
cnf, prf = os.path.join(tmp, 'g19.cnf'), os.path.join(tmp, 'g19.lrat')
write(cnf, nv, cl)
code, secs = solve(cnf, prf)
okA, msg = check(cnf, prf) if code == 20 else (False, f'solver exit {code}')
log(f'step 3: |G| + |H| <= 18, i.e. every 19 points contain a unit square: {"OK" if okA else "FAILED"} '
    f'(solve {secs:.1f}s; {msg})')

# ---------- 4. Claim B ----------
col = lambda i, k: 3 * i + k + 1
nv, cl = 3 * n, []
for i in range(n):
    cl.append([col(i, 0), col(i, 1), col(i, 2)])
    for a, b in itertools.combinations(range(3), 2):
        cl.append([-col(i, a), -col(i, b)])
for q in squares:
    for k in range(3):
        cl.append([-col(i, k) for i in q])
cl.append([col(0, 0)])
for k in (1, 2):
    for t in range(n):
        cl.append([-col(t, k)] + [col(u, k - 1) for u in range(t)])
nv = lex(lambda t, w: [[-col(t, k), -col(w, k)] for k in range(3)], nv, cl, gens,
         lambda t, w: [[-col(t, hi), -col(w, lo)] for hi in range(3) for lo in range(hi)])
cnf, prf = os.path.join(tmp, 'gb.cnf'), os.path.join(tmp, 'gb.lrat')
write(cnf, nv, cl)
code, secs = solve(cnf, prf)
okB, msg = check(cnf, prf) if code == 20 else (False, f'solver exit {code}')
log(f'step 4: every 3-coloring has a monochromatic unit square: {"OK" if okB else "FAILED"} (solve {secs:.1f}s; {msg})')
log('RESULT: d(3) <= 7 verified' if (okA and okB) else 'RESULT: verification FAILED')
