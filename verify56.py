"""Verifier: every 3-coloring of R^7 contains a monochromatic unit square, so d(3) <= 7.

The points. E8 = { x in Z^8 or (Z + 1/2)^8 : x1 + ... + x8 is even }. Let c = (3/4, 3/4, -1/4, ..., -1/4)
and take the 56 points x of E8 with x1 + ... + x8 = 0 and |x - c|^2 = 3/2. Scaled by 1/sqrt(2) they are the
56 vertices of the Gosset polytope 3_21 with edge length 1, and they lie in the hyperplane sum(x) = 0, a copy
of R^7. A unit square is four of the points forming a square of side sqrt(2) before scaling.

Claim A. Every 19 of the 56 points contain a unit square (and 18 do not always: a square-free 18-set exists).
Claim B. Every 3-coloring of the 56 points has a monochromatic unit square.
Claim A implies Claim B at once: in a 3-coloring some color is used on at least 19 of the 56 points.
Both claims are checked here, each as an unsatisfiable formula with an LRAT proof.

Steps (exact rational arithmetic throughout):
  1. Enumerate the 56 points and find all unit squares among them by brute force over all 4-point subsets:
     some cyclic order must have four sides of squared length 2 and both diagonals of squared length 4.
  2. Symmetries. For each root r of E7 (r in E8, |r|^2 = 2, sum(r) = 0), the reflection through c,
     x -> x - ((x - c).r) r, is checked to map the 56 points onto themselves and the squares onto the squares.
  3. Claim A as SAT: choose at least 19 points, no square fully chosen. Symmetry breaking: the 0/1 vector of
     chosen points (in sorted point order) is lexicographically greatest in its orbit, which gives
     v >=lex v o g for every checked symmetry g. That keeps any solution's orbit-maximum, so it is sound.
  4. Claim B as SAT: 3-colorings with no monochromatic square, plus value precedence and v <=lex v o g
     (the lexicographically least coloring in an orbit of symmetries x color permutations satisfies both).
  5. Each formula is solved by CaDiCaL with LRAT output and the proof is checked by ./lratc (or --checker).

usage: python3 verify56.py [--solver cadical] [--checker ./lratc] [--text-lrat] [--keep DIR]
  --checker    any LRAT checker called as CHECKER file.cnf file.lrat that prints VERIFIED on success
  --text-lrat  ask CaDiCaL for text LRAT instead of binary, for checkers that read only text
  --keep DIR   write the points, the squares, both formulas and both proofs to DIR
"""
import itertools, os, subprocess, sys, tempfile, time
from fractions import Fraction as Fr

args = sys.argv[1:]
HERE = os.path.dirname(os.path.abspath(__file__))
SOLVER = args[args.index('--solver') + 1] if '--solver' in args else 'cadical'
CHECKER = args[args.index('--checker') + 1] if '--checker' in args else os.path.join(HERE, 'lratc')
LOG = os.path.join(HERE, 'verify56.log')
TEXT = '--text-lrat' in args
KEEP = args[args.index('--keep') + 1] if '--keep' in args else None

def log(msg):
    print(msg, flush=True)
    with open(LOG, 'a') as f:
        f.write(msg + '\n')

# ---------- 1. points and squares ----------
c = (Fr(3, 4), Fr(3, 4)) + (Fr(-1, 4),) * 6
dist2 = lambda p, q: sum((a - b) ** 2 for a, b in zip(p, q))
pts = []
for vals in ([Fr(v) for v in range(-2, 3)], [Fr(v, 2) for v in (-3, -1, 1, 3)]):
    for x in itertools.product(vals, repeat=8):
        if sum(x) == 0 and dist2(x, c) == Fr(3, 2):   # sum 0 is even, so x is in E8 and in E7
            pts.append(x)
pts.sort()
n = len(pts)
assert n == 56, n
# no point of E7 lies closer to c (c is a deep hole). The box is enough: a point with |x - c|^2 <= 3/2 has
# |x_i - c_i| <= sqrt(3/2) < 5/4 in every coordinate, so x_i is in {-1, 0, 1} or {-1/2, 1/2, 3/2}.
closer = [x for vals in ([Fr(v) for v in range(-2, 3)], [Fr(v, 2) for v in (-3, -1, 1, 3)])
          for x in itertools.product(vals, repeat=8) if sum(x) == 0 and dist2(x, c) < Fr(3, 2)]
assert not closer
squares = []
for quad in itertools.combinations(range(n), 4):
    P = [pts[i] for i in quad]
    for a, b, cc, d in ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)):
        cyc = (P[a], P[b], P[cc], P[d])
        if all(dist2(cyc[k], cyc[(k + 1) % 4]) == 2 for k in range(4)) and \
           dist2(cyc[0], cyc[2]) == 4 and dist2(cyc[1], cyc[3]) == 4:
            squares.append(quad)
            break
nbrs = sum(1 for p, q in itertools.combinations(pts, 2) if dist2(p, q) == 2)
log(f'step 1: {n} points, {nbrs} pairs at distance 1 (each point has {2 * nbrs // n} neighbors), '
    f'{len(squares)} unit squares among the {len(list(itertools.combinations(range(n), 4)))} four-point subsets')

# ---------- 2. symmetries ----------
roots = []
for i, j in itertools.combinations(range(8), 2):
    v = [Fr(0)] * 8; v[i] = Fr(1); v[j] = Fr(-1); roots.append(tuple(v))
for plus in itertools.combinations(range(8), 4):
    if 0 in plus:   # one root from each pair +-r: the reflection is the same
        roots.append(tuple(Fr(1, 2) if k in plus else Fr(-1, 2) for k in range(8)))
assert len(roots) == 63 and all(sum(r) == 0 and sum(x * x for x in r) == 2 for r in roots)
index = {p: i for i, p in enumerate(pts)}
sqset = set(squares)
gens = []
for r in roots:
    img = []
    for p in pts:
        t = sum((a - b) * x for a, b, x in zip(p, c, r))
        q = tuple(a - t * x for a, x in zip(p, r))
        assert q in index, 'reflection leaves the point set'
        img.append(index[q])
    assert sorted(img) == list(range(n))
    assert all(tuple(sorted(img[i] for i in s)) in sqset for s in squares), 'reflection breaks a square'
    gens.append(img)
log(f'step 2: all {len(gens)} reflections through c in the roots of E7 permute the points and the squares')

# ---------- CNF helpers ----------
def at_most(lits, m, nv, cl):
    """Sinz sequential counter: at most m of lits are true. Returns new nv."""
    k = len(lits)
    if m >= k:
        return nv
    if m == 0:
        cl.extend([[-l] for l in lits])
        return nv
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

def solve(cnf, prf=None):
    cmd = [SOLVER, '--lrat=true'] + (['--no-binary'] if TEXT else []) + ['-q', cnf, prf] if prf else [SOLVER, cnf]
    t = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode, r.stdout, time.time() - t

def check(cnf, prf):
    r = subprocess.run([CHECKER, cnf, prf], capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip().splitlines()
    ok = r.returncode == 0 and any('VERIFIED' in l for l in out) and not any('NOT VERIFIED' in l for l in out)
    return ok, out[-1] if out else ''

tmp = KEEP or tempfile.mkdtemp(prefix='gosset56_')
os.makedirs(tmp, exist_ok=True)
if KEEP:
    with open(os.path.join(tmp, 'points.txt'), 'w') as f:
        f.write('# the 56 points, numbered 0..55 in this order; scale by 1/sqrt(2) for unit edges\n')
        for p in pts:
            f.write(' '.join(str(v) for v in p) + '\n')
    with open(os.path.join(tmp, 'squares.txt'), 'w') as f:
        f.write('# the 1890 unit squares, as four point numbers each\n')
        for q in squares:
            f.write(' '.join(map(str, q)) + '\n')

# ---------- 3. Claim A ----------
def claimA(k, sb):
    s = lambda i: i + 1
    nv, cl = n, [[-s(i) for i in q] for q in squares]
    nv = at_most([-s(i) for i in range(n)], n - k, nv, cl)          # at least k chosen
    if sb:
        nv = lex(lambda t, w: [[-s(t), -s(w)], [s(t), s(w)]], nv, cl, gens,
                 lambda t, w: [[s(t), -s(w)]])                        # v[t] >= v[w] at first difference
    return nv, cl

nv, cl = claimA(18, sb=False)
cnf = os.path.join(tmp, 'a18.cnf'); write(cnf, nv, cl)
code, out, _ = solve(cnf)
assert code == 10, 'expected a square-free 18-set'
model = {int(v) for line in out.splitlines() if line.startswith('v ') for v in line.split()[1:]}
chosen = [i for i in range(n) if (i + 1) in model]
assert len(chosen) >= 18 and not any(all(i in chosen for i in q) for q in squares)
log(f'step 3a: a square-free set of {len(chosen)} points exists, e.g. point numbers {chosen[:18]}')
nv, cl = claimA(19, sb=True)
cnf = os.path.join(tmp, 'a19.cnf'); prf = os.path.join(tmp, 'a19.lrat'); write(cnf, nv, cl)
code, _, secs = solve(cnf, prf)
ok, msg = check(cnf, prf) if code == 20 else (False, f'solver exit {code}')
log(f'step 3b: every 19 points contain a unit square: {"OK" if ok else "FAILED"} (solve {secs:.1f}s; {msg})')
okA = ok

# ---------- 4. Claim B ----------
col = lambda i, k: 3 * i + k + 1
nv = 3 * n
cl = []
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
cnf = os.path.join(tmp, 'b.cnf'); prf = os.path.join(tmp, 'b.lrat'); write(cnf, nv, cl)
code, _, secs = solve(cnf, prf)
ok, msg = check(cnf, prf) if code == 20 else (False, f'solver exit {code}')
log(f'step 4: every 3-coloring has a monochromatic unit square: {"OK" if ok else "FAILED"} (solve {secs:.1f}s; {msg})')
log('RESULT: d(3) <= 7 verified' if (okA and ok) else 'RESULT: verification FAILED')
