# Every 3-coloring of R^7 has a monochromatic unit square

Zeel Patel, December 2026

In Gasarch, Gezalyan and Parker, *Monochromatic Unit Squares: Exposition and Open Problems* (SIGACT News
Open Problems Column, 2025), d(c) is the least d such that every c-coloring of R^d contains a
monochromatic unit square. Theorem 8.3 there gives d(3) <= 10, because R_3(C_4) = 11, and Open Problem 8.4
asks for better upper bounds. This repository proves

**d(3) <= 7.**

The witness is the Gosset polytope 3_21: its 56 vertices, at edge length 1, cannot be 3-colored without a
monochromatic unit square. A four-page write-up is in [note.pdf](note.pdf).

## The points

Let E8 be the set of x in Z^8 or (Z + 1/2)^8 with x1 + ... + x8 even, and let

    c = (3/4, 3/4, -1/4, -1/4, -1/4, -1/4, -1/4, -1/4).

Take the 56 points x of E8 with x1 + ... + x8 = 0 and |x - c|^2 = 3/2, and scale by 1/sqrt(2). They are the
points of the E7 lattice closest to its deep hole c, they lie in the hyperplane x1 + ... + x8 = 0 (a copy of
R^7), and they are the vertices of the Gosset polytope 3_21. Before scaling they are:

| how many | points |
|---|---|
| 1 | the origin |
| 12 + 15 | e1 - e_j and e2 - e_j for j >= 3; vectors of +-1/2 with x1 = x2 = 1/2 and exactly two more +1/2 |
| 15 + 12 | e1 + e2 - e_i - e_j for 3 <= i < j; vectors with (x1, x2) = (3/2, 1/2) or (1/2, 3/2), one more +1/2 and five -1/2 |
| 1 | (3/2, 3/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2) |

After scaling, any two of the points are at distance 1, sqrt(2) or sqrt(3). Each point has 27 others at
distance 1, and the 56 points contain 1890 unit squares.

## The claim

**Every 19 of the 56 points contain a unit square.** In a 3-coloring of the 56 points some color is used at
least 19 times, because 3 x 18 = 54 < 56, so that color contains a unit square. Every 3-coloring of R^7
restricts to the 56 points, so every 3-coloring of R^7 has a monochromatic unit square, and d(3) <= 7.

The number 19 is sharp: some 18 of the points contain no unit square.

## The same points as signed edges of K8

In other coordinates the 56 points are +-(e_i + e_j - (1/4)(1, ..., 1)) for 1 <= i < j <= 8, so each point
is an edge of K8 with a sign. Four of them form a unit square exactly when, as signed edges, they are

* a 4-cycle of K8 with all four edges of one sign (420 squares),
* a 4-cycle x y w z whose two edges at x are positive and whose two edges at w are negative (840), or
* a perfect matching of K8 with two edges positive and two negative (630).

So a square-free set is a pair of graphs on 8 vertices, G (the positive edges) and H (the negative edges),
with no 4-cycle in either, no two vertices that have a common neighbor in G and a different common neighbor
in H, and no four disjoint edges split two and two between G and H. The claim says |G| + |H| <= 18, with
equality for G = H = three triangles sharing a vertex (the friendship graph). The 28 positive points alone
are the configuration behind the column's bound d(3) <= 10, and since R_3(C_4) = 11 > 8 they can be
3-colored; the 28 negative points add the squares that make 3 colors impossible.

`verify_graph.py` checks this list of squares against brute force and proves both claims again in these
coordinates, with symmetry breaking by the 28 coordinate transpositions and x -> -x, again with LRAT proofs.

## How it was checked

The search that found this set and the proof are both computational. Each check takes under a minute:

    cc -O2 -o lratc lratc.c
    python3 verify56.py
    python3 verify_graph.py

`verify56.py` needs only the Python standard library and a CaDiCaL binary on the PATH (version 2 or later,
for LRAT output). It works in exact rational arithmetic and trusts nothing it did not compute.

1. It enumerates the 56 points and checks that no point of E7 is closer to c. It finds the unit squares by
   brute force over all 367,290 four-point subsets: four sides of squared length 2 and both diagonals of
   squared length 4, before scaling. There are 1890.
2. For each of the 63 reflections of E7 through c (in the roots r of E7, x -> x - ((x - c).r) r), it checks
   that the reflection permutes the 56 points and permutes the 1890 squares.
3. It finds 18 points with no square among them and checks that set directly.
4. It writes "19 points with no square among them" as a SAT formula with symmetry breaking, solves it with
   CaDiCaL and checks the LRAT refutation. The symmetry breaking asks the 0/1 vector of chosen points,
   in a fixed order of the points, to be lexicographically greatest in its orbit, through v >=lex v o g for
   each of the 63 reflections g. Any square-free 19-set has an orbit-maximal image that satisfies this, so
   the formula is satisfiable whenever such a set exists.
5. It also checks the 3-coloring statement directly: 3-colorings with no monochromatic square, plus value
   precedence and v <=lex v o g. That formula is refuted the same way.

Without the symmetry breaking the solver does not finish the 19-point formula in 15 minutes, even with one
point fixed, so the reflections do real work here.

`lratc.c` is a small LRAT checker (RUP steps only, text or binary LRAT). To use a different checker, pass
`--checker PROGRAM`, where `PROGRAM file.cnf file.lrat` prints VERIFIED on success, and add `--text-lrat` if
it reads only text LRAT. `--keep DIR` writes the points, the squares, both formulas and both proofs to DIR.
`verify56.log` is the output of a run.

## Remarks

* The same search in R^6 found nothing. Balls in the E6 lattice of 27, 73, 243 and 343 points, around a
  deep hole or a lattice point, and balls in D6 all have 3-colorings with no monochromatic unit square.
  So I do not know whether d(3) <= 6.
* With four colors the 56 points are colorable. Larger balls in E7 and E8 (up to about 900 points) were
  undecided in short runs, so I have nothing yet on d(4), where the bound in the column is 17.
* For two colors, a 95-point set in R^4 with a short check is in
  [this gist](https://gist.github.com/Kapersky1337/8b85f2b0fdbd148a259010f31df62514).

## Files

| file | contents |
|---|---|
| `note.pdf`, `note.tex` | the write-up |
| `verify56.py` | all the checks above, in the E7 coordinates |
| `verify_graph.py` | the same claims in the signed-edge coordinates, with the list of squares |
| `lratc.c` | the LRAT checker |
| `verify56.log`, `verify_graph.log` | output of runs |
