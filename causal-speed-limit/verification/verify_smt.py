#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
SMT verification (Z3) of the general theorems.

The theorems are quantified UNIVERSALLY over the local rule: each cell's
transition function is an UNINTERPRETED function of its neighbours. Z3 must
therefore establish the result for all local rules at once -- including
non-homogeneous ones -- and for all configurations. The readout `dec` of a
predictor is likewise uninterpreted, so no computability is assumed anywhere.

An `unsat` answer to the negation of a statement means the statement is proved
on that instance.

Checked:
  T1   Causal cone         : x|N^(n)(A) = y|N^(n)(A)  =>  phi^n(x)|A = phi^n(y)|A
  T1'  Sharpness of T1     : the cone is optimal (dropping one layer breaks it)
  T2   Information barrier : a predictor (D, m, dec) cannot distinguish two
                             configurations agreeing on N^(m)(D)
  T2'  Sharpness of T2     : with N^(m-1)(D) there are local rules for which
                             prediction genuinely fails
"""

import sys
from z3 import Function, IntSort, Int, Solver, Or, And, sat, unsat

# ---------------------------------------------------------------------------
# Geometries (neighbourhood graph: reflexive, symmetric, locally finite)
# ---------------------------------------------------------------------------

def ring(M, radius=1):
    """Ring Z/MZ with neighbourhood of the given radius. No boundary."""
    cells = list(range(M))
    def nbr(i):
        return sorted({(i + d) % M for d in range(-radius, radius + 1)})
    return cells, nbr, f"ring M={M} radius={radius}"

def torus2d(W, H):
    """Two-dimensional torus W x H with von Neumann neighbourhood."""
    cells = [(a, b) for a in range(W) for b in range(H)]
    def nbr(c):
        a, b = c
        return sorted({(a, b), ((a + 1) % W, b), ((a - 1) % W, b),
                       (a, (b + 1) % H), (a, (b - 1) % H)})
    return cells, nbr, f"2D torus {W}x{H} (von Neumann)"

def random_graph(M, seed=0):
    """An arbitrary reflexive symmetric graph (abstract neighbourhood structure)."""
    import random
    rng = random.Random(seed)
    adj = {i: {i} for i in range(M)}
    for _ in range(int(1.6 * M)):
        i, j = rng.randrange(M), rng.randrange(M)
        adj[i].add(j)
        adj[j].add(i)
    cells = list(range(M))
    def nbr(i):
        return sorted(adj[i])
    return cells, nbr, f"arbitrary graph M={M} seed={seed}"

# ---------------------------------------------------------------------------
# Combinatorial causal cone N^(n)(A)
# ---------------------------------------------------------------------------

def cone(nbr, A, n):
    cur = set(A)
    for _ in range(n):
        nxt = set()
        for q in cur:
            nxt.update(nbr(q))
        cur = nxt
    return cur

# ---------------------------------------------------------------------------
# Symbolic orbit
# ---------------------------------------------------------------------------

def build_orbit(cells, nbr, psi, T, tag, alphabet):
    """Return (v, constraints) with v[t][cell] the symbolic value at time t."""
    cons = []
    v = [dict() for _ in range(T + 1)]
    for c in cells:
        x = Int(f"{tag}_0_{c}")
        cons.append(And(x >= 0, x < alphabet))
        v[0][c] = x
    for t in range(T):
        for c in cells:
            v[t + 1][c] = psi[c](*[v[t][q] for q in nbr(c)])
    return v, cons

def make_psi(cells, nbr, homogeneous=False):
    """One uninterpreted local transition function per cell.

    Non-homogeneous by default, so the proved statement is stronger than the
    one restricted to homogeneous cellular automata."""
    psi = {}
    if homogeneous:
        shared = {}
        for c in cells:
            d = len(nbr(c))
            if d not in shared:
                shared[d] = Function(f"psi_ar{d}", *([IntSort()] * d), IntSort())
            psi[c] = shared[d]
    else:
        for c in cells:
            d = len(nbr(c))
            psi[c] = Function(f"psi_{c}", *([IntSort()] * d), IntSort())
    return psi

# ---------------------------------------------------------------------------
# T1 -- causal cone
# ---------------------------------------------------------------------------

def check_T1(geom, A, n, alphabet=2, shrink=0, homogeneous=False):
    """shrink=0 : exact hypothesis N^(n)(A)    -> expect unsat (theorem holds)
       shrink=1 : weakened to N^(n-1)(A)       -> expect sat (cone is optimal)"""
    cells, nbr, name = geom
    psi = make_psi(cells, nbr, homogeneous)
    x, cx = build_orbit(cells, nbr, psi, n, "x", alphabet)
    y, cy = build_orbit(cells, nbr, psi, n, "y", alphabet)
    s = Solver()
    s.add(cx + cy)
    K = cone(nbr, A, max(n - shrink, 0))
    for c in K:
        s.add(x[0][c] == y[0][c])
    s.add(Or([x[n][p] != y[n][p] for p in A]))
    return s.check(), name, len(K)

# ---------------------------------------------------------------------------
# T2 -- information barrier
# ---------------------------------------------------------------------------

def check_T2(geom, R, D, n, m, alphabet=2, shrink=0, homogeneous=False):
    """A predictor is (D, m, dec) with dec : Sigma^D -> Sigma^R UNINTERPRETED
    satisfying dec(phi^m(x)|D) = phi^n(x)|R.

    shrink=0 : witness agreeing on N^(m)(D)   -> expect unsat (theorem holds)
    shrink=1 : witness agreeing on N^(m-1)(D) -> expect sat (barrier is optimal)
    """
    cells, nbr, name = geom
    psi = make_psi(cells, nbr, homogeneous)
    T = max(n, m)
    x, cx = build_orbit(cells, nbr, psi, T, "x", alphabet)
    y, cy = build_orbit(cells, nbr, psi, T, "y", alphabet)

    Dl, Rl = sorted(D, key=str), sorted(R, key=str)
    dec = [Function(f"dec_{j}", *([IntSort()] * len(Dl)), IntSort())
           for j in range(len(Rl))]

    s = Solver()
    s.add(cx + cy)
    # the predictor is correct on both configurations
    for v in (x, y):
        argv = [v[m][c] for c in Dl]
        for j, p in enumerate(Rl):
            s.add(dec[j](*argv) == v[n][p])
    # the two configurations are indistinguishable to the device at time m
    K = cone(nbr, D, max(m - shrink, 0))
    for c in K:
        s.add(x[0][c] == y[0][c])
    # yet their futures on the target differ
    s.add(Or([x[n][p] != y[n][p] for p in Rl]))
    return s.check(), name, len(K)

# ---------------------------------------------------------------------------

def run():
    ok = True
    def report(label, got, want):
        nonlocal ok
        good = (got == want)
        ok = ok and good
        print(f"  [{'PASS' if good else 'FAIL'}] {label:<58} -> {got}")

    print("=" * 78)
    print("T1  CAUSAL CONE  (negation expected: unsat)")
    print("=" * 78)
    cases = [
        (ring(9), {0}, 3), (ring(11), {0}, 4), (ring(13), {0, 5}, 3),
        (ring(11, radius=2), {0}, 2), (torus2d(4, 4), {(0, 0)}, 2),
        (random_graph(9, seed=1), {0}, 3), (random_graph(10, seed=7), {2, 5}, 2),
    ]
    for geom, A, n in cases:
        r, name, k = check_T1(geom, A, n)
        report(f"{name}, A={sorted(A, key=str)}, n={n}  (|cone|={k})", r, unsat)

    print()
    print("  Sharpness: hypothesis weakened to N^(n-1)(A) -> sat expected")
    for geom, A, n in cases[:4]:
        r, name, k = check_T1(geom, A, n, shrink=1)
        report(f"{name}, A={sorted(A, key=str)}, n={n}  (|cone|={k})", r, sat)

    print()
    print("  Homogeneous variant (same psi everywhere) -> unsat expected")
    for geom, A, n in cases[:3]:
        r, name, k = check_T1(geom, A, n, homogeneous=True)
        report(f"{name}, A={sorted(A, key=str)}, n={n}", r, unsat)

    print()
    print("=" * 78)
    print("T2  INFORMATION BARRIER  (negation expected: unsat)")
    print("=" * 78)
    cases2 = [
        (ring(13), {0}, {0}, 4, 2),
        (ring(13), {0}, {0}, 5, 1),
        (ring(15), {0, 1}, {0}, 4, 3),
        (ring(13), {0}, {3}, 4, 2),
        (ring(13), {0}, {0, 6}, 3, 1),
        (torus2d(5, 5), {(0, 0)}, {(0, 0)}, 3, 1),
        (random_graph(11, seed=3), {0}, {0}, 3, 1),
    ]
    for geom, R, D, n, m in cases2:
        r, name, _ = check_T2(geom, R, D, n, m)
        report(f"{name}, R={sorted(R, key=str)}, D={sorted(D, key=str)}, "
               f"n={n}, m={m}", r, unsat)

    print()
    print("  Sharpness: witness agreeing only on N^(m-1)(D) -> sat expected")
    print("  (there is then a local rule and a pair of configurations that")
    print("   defeat the predictor: the barrier N^(m)(D) is optimal)")
    for geom, R, D, n, m in cases2[:5]:
        r, name, _ = check_T2(geom, R, D, n, m, shrink=1)
        report(f"{name}, R={sorted(R, key=str)}, D={sorted(D, key=str)}, "
               f"n={n}, m={m}", r, sat)

    print()
    print("=" * 78)
    print("OVERALL:", "ALL CHECKS PASS" if ok else "FAILURE")
    print("=" * 78)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(run())
