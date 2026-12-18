#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Exhaustive verification of the Rule 110 sensitivity witness, and exact
computation of the sensitivity radius of all 256 elementary cellular automata.

Everything checked here is FINITE and computed exactly -- no sampling:
  A. The two local facts underlying the left-front lemma.
  B. The left-front invariant, by direct simulation.
  C. The sensitivity witness at distance exactly n (Rule 110).
  D. The exact sensitivity radius rho(n) of all 256 elementary rules, by
     complete enumeration of the 2^(2n+1) configurations of the cone.
  E. The declared-neighbourhood counterexample: the cone can be left unsaturated
     without changing the dynamics or the computational power.
"""

import sys
import numpy as np

# ---------------------------------------------------------------------------
# Elementary cellular automata
# ---------------------------------------------------------------------------

def psi(rule, a, b, c):
    """Local table of elementary rule `rule` (Wolfram numbering)."""
    return (rule >> (4 * a + 2 * b + c)) & 1

def step(rule, cfg):
    """One step on a finite list; cells beyond the ends are quiescent (0)."""
    W = len(cfg)
    return [psi(rule,
                cfg[i - 1] if i - 1 >= 0 else 0,
                cfg[i],
                cfg[i + 1] if i + 1 < W else 0)
            for i in range(W)]

# ---------------------------------------------------------------------------
# A. The two local facts
# ---------------------------------------------------------------------------

def check_local_facts(rule=110):
    print(f"A. Local facts of rule {rule}")
    table = {(a, b, c): psi(rule, a, b, c)
             for a in (0, 1) for b in (0, 1) for c in (0, 1)}
    for (a, b, c), v in sorted(table.items(), reverse=True):
        print(f"     psi({a},{b},{c}) = {v}")
    f1 = (table[(0, 0, 0)] == 0)   # quiescence: the all-zero configuration is fixed
    f2 = (table[(0, 0, 1)] == 1)   # the left front advances by exactly one cell
    print(f"   quiescence   psi(0,0,0)=0 : {f1}")
    print(f"   front        psi(0,0,1)=1 : {f2}")
    return f1 and f2

# ---------------------------------------------------------------------------
# B & C. Left-front lemma and sensitivity witness
# ---------------------------------------------------------------------------

def check_witness(rule=110, nmax=300):
    """For each n: x = 0 and y = 1_{p+n} differ only at p+n, which is at
    distance exactly n from p; and phi^n(y)(p) = 1 != 0 = phi^n(x)(p)."""
    print(f"\nB/C. Sensitivity witness at distance n (rule {rule}), n = 1..{nmax}")
    margin = 4
    for n in range(1, nmax + 1):
        W = 2 * n + 1 + 2 * margin        # window [p-n-margin, p+n+margin]
        p = n + margin                    # index of the target inside the window
        src = p + n                       # perturbed cell, at distance n

        y = [0] * W
        y[src] = 1
        front = src
        for t in range(n):
            y = step(rule, y)
            front -= 1
            # invariant: the leftmost 1 sits exactly at `front`
            if y[front] != 1 or any(y[j] != 0 for j in range(front)):
                print(f"   FAIL: front invariant broken at n={n}, t={t+1}")
                return False
        if not (y[p] == 1 and front == p):
            print(f"   FAIL: witness invalid at n={n}")
            return False
    print(f"   front invariant verified at every step, n = 1..{nmax}")
    print(f"   witness valid: phi^n(1_(p+n))(p) = 1  and  phi^n(0)(p) = 0")
    print(f"   distance(p+n, p) = n  =>  rho(n) >= n, and rho(n) <= n (cone)")
    print(f"   hence rho(n) = n : the cone is saturated.")
    return True

# ---------------------------------------------------------------------------
# D. Exact sensitivity radius of the 256 elementary rules
# ---------------------------------------------------------------------------

def exact_sensitivity_radius(nmax=7):
    """rho_rule(n) = max{ |j| : cell p+j is sensitive for some x }.

    COMPLETE enumeration of the 2^(2n+1) configurations of the cone, so the
    result is exact rather than a lower bound."""
    print(f"\nD. Exact sensitivity radius rho(n), 256 elementary rules, n <= {nmax}")
    radii = {}
    for n in range(1, nmax + 1):
        W = 2 * n + 1
        total = 1 << W
        idx = np.arange(total, dtype=np.int64)
        # bits[:, j] = value of the cell with index j (cell p-n+j)
        bits = ((idx[:, None] >> np.arange(W)[None, :]) & 1).astype(np.int8)
        for rule in range(256):
            table = np.array([(rule >> i) & 1 for i in range(8)], dtype=np.int8)
            cur = bits
            for _ in range(n):
                left = np.concatenate([np.zeros((total, 1), np.int8), cur[:, :-1]], 1)
                right = np.concatenate([cur[:, 1:], np.zeros((total, 1), np.int8)], 1)
                cur = table[4 * left + 2 * cur + right]
            F = cur[:, n]                     # value at p after n steps
            r = 0
            for j in range(W):
                if np.any(F != F[idx ^ (1 << j)]):
                    r = max(r, abs(j - n))
            radii.setdefault(rule, {})[n] = r
    return radii

def report_radii(radii, nmax, highlight=(110, 90, 30, 0, 204, 170, 3, 4)):
    saturated = sorted(r for r, d in radii.items() if all(d[n] == n for n in d))
    frozen = sorted(r for r, d in radii.items() if all(d[n] == 0 for n in d))
    partial = sorted(r for r in radii if r not in saturated and r not in frozen)
    print(f"   saturated cone (rho(n)=n for all n <= {nmax}) : "
          f"{len(saturated)} of 256")
    print(f"   partial propagation (0 < rho(n) < n)         : "
          f"{len(partial)} of 256")
    print(f"   no propagation (rho(n)=0)                    : "
          f"{len(frozen)} of 256 -> {frozen}")
    print(f"   is rule 110 saturated? {110 in saturated}")
    print("\n   selected rules:")
    head = "   rule  |" + "".join(f" n={n:<2d}" for n in range(1, nmax + 1))
    print(head)
    print("   " + "-" * (len(head) - 3))
    for r in highlight:
        row = "".join(f" {radii[r][n]:<4d}" for n in range(1, nmax + 1))
        print(f"   {r:<5d} |{row}")
    return saturated

# ---------------------------------------------------------------------------
# E. Declared-neighbourhood counterexample
# ---------------------------------------------------------------------------

def check_declared_neighbourhood(radii, rule=110, declared_radius=3, nmax=7):
    """Rule 110 remains local for a declared neighbourhood of radius 3 (psi
    simply ignores its outermost arguments). The dynamics, hence Turing-
    completeness, are unchanged; but the declared cone N^(n) has radius 3n while
    the true sensitivity radius is still n."""
    print(f"\nE. Declared-neighbourhood counterexample "
          f"(rule {rule}, declared radius {declared_radius})")
    ok = True
    for n in range(1, nmax + 1):
        cone_radius = declared_radius * n
        rho = radii[rule][n]
        if rho != n or cone_radius <= rho:
            ok = False
        print(f"   n={n}: declared cone radius = {cone_radius:>2d}, "
              f"sensitivity radius = {rho:>2d}  -> saturated: {rho == cone_radius}")
    print("   The dynamics is identical to rule 110 (psi ignores its arguments")
    print("   at distance 2 and 3), hence Turing-complete, yet the cone is not")
    print("   saturated: Turing-completeness does not imply saturation.")
    return ok

# ---------------------------------------------------------------------------

def check_rule90_separation(radii, nmax=7, card_nmax=12):
    """Rule 90 separates anticipation from computational shortcutting.

    The paper claims phi^n(x)(p) depends on exactly 2^(popcount(n)) cells (the
    odd binomial coefficients of row n, by Kummer/Lucas), while the sensitivity
    radius is n. Small cardinality means a cheap shortcut; full radius means no
    anticipation. We verify both by exact computation."""
    print(f"\nF. Rule 90: small sensitive set, full sensitivity radius")
    ok = True
    print("   n   |S(0,n)|  2^popcount(n)   rho(n)")
    for n in range(1, card_nmax + 1):
        W = 2 * n + 1
        base = [0] * W

        def value(cfg):
            c = cfg[:]
            for _ in range(n):
                c = step(90, c)
            return c[n]

        ref = value(base)
        card = 0
        for j in range(W):
            c = base[:]
            c[j] = 1
            if value(c) != ref:
                card += 1
        predicted = 1 << bin(n).count("1")
        rho = radii[90][n] if n <= nmax else None
        if card != predicted or (rho is not None and rho != n):
            ok = False
        print(f"   {n:<3d} {card:<9d} {predicted:<15d} "
              f"{rho if rho is not None else '-'}")
    print("   cardinality matches 2^popcount(n) at every n  ->  O(log n) shortcut")
    print("   radius equals n                               ->  no anticipation")
    print("   the two notions are therefore independent.")
    return ok


def check_symmetry_classes(radii, nmax=7):
    """Elementary rules come in equivalence classes under left-right reflection
    and 0<->1 conjugation (88 classes). We check that rho is constant on each
    class, and report the counts per class rather than per rule."""
    print("\nG. Equivalence classes under reflection and conjugation")

    def refl(rule):
        out = 0
        for a in (0, 1):
            for b in (0, 1):
                for c in (0, 1):
                    if (rule >> (4 * c + 2 * b + a)) & 1:
                        out |= 1 << (4 * a + 2 * b + c)
        return out

    def conj(rule):
        out = 0
        for i in range(8):
            if not ((rule >> (7 - i)) & 1):
                out |= 1 << i
        return out

    seen, classes = set(), []
    for rule in range(256):
        if rule in seen:
            continue
        orbit, changed = {rule}, True
        while changed:
            changed = False
            for x in list(orbit):
                for y in (refl(x), conj(x)):
                    if y not in orbit:
                        orbit.add(y)
                        changed = True
        seen |= orbit
        classes.append(sorted(orbit))

    invariant = all(
        len({tuple(radii[x][n] for n in range(1, nmax + 1)) for x in cl}) == 1
        for cl in classes)

    def kind(rule):
        d = radii[rule]
        if all(d[n] == n for n in d):
            return "saturated"
        if all(d[n] == 0 for n in d):
            return "frozen"
        return "partial"

    counts = {"saturated": 0, "partial": 0, "frozen": 0}
    for cl in classes:
        counts[kind(cl[0])] += 1

    print(f"   number of classes            : {len(classes)} (expected 88)")
    print(f"   rho constant on every class  : {invariant}")
    print(f"   saturated / partial / frozen : "
          f"{counts['saturated']} / {counts['partial']} / {counts['frozen']}")
    return (len(classes) == 88) and invariant


def main():
    nmax = 7
    a = check_local_facts(110)
    b = check_witness(110, nmax=300)
    radii = exact_sensitivity_radius(nmax)
    saturated = report_radii(radii, nmax)
    d = (110 in saturated) and (90 in saturated)
    e = check_declared_neighbourhood(radii, 110, 3, nmax)
    f = check_rule90_separation(radii, nmax)
    g = check_symmetry_classes(radii, nmax)

    print("\n" + "=" * 78)
    allok = a and b and d and e and f and g
    print("OVERALL:", "ALL CHECKS PASS" if allok else "FAILURE")
    print("=" * 78)
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
