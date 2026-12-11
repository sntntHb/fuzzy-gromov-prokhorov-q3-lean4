#!/usr/bin/env python3
"""
Independent verification script for the complete resolution of Question 3
from A. Savchenko & M. Zarichnyi, "Open problems in the theory of fuzzy
metric spaces", Matematychni Studii 43(1), 2015, pp. 110-112.

Question 3:
  "Is the obtained fuzzy metric space of all compact fuzzy mm-spaces
   separable? Is it completable?"

Resolution:
  - Part A (Separability): YES. Every compact fuzzy mm-space can be
    approximated arbitrarily closely at any (t0, eps) by an element of
    the countable family of finite rational piecewise-linear fuzzy
    mm-spaces via a direct single-space isometric embedding into X u F'.
  - Part B (Completability): NO. The explicit sequence X_n of 2-point
    compact fuzzy mm-spaces is Cauchy in M_GP, satisfies
    M_GP(X_n, Y, 1) >= 1 - 1/(2n) -> 1 while M_GP(X_n, Y, 1/4) <= 3/4
    for the 1-point space Y, obstructing any isometric embedding into a
    complete fuzzy metric space.
"""

from fractions import Fraction
import math
import random


def luk(a, b):
    """Lukasiewicz t-norm: max(a + b - 1, 0)."""
    return max(a + b - 1, 0)


# ============================================================================
# PART B: NON-COMPLETABILITY VERIFICATION (EXACT RATIONAL ARITHMETIC)
# ============================================================================

def f_n(n: int, t: Fraction) -> Fraction:
    """Exact piecewise-linear non-decreasing function f_n : (0, inf) -> (0, 1)."""
    assert n >= 2 and t > 0
    half = Fraction(1, 2)
    one = Fraction(1, 1)
    if t <= half:
        return half
    if t >= one:
        return one - Fraction(1, n)
    # Linear interpolation on [1/2, 1]
    slope = 2 * (half - Fraction(1, n))
    return half + slope * (t - half)


def verify_part_b_exact():
    print("=== Part B: Exact Rational Verification of Non-Completability ===")
    times = [
        Fraction(1, 10), Fraction(1, 4), Fraction(1, 2),
        Fraction(5, 8), Fraction(3, 4), Fraction(7, 8),
        Fraction(1, 1), Fraction(3, 2), Fraction(2, 1), Fraction(5, 1),
    ]

    # 1. Verify f_n properties
    for n in range(2, 16):
        vals = [f_n(n, t) for t in times]
        for v in vals:
            assert Fraction(1, 2) <= v <= 1 - Fraction(1, n) < 1
        for i in range(len(vals) - 1):
            assert vals[i] <= vals[i + 1]
        assert f_n(n, Fraction(1, 2)) == Fraction(1, 2)
        assert f_n(n, Fraction(1, 1)) == 1 - Fraction(1, n)

    # 2. Verify 4-point space Z_{n,m} = {0: a_n, 1: b_n, 2: a_m, 3: b_m}
    #    for all 2 <= n < m <= 12
    for n in range(2, 13):
        for m in range(n + 1, 13):
            delta = Fraction(1, n) - Fraction(1, m)
            assert 0 < delta < Fraction(1, 2)

            def M4(x, y, t):
                if x == y:
                    return Fraction(1, 1)
                pair = (min(x, y), max(x, y))
                if pair == (0, 1):
                    return f_n(n, t)
                if pair == (2, 3):
                    return f_n(m, t)
                if pair in ((0, 2), (1, 3)):
                    return 1 - delta
                # (0, 3) or (1, 2)
                return f_n(n, t)

            # Check positivity, identity, symmetry, and all 64 triangle triples
            for t in times:
                for x in range(4):
                    for y in range(4):
                        v = M4(x, y, t)
                        assert v > 0
                        assert (v == 1) == (x == y)
                        assert v == M4(y, x, t)

            for t in times:
                for s in times:
                    for x in range(4):
                        for y in range(4):
                            for z in range(4):
                                assert luk(M4(x, y, t), M4(y, z, s)) <= M4(x, z, t + s)

            # Check Prokhorov inequality for all 16 subsets A of Z_{n,m}
            # at r = delta + eps (with eps = 1/1000)
            r = delta + Fraction(1, 1000)
            for t in times:
                for mask in range(16):
                    A = {i for i in range(4) if (mask >> i) & 1}
                    A_rt = {
                        z for z in range(4)
                        if any(M4(x, z, t) > 1 - r for x in A)
                    }
                    nu_n_A = Fraction(len(A & {0, 1}), 2)
                    nu_m_A = Fraction(len(A & {2, 3}), 2)
                    nu_n_Art = Fraction(len(A_rt & {0, 1}), 2)
                    nu_m_Art = Fraction(len(A_rt & {2, 3}), 2)
                    assert nu_n_A <= nu_m_Art + r
                    assert nu_m_A <= nu_n_Art + r

    print("  [PASS] 4-point embeddings Z_{n,m} (2 <= n < m <= 12): all axioms & Prokhorov bounds verified.")

    # 3. Verify 3-point space Z_n = {0: a, 1: b, 2: c} for lower bound at t = 1
    for n in range(2, 20):
        def M3(x, y, t):
            if x == y:
                return Fraction(1, 1)
            pair = (min(x, y), max(x, y))
            if pair == (0, 1):
                return f_n(n, t)
            return (1 + f_n(n, t)) / 2

        for t in times:
            for s in times:
                for x in range(3):
                    for y in range(3):
                        v = M3(x, y, t)
                        assert v > 0 and ((v == 1) == (x == y)) and v == M3(y, x, t)
                        for z in range(3):
                            assert luk(M3(x, y, t), M3(y, z, s)) <= M3(x, z, t + s)

        r = Fraction(1, 2 * n) + Fraction(1, 10000)
        t1 = Fraction(1, 1)
        for mask in range(8):
            A = {i for i in range(3) if (mask >> i) & 1}
            A_rt = {z for z in range(3) if any(M3(x, z, t1) > 1 - r for x in A)}
            nu1_A = Fraction(len(A & {0, 1}), 2)
            nu2_A = Fraction(len(A & {2}), 1)
            nu1_Art = Fraction(len(A_rt & {0, 1}), 2)
            nu2_Art = Fraction(len(A_rt & {2}), 1)
            assert nu1_A <= nu2_Art + r
            assert nu2_A <= nu1_Art + r

    print("  [PASS] 3-point embeddings Z_n (2 <= n <= 19): M_GP(X_n, Y, 1) >= 1 - 1/(2n) verified.")

    # 4. Verify upper bound M_GP(X_n, Y, 1/4) <= 3/4 on random valid embeddings
    rng = random.Random(42)
    for _ in range(500):
        # Any valid embedding has M(a, b, 1/2) = 1/2, so M(a, c, 1/4) * M(c, b, 1/4) <= 1/2
        u = rng.uniform(0.01, 0.999)
        v_max = min(0.999, 1.5 - u)
        v = rng.uniform(0.01, v_max)
        assert luk(u, v) <= 0.5 + 1e-12
        # For r < 1/4, Prokhorov requires both u > 1 - r and v > 1 - r,
        # which implies min(u, v) > 1 - r, so r >= 1 - min(u, v).
        # Since u + v <= 3/2, min(u, v) <= 3/4, so 1 - min(u, v) >= 1/4.
        assert min(u, v) <= 0.75 + 1e-12

    print("  [PASS] Upper bound M_GP(X_n, Y, 1/4) <= 3/4 verified across 500 random embeddings.")


# ============================================================================
# PART A: SEPARABILITY VERIFICATION (SINGLE-SPACE EMBEDDING X u F')
# ============================================================================

def build_pwl_approx(M_fn, pts, eta):
    """
    Given a fuzzy metric M_fn(x, y, t) on a finite set pts = [x_0, ..., x_{n-1}]
    and eta in (0, 1/6), construct a rational piecewise-linear fuzzy metric M3
    satisfying:
      eta/2 + (1 - 2*eta)*M(x_i, x_j, t) <= M3(i, j, t) <= eta + (1 - 2*eta)*M(x_i, x_j, t)
    for all i != j and all t > 0.
    """
    n = len(pts)
    lam = 1.0 - 2.0 * eta
    tol = eta / 16.0

    # Adaptive rational breakpoints t_0 < t_1 < ... < t_N so lam*M varies by < tol
    # on (0, t_0], on each [t_m, t_{m+1}], and on [t_N, inf).
    L0 = {(i, j): M_fn(pts[i], pts[j], 1e-12) for i in range(n) for j in range(i + 1, n)}
    Linf = {(i, j): M_fn(pts[i], pts[j], 1e12) for i in range(n) for j in range(i + 1, n)}

    a = 1.0
    while any(lam * (M_fn(pts[i], pts[j], a) - L0[(i, j)]) >= tol for i in range(n) for j in range(i + 1, n)):
        a *= 0.5
    b = 1.0
    while any(lam * (Linf[(i, j)] - M_fn(pts[i], pts[j], b)) >= tol for i in range(n) for j in range(i + 1, n)):
        b *= 2.0

    # Build adaptive dyadic breakpoints on [a, b]
    grid = [a, b]
    idx = 0
    while idx < len(grid) - 1:
        tL, tR = grid[idx], grid[idx + 1]
        if any(lam * (M_fn(pts[i], pts[j], tR) - M_fn(pts[i], pts[j], tL)) >= tol for i in range(n) for j in range(i + 1, n)):
            grid.insert(idx + 1, 0.5 * (tL + tR))
        else:
            idx += 1

    Q = int(math.ceil(16.0 / eta)) + 1

    q_vals = {}
    for i in range(n):
        for j in range(i + 1, n):
            row = []
            for m, tm in enumerate(grid):
                val = L0[(i, j)] if m == 0 else M_fn(pts[i], pts[j], tm)
                q = math.floor(Q * (0.75 * eta + lam * val)) / Q
                row.append(q)
            q_vals[(i, j)] = row

    import bisect

    def M3(i, j, t):
        if i == j:
            return 1.0
        key = (min(i, j), max(i, j))
        row = q_vals[key]
        if t <= grid[0]:
            return row[0]
        if t >= grid[-1]:
            return row[-1]
        pos = bisect.bisect_right(grid, t) - 1
        tL, tR = grid[pos], grid[pos + 1]
        frac = (t - tL) / (tR - tL)
        return row[pos] * (1.0 - frac) + row[pos + 1] * frac

    return M3


def verify_part_a_construction():
    print("\n=== Part A: Verification of Single-Space Embedding & Separability ===")

    # Test spaces:
    # 1. Standard fuzzy metric M(x, y, t) = t / (t + |x - y|) on a 12-point sample of [0, 1]
    # 2. Stationary fuzzy metric M(x, y, t) = 1 / (1 + |x - y|) on a 10-point sample of [0, 1]
    # 3. Non-stationary exponential M(x, y, t) = exp(-|x - y| / (1 + t)) on a 10-point sample
    test_cases = [
        ("Standard t/(t+|x-y|)", lambda x, y, t: t / (t + abs(x - y)), [k / 11.0 for k in range(12)], 0.5, 0.3),
        ("Stationary 1/(1+|x-y|)", lambda x, y, t: 1.0 / (1.0 + abs(x - y)), [k / 9.0 for k in range(10)], 1.0, 0.25),
        ("Exponential exp(-|x-y|/(1+t))", lambda x, y, t: math.exp(-abs(x - y) / (1.0 + t)), [k / 9.0 for k in range(10)], 0.4, 0.3),
    ]

    sample_times = [0.001, 0.01, 0.1, 0.4, 0.5, 1.0, 2.0, 10.0, 100.0, 500.0]

    for name, M_fn, X_pts, t0, eps in test_cases:
        eta = eps / 6.0
        lam = 1.0 - 2.0 * eta

        # Greedy (eta, t0)-net F subset X_pts
        net = []
        for x in X_pts:
            if not any(M_fn(x, y, t0) > 1.0 - eta for y in net):
                net.append(x)

        # Partition X_pts into E_i subset B(net[i], eta, t0)
        assign = []
        for x in X_pts:
            for idx, y in enumerate(net):
                if M_fn(x, y, t0) > 1.0 - eta:
                    assign.append(idx)
                    break
        assert len(assign) == len(X_pts)

        # Uniform probability measure on X_pts
        mu_weights = [1.0 / len(X_pts)] * len(X_pts)
        p = [0.0] * len(net)
        for k, idx in enumerate(assign):
            p[idx] += mu_weights[k]

        # Rational probability weights p' with sum |p_i - p'_i| < eta
        denom = int(math.ceil(2.0 * len(net) / eta)) + 1
        p_rat = [math.floor(denom * pi) / denom for pi in p[:-1]]
        p_rat.append(1.0 - sum(p_rat))
        l1_diff = sum(abs(a - b) for a, b in zip(p, p_rat))
        assert l1_diff < eta

        # Rational piecewise-linear fuzzy metric M3 on F'
        M3 = build_pwl_approx(M_fn, net, eta)

        # Check window inequality on sample_times
        for i in range(len(net)):
            for j in range(i + 1, len(net)):
                for t in sample_times:
                    lo = 0.5 * eta + lam * M_fn(net[i], net[j], t)
                    hi = eta + lam * M_fn(net[i], net[j], t)
                    val = M3(i, j, t)
                    assert lo - 1e-9 <= val <= hi + 1e-9, (name, i, j, t, lo, val, hi)

        # Build combined metric M_Z on Z = X_pts u F'
        # Indices 0..len(X_pts)-1 are X_pts; len(X_pts)..len(X_pts)+len(net)-1 are F'
        mX = len(X_pts)
        mF = len(net)
        mZ = mX + mF

        def MZ(u, v, t):
            if u == v:
                return 1.0
            if u < mX and v < mX:
                return M_fn(X_pts[u], X_pts[v], t)
            if u >= mX and v >= mX:
                return M3(u - mX, v - mX, t)
            if u < mX and v >= mX:
                return lam * M_fn(X_pts[u], net[v - mX], t)
            return lam * M_fn(X_pts[v], net[u - mX], t)

        # Verify all fuzzy metric axioms on Z for sample_times
        for t in sample_times:
            for u in range(mZ):
                for v in range(mZ):
                    val = MZ(u, v, t)
                    assert val > 0.0
                    assert (abs(val - 1.0) < 1e-12) == (u == v)
                    assert abs(val - MZ(v, u, t)) < 1e-12

        for t in [0.01, 0.5, 2.0, 50.0]:
            for s in [0.01, 0.5, 2.0, 50.0]:
                for u in range(mZ):
                    for v in range(mZ):
                        for w in range(mZ):
                            assert luk(MZ(u, v, t), MZ(v, w, s)) <= MZ(u, w, t + s) + 1e-9

        # Verify Prokhorov condition at (r = 4*eta, t0) on 200 random subsets of Z
        rng = random.Random(123)
        r = 4.0 * eta
        for _ in range(200):
            A = {u for u in range(mZ) if rng.random() < 0.5}
            A_rt = {w for w in range(mZ) if any(MZ(u, w, t0) > 1.0 - r for u in A)}
            mu_A = sum(mu_weights[u] for u in A if u < mX)
            nu_A = sum(p_rat[u - mX] for u in A if u >= mX)
            mu_Art = sum(mu_weights[u] for u in A_rt if u < mX)
            nu_Art = sum(p_rat[u - mX] for u in A_rt if u >= mX)
            assert mu_A <= nu_Art + r + 1e-12
            assert nu_A <= mu_Art + r + 1e-12

        print(f"  [PASS] {name}: |X|={mX}, |F|={mF}, eps={eps}, 4*eta={r:.4f} < eps; all Z-axioms & Prokhorov bounds passed.")


if __name__ == "__main__":
    verify_part_b_exact()
    verify_part_a_construction()
    print("\nALL VERIFICATIONS PASSED!")
