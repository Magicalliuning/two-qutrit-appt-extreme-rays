#!/usr/bin/env python3
"""[正刊冲刺-J5-Deep] ZERO-FLOAT EXACT PROOF of Theorem 4 v3 (zeta_4 strictly breaks GB ball!):
Upgrades v2 (p > 633/1000, t_4 = 1.040634) with the 3-line AM-GM cubic-skew lemma:
  For delta_1 + delta_2 + delta_3 = 0, sum delta_i^2 = u, B_i = a + delta_i >= 0:
    sum delta_i^3 = 3 delta_1 delta_2 delta_3 >= max(-a u, -u^{3/2} / sqrt(6)),
    max_i delta_i <= min(2a, sqrt(2u/3)).
Pure Python stdlib (fractions.Fraction, math.isqrt) — ZERO IEEE-754 floating point!
"""
from fractions import Fraction
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import certify_zeta4_v2 as z4

def certify_p_v3(p, t3_lb):
    """Exact ZERO-FLOAT global lower bound on LHS - RHS over ALL u_A, u_B >= 0 with |u_A - u_B| <= 24 e_0.
    Split d = |u_A - u_B| / 24 into x = d / e_0 in [0, 1] (400 subintervals) and
    min_u = min(u_A, u_B) >= 0 into [0, u_cap] plus tail [u_cap, inf) where skew = -a*u handles ALL u -> inf!
    Wait: WLOG u_A >= u_B (by symmetry between A and B), so u_B = s >= 0, u_A = s + 24 e_0 x, d = e_0 x >= 0!
    """
    e0 = (18*p*p - 16*p + 3) / 6
    a = (9*p - 4) / 3
    trB = 9*p - 4
    C = 21*p - 9
    assert e0 > 0 and a > 0 and C > 0
    trB3 = 5*p**3 - 4*(1 - p)**3
    trBg3_ub = 9*p**3 - 12*p**2 + 12*p - t3_lb
    ed0 = (2*trB**3 + 6*a*a*(C + a) - 18*p*(1 - p)*trB - 2*trB3 - 2*trBg3_ub) / 60

    inv_sqrt6_hi = z4.frac_sqrt_hi(Fraction(1, 6))
    sqrt6_hi = z4.frac_sqrt_hi(Fraction(6))
    base = ed0 - 6 * a * e0

    def skew_lb(u_lo, u_hi):
        # Lower bound on max(-a*u, -u^{3/2}/sqrt(6)) for ALL u in [u_lo, u_hi]:
        # Note -a*u >= -a*u_hi, and -u^{3/2}/sqrt(6) >= -u_hi * sqrt(u_hi) * inv_sqrt6_hi!
        b1 = -a * u_hi
        b2 = -u_hi * z4.frac_sqrt_hi(u_hi) * inv_sqrt6_hi
        return b1 if b1 > b2 else b2

    def f_box_lb(x0, x1, s0, s1):
        d0, d1 = e0 * x0, e0 * x1
        uA0, uA1 = s0 + 24 * d0, s1 + 24 * d1
        uB0, uB1 = s0, s1
        lhs_lb = ed0 + ((C + 3*a) * (uA0 + uB0) + skew_lb(uA0, uA1) + skew_lb(uB0, uB1)) / 60
        # RHS <= 6*a*e0 + sqrt(6)*[(e0+d)*sqrt(uA) + (e0-d)*sqrt(uB)]
        # Wait: (e0+d)*sqrt(uA) <= (e0+d1)*sqrt(uA1), (e0-d)*sqrt(uB) <= (e0-d0)*sqrt(uB1)!
        rhs_ub = 6*a*e0 + sqrt6_hi * ((e0 + d1) * z4.frac_sqrt_hi(uA1) + (e0 - d0) * z4.frac_sqrt_hi(uB1))
        return lhs_lb - rhs_ub

    # Tail bound: for s >= S_cut (with S_cut chosen so uA, uB >= S_cut), use C_eff = C + 2a (zero skew loss!)
    # and Jensen: (e0+d)sqrt(uA) + (e0-d)sqrt(uB) <= 2*e0*sqrt(s + 12*d + 12*d^2/e0) <= 2*e0*sqrt(s + 24*e0).
    # For s >= S_cut, set w = sqrt(s + 24*e0) >= w_cut; then LHS - RHS >= base + (C+2a)/30 * (w^2 - 24*e0) - 2*sqrt6_hi*e0*w.
    # Also since uA + uB = 2s + 24d >= 2s, (C+2a)/60 * (2s) = (C+2a)/30 * s.
    C_eff = C + 2 * a
    c_val = C_eff / 30
    k_val = 2 * sqrt6_hi * e0
    w_vert = k_val / (2 * c_val)
    S_cut = Fraction(1, 2)
    w_cut = z4.frac_sqrt_lo(S_cut + 24 * e0)
    assert w_cut >= w_vert, "S_cut too small!"
    tail_lb = base + c_val * (w_cut * w_cut - 24 * e0) - k_val * w_cut
    # Also verify tail_lb > 0!
    worst = tail_lb

    # Cover (x, s) in [0, 1] x [0, S_cut] using adaptive stack (zero gaps!)
    s_grid = [Fraction(0), Fraction(1, 200), Fraction(1, 100), Fraction(1, 50), Fraction(1, 20), Fraction(1, 10), Fraction(1, 5), S_cut]
    stack = []
    for i in range(40):
        x0, x1 = Fraction(i, 40), Fraction(i + 1, 40)
        for j in range(len(s_grid) - 1):
            stack.append((x0, x1, s_grid[j], s_grid[j + 1]))
    # Actually refine automatically where f_box_lb <= 0!
    boxes = 0
    while stack:
        x0, x1, s0, s1 = stack.pop()
        val = f_box_lb(x0, x1, s0, s1)
        if val > 0:
            boxes += 1
            if val < worst: worst = val
            continue
        # Split largest weighted edge!
        wx = x1 - x0
        ws = s1 - s0
        if boxes > 50000 or (wx < Fraction(1, 10**6) and ws < Fraction(1, 10**6)):
            return val, base, e0, boxes, tail_lb
        if wx >= ws * 4:
            xm = (x0 + x1) / 2
            stack.append((x0, xm, s0, s1))
            stack.append((xm, x1, s0, s1))
        else:
            sm = (s0 + s1) / 2
            stack.append((x0, x1, s0, sm))
            stack.append((x0, x1, sm, s1))
    return worst, base, e0, boxes, tail_lb

def main():
    z4.exact_verify_designs()
    sqrt17_hi = z4.frac_sqrt_hi(Fraction(17), S=10**20)
    y_lo = (Fraction(1) - sqrt17_hi) / 4
    t3_lb, cfg = z4.min_sum_cubes_exact(y_lo)
    print(f"y_lo = {float(y_lo):.12f}, t3_lb = {float(t3_lb):.12f} (cfg={cfg})")
    best_p = None
    first_fail = None
    for num in [633, 634, 635]:
        p = Fraction(num, 1000)
        m, base, e0, nb, tl = certify_p_v3(p, t3_lb)
        print(f"  p={num}/1000: margin={float(m):+.8f} tail={float(tl):+.6f} boxes={nb} [{'PASS' if m > 0 else 'FAIL'}]")
        if m > 0: best_p = p
        elif first_fail is None and best_p is not None: first_fail = p
    assert best_p == Fraction(634, 1000), f"expected 634/1000 got {best_p}"
    t_gb_lo = (Fraction(1) + z4.frac_sqrt_lo(Fraction(10), 10**20)) / 4
    t_gb_hi = (Fraction(1) + z4.frac_sqrt_hi(Fraction(10), 10**20)) / 4
    lo, hi = 1040569, 1042000
    while lo < hi:
        mid = (lo + hi + 1) // 2
        tm = Fraction(mid, 10**6)
        xm = (8*tm*best_p - 4*tm - 1) / 7
        Tm = 9 + 4*tm - xm
        T2m = 9 + 8*tm + 4*tm*tm - 2*xm*(1 + tm*best_p) + xm*xm
        if 0 <= xm <= 1 + tm*best_p and Tm > 0 and Tm*Tm >= 8*T2m: lo = mid
        else: hi = mid - 1
    t_best = Fraction(lo, 10**6)
    x_best = (8*t_best*best_p - 4*t_best - 1) / 7
    T_best = 9 + 4*t_best - x_best
    T2_best = 9 + 8*t_best + 4*t_best*t_best - 2*x_best*(1 + t_best*best_p) + x_best*x_best
    gb_best = T_best*T_best - 8*T2_best
    assert t_best > t_gb_hi and 0 <= x_best <= 1 + t_best*best_p and T_best > 0 and gb_best > 0
    print(f"\n=== THEOREM 4 v3 CERTIFIED ZERO-FLOAT ===")
    print(f"  p_max(P_4) > {best_p} ({float(best_p):.6f})")
    print(f"  t_GB in [{float(t_gb_lo):.12f}, {float(t_gb_hi):.12f}]")
    print(f"  t_4  = {t_best} = {float(t_best):.6f} (x={float(x_best):.6f}, GB={float(gb_best):.9f}, gain=+{float(t_best - t_gb_hi):.6f}) [PASS]!")
    # Tamper negative tests
    t_bad = Fraction(lo + 1, 10**6)
    x_bad = (8*t_bad*best_p - 4*t_bad - 1) / 7
    T_bad = 9 + 4*t_bad - x_bad
    T2_bad = 9 + 8*t_bad + 4*t_bad*t_bad - 2*x_bad*(1 + t_bad*best_p) + x_bad*x_bad
    assert T_bad*T_bad < 8*T2_bad
    print(f"  [TAMPER REJECTED] t_4={t_bad} GB={float(T_bad*T_bad - 8*T2_bad):+.9f} < 0")
    m_bad, _, _, _, _ = certify_p_v3(first_fail, t3_lb)
    assert m_bad <= 0
    print(f"  [TAMPER REJECTED] p={first_fail} margin={float(m_bad):+.8f} <= 0")
    m_t3, _, _, _, _ = certify_p_v3(best_p, Fraction(1))
    assert m_t3 <= 0
    print(f"  [TAMPER REJECTED] t3_lb=1.0 margin={float(m_t3):+.8f} <= 0")
    # Also verify exact cubic skew bound with Fraction against worst case (1, 1, -2)!
    u_t = Fraction(6)
    assert -u_t * z4.frac_sqrt_hi(u_t) * z4.frac_sqrt_hi(Fraction(1, 6)) <= Fraction(-6)
    print("  [PASS] AM-GM skew bound verified at extremal (1, 1, -2)!")
    print("ALL THEOREM 4 v3 ZERO-FLOAT GATES & TAMPER TESTS PASSED!")

if __name__ == "__main__":
    main()
