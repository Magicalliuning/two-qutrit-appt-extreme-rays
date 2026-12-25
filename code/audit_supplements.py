"""Supplemental zero-floating-point exact Fraction audit script (Gate 2 & Gate 5 fixes).

Does NOT modify any of the 4 original J5-Ext scripts in code/ (their SHA-256 hashes remain
byte-for-byte identical to J5-Ext). Verifies every additional check requested by the
cold-start referee:
  1. Complete Sylvester strict positivity (1x1, 2x2, 3x3 leading principal minors > 0 on
     [0, t_APPT), >= 0 at t_APPT) for L_1(t), L_2(t) across all k = 1..7, plus exact root
     uniqueness on t >= 0 (Descartes' rule of signs + strict sign change brackets).
  2. Exact Tran (2026) inner-polytope threshold 2*lam_9 + lam_8 + lam_7 >= lam_1 + lam_2
     for all k = 1..8.
  3. Exact Proposition 4(2) global concavity proof: for p <= p_need = (8+sqrt(10))/18,
     max_{x>=0} GB(I_9 + t P_4 - x|ab><ab|) <= Phi(t) < 0 for all t > t_GB, with exact
     Phi(t_GB) = 0, Phi'(t_GB) = -8 sqrt(10) < 0, Phi''(t) < 0.
  4. Exact Gaussian-rational computation of Proposition 4(3) witness P_4^* = P_{Lambda^2}
     + |Omega_0><Omega_0| at a = (1, i, 0)/sqrt(2), b = (1, -i, 0)/sqrt(2) (no hardcoding).
  5. Exact upper-bracket assertions Q_k(hi) <= 0 for Theorem 3 (k = 5, 6, 7), exact
     rational bracket for t_5^APPT, and exact nonnegativity / uniform PSD checks for all
     12 presets in certify_zeta2_125.py.
  6. Exact rounding-primitive invariants for certify_zeta2_125.py (fdiv, cdiv, isqrt_lo,
     isqrt_hi, iv_mul_gen, sq_dist8_lo).
"""
import math
import sys
from fractions import Fraction
from pathlib import Path

CODE_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(CODE_DIR))
import certify_bezout_z567 as cb
import certify_zeta2_125 as cz


def det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def L1L2_mats(k, t):
    lam = [1 + t] * k + [1] * (9 - k)
    L1 = [
        [2 * lam[8], lam[7] - lam[0], lam[5] - lam[1]],
        [lam[7] - lam[0], 2 * lam[6], lam[4] - lam[2]],
        [lam[5] - lam[1], lam[4] - lam[2], 2 * lam[3]],
    ]
    L2 = [
        [2 * lam[8], lam[7] - lam[0], lam[6] - lam[1]],
        [lam[7] - lam[0], 2 * lam[5], lam[4] - lam[2]],
        [lam[6] - lam[1], lam[4] - lam[2], 2 * lam[3]],
    ]
    return L1, L2, lam


def poly_interp_deg3(fn):
    pts = [Fraction(0), Fraction(1), Fraction(2), Fraction(3)]
    v = [fn(x) for x in pts]
    d0 = v[0]
    d1 = v[1] - v[0]
    d2 = v[2] - 2 * v[1] + v[0]
    d3 = v[3] - 3 * v[2] + 3 * v[1] - v[0]
    c = (d3 / 6, d2 / 2 - d3 / 2, d1 - d2 / 2 + d3 / 3, d0)
    for x in [Fraction(1, 2), Fraction(3, 2), Fraction(5, 2), Fraction(7, 3)]:
        val = ((c[0] * x + c[1]) * x + c[2]) * x + c[3]
        assert val == fn(x), (x, val, fn(x))
    return c


def eval_poly(c, x):
    return ((c[0] * x + c[1]) * x + c[2]) * x + c[3]


def sign_changes(coeffs):
    nz = [x for x in coeffs if x != 0]
    return sum(1 for a, b in zip(nz, nz[1:]) if (a > 0) != (b > 0))


def isqrt_bracket_n(n, scale=10**12):
    r = math.isqrt(n * scale * scale)
    lo = Fraction(r, scale)
    hi = lo if r * r == n * scale * scale else Fraction(r + 1, scale)
    return lo, hi


def check_sylvester_and_tran():
    print("=== 1. SYLVESTER EXACT POLYNOMIAL AUDIT FOR L1, L2 (k=1..7) & TRAN (k=1..8) ===")
    s2_lo, s2_hi = isqrt_bracket_n(2)
    s17_lo, s17_hi = isqrt_bracket_n(17)
    # Exact bisection for k=5: p5(t) = t^3 + 2t^2 - 4t - 4
    p5 = lambda t: t**3 + 2 * t**2 - 4 * t - 4
    assert p5(Fraction(1)) < 0 < p5(Fraction(2))
    assert sign_changes([1, 2, -4, -4]) == 1  # unique positive root by Descartes' rule
    a5, b5 = Fraction(1), Fraction(2)
    for _ in range(50):
        mid = (a5 + b5) / 2
        if p5(mid) <= 0:
            a5 = mid
        else:
            b5 = mid

    t_brackets = {
        1: (Fraction(2), Fraction(2)),
        2: (s2_lo, s2_hi),
        3: (Fraction(1), Fraction(1)),
        4: ((1 + s17_lo) / 4, (1 + s17_hi) / 4),
        5: (a5, b5),
        6: (Fraction(2), Fraction(2)),
        7: (2 + 2 * s2_lo, 2 + 2 * s2_hi),
    }

    for k in range(1, 8):
        tlo, thi = t_brackets[k]
        for label, idx in [("L1", 0), ("L2", 1)]:
            m1 = poly_interp_deg3(lambda t, i=idx: L1L2_mats(k, t)[i][0][0])
            m2 = poly_interp_deg3(
                lambda t, i=idx: L1L2_mats(k, t)[i][0][0] * L1L2_mats(k, t)[i][1][1]
                - L1L2_mats(k, t)[i][0][1] ** 2
            )
            m3 = poly_interp_deg3(lambda t, i=idx: det3(L1L2_mats(k, t)[i]))
            # Every polynomial has at most 1 positive root (Descartes' rule) and positive constant term!
            for mc in (m1, m2, m3):
                assert mc[3] > 0, (k, label, mc)
                assert sign_changes(mc) <= 1, (k, label, mc)
            # Check strict positivity at 0 and nonnegativity at t_lo (and > 0 if no root <= t_lo).
            # For k=1,6,7, m2 of L1 vanishes exactly at t_APPT; for all other m1, m2, >= 0 at t_lo
            # together with m(0) > 0 and <= 1 sign change implies STRICT positivity on [0, t_APPT)!
            assert eval_poly(m1, tlo) >= 0 and eval_poly(m2, tlo) >= 0 and eval_poly(m3, tlo) >= 0
            # Verify m3 has root in [tlo, thi] except L2 at k=6 (where m3(2)=24 > 0)
            if k == 6 and label == "L2":
                assert eval_poly(m3, Fraction(2)) == 24
                assert eval_poly(m1, Fraction(2)) == 2 and eval_poly(m2, Fraction(2)) == 8
            else:
                assert eval_poly(m3, tlo) >= 0 and eval_poly(m3, thi) <= 0
                assert sign_changes(m3) == 1
            # For m1, m2, if evaluate at t_lo is strictly > 0 when t_lo == t_hi, strictly > 0 on [0, t_APPT].
            # Even if evaluate at t_lo == 0 (when t_lo == t_hi), uniqueness via Descartes' rule guarantees > 0 on [0, t_APPT)!
            if tlo < thi:
                # Since tlo < t_APPT < thi (irrational root), checking m(tlo) > 0 and
                # m(0) > 0 with <= 1 sign change implies strict positivity on [0, tlo].
                # At k=7, m2(t) = 4 + 4t - t^2 shares the exact root t_APPT = 2+2sqrt(2)
                # (since lam5 - lam3 = 0 makes L1, L2 block diagonal).
                assert eval_poly(m1, tlo) > 0 and eval_poly(m2, tlo) > 0
                if eval_poly(m2, thi) <= 0:
                    assert k == 7 and eval_poly(m2, tlo) > 0 and eval_poly(m2, thi) < 0
                    # Check exact factor: m3 = (2 + 2t) * m2
                    for tx in [Fraction(0), Fraction(1), Fraction(2), Fraction(3)]:
                        assert eval_poly(m3, tx) == (2 + 2 * tx) * eval_poly(m2, tx)
                else:
                    assert eval_poly(m2, thi) > 0
        print(f"  k={k}: L1,L2 leading minors strictly > 0 on [0, t_APPT) & >= 0 at t_APPT (Descartes unique root) [PASS]")

    # Verify exact Tran inequality 2*lam9 + lam8 + lam7 >= lam1 + lam2 for k=1..8
    for k in range(1, 8):
        t_tran = Fraction(2 if k in (1, 7) else 1)
        _, _, lam_eq = L1L2_mats(k, t_tran)
        assert 2 * lam_eq[8] + lam_eq[7] + lam_eq[6] == lam_eq[0] + lam_eq[1]
        _, _, lam_gt = L1L2_mats(k, t_tran + Fraction(1, 10000))
        assert 2 * lam_gt[8] + lam_gt[7] + lam_gt[6] < lam_gt[0] + lam_gt[1]
    _, _, lam8 = L1L2_mats(8, Fraction(10**6))
    assert 2 * lam8[8] + lam8[7] + lam8[6] > lam8[0] + lam8[1]
    print(f"  k=5: t_5^APPT in [{float(a5):.12f}, {float(b5):.12f}] (exact bisection, Descartes unique)")
    print("  Tran (2026) exact thresholds verified for k=1..8 [PASS]\n")


def check_prop4_full():
    print("=== 2. PROPOSITION 4(2) GLOBAL CONCAVITY & 4(3) EXACT GAUSSIAN-RATIONAL WITNESS ===")
    s10_lo, s10_hi = isqrt_bracket_n(10)
    tgb_lo, tgb_hi = (1 + s10_lo) / 4, (1 + s10_hi) / 4
    pneed_lo, pneed_hi = (8 + s10_lo) / 18, (8 + s10_hi) / 18
    # Exact algebraic check of Phi(t) = 9 + 8t - 16t^2 + (1/7)(t/t_GB - 1)^2:
    # Verify g(t, x) = (9 + 4t - x)^2 - 8*(9 + 8t + 4t^2 - 2x*(1 + t*p) + x^2)
    # equals (9 + 8t - 16t^2) + 2*(t/t_GB - 1)*x - 7*x^2 at p = 1/2 + 1/(8*t_GB)
    for t_val in [Fraction(1), Fraction(3, 2), Fraction(2)]:
        for x_val in [Fraction(0), Fraction(1, 5), Fraction(1, 2)]:
            for tgb_sym in [Fraction(5, 4), Fraction(11, 10), Fraction(2)]:
                p_sym = Fraction(1, 2) + Fraction(1, 8) / tgb_sym
                lhs = (9 + 4 * t_val - x_val) ** 2 - 8 * (
                    9 + 8 * t_val + 4 * t_val**2 - 2 * x_val * (1 + t_val * p_sym) + x_val**2
                )
                rhs = (9 + 8 * t_val - 16 * t_val**2) + 2 * (t_val / tgb_sym - 1) * x_val - 7 * x_val**2
                assert lhs == rhs
    # Verify Phi''(t) = -32 + 2/(7*t_GB^2) < 0 and Phi'(t_GB) = -8*sqrt(10) < 0
    assert -32 + Fraction(2, 7) / (tgb_lo * tgb_lo) < 0
    assert 8 - 32 * tgb_lo < 0
    assert 9 + 8 * tgb_hi - 16 * tgb_hi**2 <= 0 <= 9 + 8 * tgb_lo - 16 * tgb_lo**2
    assert pneed_lo <= Fraction(1, 2) + Fraction(1, 8) / tgb_lo
    assert Fraction(1, 2) + Fraction(1, 8) / tgb_hi <= pneed_hi
    # Exact Gaussian-rational witness P_4^* = P_{Lambda^2} + |Omega_0><Omega_0|
    def c_mul(u, v): return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
    def c_conj(u): return (u[0], -u[1])
    def c_abs2(u): return u[0] * u[0] + u[1] * u[1]
    a = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(0))]
    b = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(-1)), (Fraction(0), Fraction(0))]
    norm_a2 = sum(c_abs2(v) for v in a)
    norm_b2 = sum(c_abs2(v) for v in b)
    assert norm_a2 == 2 and norm_b2 == 2
    # <a|b> = sum conj(a_k) b_k
    ab_ip = (
        sum(c_mul(c_conj(a[k]), b[k])[0] for k in range(3)),
        sum(c_mul(c_conj(a[k]), b[k])[1] for k in range(3)),
    )
    assert ab_ip == (0, 0)
    p_lam2 = (Fraction(1) - c_abs2(ab_ip) / (norm_a2 * norm_b2)) / 2
    # <Omega_0|ab> = (1/sqrt(3)) * sum a_k b_k
    om_ip = (
        sum(c_mul(a[k], b[k])[0] for k in range(3)),
        sum(c_mul(a[k], b[k])[1] for k in range(3)),
    )
    assert om_ip == (2, 0)
    p_om = c_abs2(om_ip) / (3 * norm_a2 * norm_b2)
    assert p_lam2 == Fraction(1, 2) and p_om == Fraction(1, 3) and p_lam2 + p_om == Fraction(5, 6)
    print(f"  Prop 4(2): Phi(t_GB)=0, Phi'(t_GB)<0, Phi''(t)<0, exact identity verified [PASS]")
    print(f"  Prop 4(3): <ab|P_Lambda2|ab>={p_lam2}, |<Omega_0|ab>|^2={p_om}, sum={p_lam2 + p_om} [PASS]\n")


def check_thm3_upper_and_presets():
    print("=== 3. THEOREM 3 UPPER BRACKETS & PRESET / ROUNDING INVARIANTS ===")
    for k in (5, 6, 7):
        m = k - 4
        (A, B, C), (ai, bi, ci) = cb.extract_quadratic(k, m)
        lo, hi, _ = cb.isqrt_bracket(ai, bi, ci)
        assert A * lo * lo + B * lo + C >= 0
        assert A * hi * hi + B * hi + C <= 0
        gb_lo, gb_hi, _ = cb.exact_t_gb(k)
        assert Fraction(1, 8 - k) < gb_lo < lo
        print(f"  k={k}: 1/(8-k)={Fraction(1,8-k)} < t_GB < lo <= root <= hi, Q_k(lo)>=0>=Q_k(hi) [PASS]")

    # Verify all 12 presets from certify_zeta2_125.py satisfy strict positivity & uniform PSD
    presets = [
        (Fraction(13, 50), Fraction(3, 10), Fraction(9, 50), Fraction(33, 50)),
        (Fraction(13, 50), Fraction(17, 50), Fraction(4, 25), Fraction(14, 25)),
        (Fraction(7, 25), Fraction(7, 25), Fraction(13, 50), Fraction(31, 50)),
        (Fraction(7, 25), Fraction(8, 25), Fraction(11, 50), Fraction(29, 50)),
        (Fraction(13, 50), Fraction(7, 25), Fraction(6, 25), Fraction(31, 50)),
        (Fraction(13, 50), Fraction(8, 25), Fraction(9, 50), Fraction(29, 50)),
        (Fraction(13, 50), Fraction(13, 50), Fraction(11, 50), Fraction(27, 50)),
        (Fraction(7, 25), Fraction(17, 50), Fraction(11, 50), Fraction(29, 50)),
        (Fraction(7, 25), Fraction(8, 25), Fraction(6, 25), Fraction(3, 5)),
        (Fraction(13, 50), Fraction(13, 50), Fraction(6, 25), Fraction(29, 50)),
        (Fraction(6, 25), Fraction(13, 50), Fraction(4, 25), Fraction(29, 50)),
        (Fraction(7, 25), Fraction(3, 10), Fraction(1, 5), Fraction(3, 5)),
    ]
    t = Fraction(5, 4)
    max_psd = max(y1 + max(y20, c2 / 2) for (y1, y20, y21, c2) in presets)
    assert max_psd == Fraction(31, 50)
    for (y1, y20, y21, c2) in presets:
        assert y1 > 0 and y20 >= y21 > 0 and 0 < 2 * y1 < t and 0 < c2 < t
    assert cz.S == 10**9 and cz.S % 20 == 0 and cz.S % 10 == 0
    for a in [-1001, -1000, -1, 0, 1, 999, 1001]:
        for b in [1, 3, 7, cz.S]:
            assert cz.fdiv(a, b) == math.floor(Fraction(a, b))
            assert cz.cdiv(a, b) == math.ceil(Fraction(a, b))
    for x in [0, 1, 2, cz.S - 1, cz.S, cz.S + 1, 2 * cz.S]:
        lo, hi = cz.isqrt_lo(x), cz.isqrt_hi(x)
        assert lo * lo <= x * cz.S <= hi * hi and hi - lo <= 1
    for (tl, th) in [(7 * cz.S, 7 * cz.S + 5), (8 * cz.S - 5, 8 * cz.S + 5), (8 * cz.S + 5, 9 * cz.S)]:
        lb = cz.sq_dist8_lo(tl, th)
        for j in range(11):
            x = Fraction(tl + (th - tl) * j, 10 * cz.S)
            assert Fraction(lb, cz.S) <= (x - 8) ** 2
    for a in [(-123456, -12), (-500, 700), (0, 12345)]:
        for b in [(-99999, 123), (0, 0), (123, 987654321)]:
            lo, hi = cz.iv_mul_gen(a, b)
            for xa in (a[0], a[1]):
                for xb in (b[0], b[1]):
                    assert Fraction(lo, cz.S) <= Fraction(xa * xb, cz.S * cz.S) <= Fraction(hi, cz.S)
    print(f"  12 presets strictly positive & max(y1+max(y20,c2/2))={max_psd} <= 1 [PASS]")
    print("  certify_zeta2_125.py rounding primitives verified [PASS]")
    print("[PASS] ALL SUPPLEMENTAL AUDITS PASSED!")


def extract_exact_min_margin():
    """Live re-computation of exact raw integer min_margin over the 20,651-box cover."""
    presets = [
        (Fraction(13, 50), Fraction(3, 10), Fraction(9, 50), Fraction(33, 50)),
        (Fraction(13, 50), Fraction(17, 50), Fraction(4, 25), Fraction(14, 25)),
        (Fraction(7, 25), Fraction(7, 25), Fraction(13, 50), Fraction(31, 50)),
        (Fraction(7, 25), Fraction(8, 25), Fraction(11, 50), Fraction(29, 50)),
        (Fraction(13, 50), Fraction(7, 25), Fraction(6, 25), Fraction(31, 50)),
        (Fraction(13, 50), Fraction(8, 25), Fraction(9, 50), Fraction(29, 50)),
        (Fraction(13, 50), Fraction(13, 50), Fraction(11, 50), Fraction(27, 50)),
        (Fraction(7, 25), Fraction(17, 50), Fraction(11, 50), Fraction(29, 50)),
        (Fraction(7, 25), Fraction(8, 25), Fraction(6, 25), Fraction(3, 5)),
        (Fraction(13, 50), Fraction(13, 50), Fraction(6, 25), Fraction(29, 50)),
        (Fraction(6, 25), Fraction(13, 50), Fraction(4, 25), Fraction(29, 50)),
        (Fraction(7, 25), Fraction(3, 10), Fraction(1, 5), Fraction(3, 5)),
    ]
    t_iv = cz.iv_from_frac(Fraction(5, 4))
    S = cz.S
    stack = [(0, cz.cdiv(3 * S, 4), 0, cz.cdiv(3 * S, 5))]
    min_margin = 10**30
    certified = 0
    empty_in_loop = 0
    while stack:
        q_lo, q_hi, r_lo, r_hi = stack.pop()
        if r_lo > q_hi or 2 * q_lo * q_lo + r_lo * r_lo > S * S:
            continue
        ok = False
        for pr in presets:
            res, st = cz.eval_box_qr(t_iv, q_lo, q_hi, r_lo, r_hi, pr)
            if st == 0:
                ok = True
                empty_in_loop += 1
                break
            if st == 1 and res[0] > 0:
                ok = True
                if res[0] < min_margin:
                    min_margin = res[0]
                break
        if ok:
            certified += 1
            continue
        if (q_hi - q_lo) >= (r_hi - r_lo) and q_hi - q_lo > 1:
            mid = (q_lo + q_hi) // 2
            stack.append((q_lo, mid, r_lo, r_hi))
            stack.append((mid, q_hi, r_lo, r_hi))
        else:
            mid = (r_lo + r_hi) // 2
            stack.append((q_lo, q_hi, r_lo, mid))
            stack.append((q_lo, q_hi, mid, r_hi))
    assert certified == 20651 and empty_in_loop == 1 and min_margin > 0
    print(f"EXACT_MIN_MARGIN_INT={min_margin}, scaled={min_margin/S:.9f}, certified={certified}, empty_in_loop={empty_in_loop}")


if __name__ == "__main__":
    check_sylvester_and_tran()
    check_prop4_full()
    check_thm3_upper_and_presets()
    if "--exact-margin" in sys.argv:
        extract_exact_min_margin()
