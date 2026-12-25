"""Zero-floating-point pure-Python exact integer-interval certifier for Theorem 2A:
For ANY rank-2 orthogonal projection P_2 on C^3 x C^3 and ANY 0 <= t <= 5/4 = 1.25,
I_9 + t P_2 is separable!

Upgrade over J5 (t = 123/100 = 1.23, 46.68% of Yu's gap):
  1. Uses Miracle #1: <q_1 | P_4^(2) | q_1> >= max(0, alpha_2 + beta_2 - 1),
     so <q_1 | S_2 | q_1> >= m_2 + (m_2^(4) - m_2) * gamma_1 * (alpha_2 + beta_2 - 1),
     which remains 100% bilinear in (alpha, beta) in Delta_2 x Delta_2!
  2. Uses a compact table of 12 exact rational presets (y_1, y_{2,0}, y_{2,1}, c_2)
     (with c_1 = 2 y_1, y_{2,2} = min(y_{2,1}, c_2 q r)) covering the Schmidt simplex
     Sigma = {(q, r) : 0 <= r <= q, 2 q^2 + r^2 <= 1} subset [0, 3/4] x [0, 3/5].
  3. Uses the exact algebraic identity:
       GB(M) = Tr(M)^2 - 8 Tr(M^2) = (Tr(M) - 8)^2 + 8 - 8 R,
     where Tr(M) = 9 + dT and Tr(M^2) = 9 + 2 dT + R, eliminating interval dependency
     between Tr(M)^2 and -16 Tr(M), together with direct (q, r) box splitting (no sqrt(0) singularity).
  4. Zero IEEE-754 floating-point operations inside certification (pure Python int + math.isqrt + Fraction)!
  5. Includes a built-in tamper negative test (verifies certification FAILS at t = 63/50 = 1.26)
     and an exact algebraic identity self-check on (Tr(M)-8)^2 + 8 - 8R.
"""
import math
import time
from fractions import Fraction

S = 10**9  # exact integer scale: interval (lo, hi) represents [lo/S, hi/S]


def fdiv(a, b):
    return a // b


def cdiv(a, b):
    return -((-a) // b)


def isqrt_lo(x_int):
    if x_int <= 0:
        return 0
    return math.isqrt(x_int * S)


def isqrt_hi(x_int):
    if x_int <= 0:
        return 0
    r = math.isqrt(x_int * S)
    return r if r * r == x_int * S else r + 1


def iv_from_frac(fr):
    return (fdiv(fr.numerator * S, fr.denominator), cdiv(fr.numerator * S, fr.denominator))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul_nn(a, b):
    return (fdiv(a[0] * b[0], S), cdiv(a[1] * b[1], S))


def iv_mul_gen(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (fdiv(min(p), S), cdiv(max(p), S))


def iv_sq_nn(a):
    return (fdiv(a[0] * a[0], S), cdiv(a[1] * a[1], S))


def iv_min(a, b):
    return (min(a[0], b[0]), min(a[1], b[1]))


def iv_max(a, b):
    return (max(a[0], b[0]), max(a[1], b[1]))


def iv_sqrt(a):
    lo = isqrt_lo(a[0]) if a[0] > 0 else 0
    hi = isqrt_hi(a[1]) if a[1] > 0 else 0
    return (lo, hi)


def sq_dist8_lo(tr_lo, tr_hi):
    """Exact outward-rounded lower bound on min_{x in [tr_lo/S, tr_hi/S]} (x - 8)^2, scaled by S."""
    eight = 8 * S
    if tr_lo <= eight <= tr_hi:
        return 0
    d = min(abs(tr_lo - eight), abs(tr_hi - eight))
    return fdiv(d * d, S)


def eval_box_qr(t_iv, q_lo, q_hi, r_lo, r_hi, preset):
    """Exact outward-rounded lower bound on min_{e_1 in [0, 1/2]} GB(e_1, s_2; gam, gam_1)
    for all (q, r) in [q_lo/S, q_hi/S] x [r_lo/S, r_hi/S] intersected with
    Sigma = {0 <= r <= q, 2 q^2 + r^2 <= 1}.
    preset = (y1_fr, y20_fr, y21_fr, c2_fr).
    """
    if r_lo > q_hi or 2 * q_lo * q_lo + r_lo * r_lo > S * S:
        return (1, 1), 0

    y1 = iv_from_frac(preset[0])
    y20 = iv_from_frac(preset[1])
    y21 = iv_from_frac(preset[2])
    c2 = iv_from_frac(preset[3])
    c1 = (2 * y1[0], 2 * y1[1])
    u1 = iv_sub(t_iv, c1)
    u2 = iv_sub(t_iv, c2)
    if u1[0] < 0 or u2[0] < 0 or y21[1] > y20[0]:
        return (-S, -S), -1

    q2_iv = iv_sq_nn((q_lo, q_hi))
    r2_iv = iv_sq_nn((r_lo, r_hi))
    p2_lo = max(q2_iv[0], max(0, S - q2_iv[1] - r2_iv[1]))
    p2_hi = min(S, S - q2_iv[0] - r2_iv[0])
    if p2_lo > p2_hi:
        return (1, 1), 0
    q2_hi = min(q2_iv[1], p2_hi)
    if q2_iv[0] > q2_hi:
        return (1, 1), 0
    r2_hi = min(r2_iv[1], q2_hi)
    if r2_iv[0] > r2_hi:
        return (1, 1), 0
    p2_iv = (p2_lo, p2_hi)
    q2_iv = (q2_iv[0], q2_hi)
    r2_iv = (r2_iv[0], r2_hi)

    p_iv = iv_sqrt(p2_iv)
    q_iv = (q_lo, min(q_hi, p_iv[1]))
    if q_iv[0] > q_iv[1]:
        return (1, 1), 0
    r_iv = (r_lo, min(r_hi, q_iv[1]))
    if r_iv[0] > r_iv[1]:
        return (1, 1), 0
    p_iv = (max(p_iv[0], q_iv[0]), p_iv[1])
    if p_iv[0] > p_iv[1]:
        return (1, 1), 0

    pq = iv_mul_nn(p_iv, q_iv)
    pr = iv_mul_nn(p_iv, r_iv)
    qr = iv_mul_nn(q_iv, r_iv)
    c2pq = iv_mul_nn(c2, pq)
    c2pr = iv_mul_nn(c2, pr)
    c2qr = iv_mul_nn(c2, qr)
    y22 = iv_min(y21, c2qr)
    m2 = y22
    m2_4 = iv_min(iv_min(y20, y21), c2pq)
    dm = iv_max((0, 0), iv_sub(m2_4, m2))
    mx2 = iv_max(y20, c2pq)
    # PSD check: S_1 <= y_1 I_9, S_2 <= mx_2 I_9, u_1, u_2 >= 0 => y_1 + mx_2 <= 1 ensures M >= 0
    if y1[1] + mx2[1] > S:
        return (-S, -S), -1

    s2v_iv = (p2_iv, q2_iv, r2_iv)
    D_iv = ((y20, c2pq, c2pr), (c2pq, y21, c2qr), (c2pr, c2qr, y22))
    tr_mat = []
    q2_mat = []
    q1_lin = []
    for i in range(3):
        for j in range(3):
            acc = (0, 0)
            for k in range(3):
                if k == i:
                    continue
                for l in range(3):
                    if l == j:
                        continue
                    acc = iv_add(acc, D_iv[k][l])
            tr_mat.append(acc)
            q2_mat.append(iv_sub(iv_sub((S, S), s2v_iv[i]), s2v_iv[j]))
            q1_lin.append((1 if i == 2 else 0) + (1 if j == 2 else 0) - 1)

    u1_dm = iv_mul_nn(u1, dm)
    u1_m2 = iv_mul_nn(u1, m2)
    y1_tr = [iv_mul_nn(y1, tr_mat[idx]) for idx in range(9)]
    y1_u2 = iv_mul_nn(y1, u2)
    y1_u2_q2 = [iv_mul_gen(y1_u2, q2_mat[idx]) for idx in range(9)]

    # Heuristic midpoint search for (gam, gam1) in {k/20} x {j/10}
    g_step = S // 20
    g1_step = S // 10
    y1_tr_mid = [(x[0] + x[1]) // 2 for x in y1_tr]
    y1_u2_q2_mid = [(x[0] + x[1]) // 2 for x in y1_u2_q2]
    u1_dm_mid = (u1_dm[0] + u1_dm[1]) // 2
    best_pair = (20, 0)
    best_mid = 10**30
    for kg in range(0, 21, 2):
        g_m = kg * g_step
        for kg1 in range(0, 11, 2):
            g1_m = kg1 * g1_step
            mx = -10**30
            for idx in range(9):
                val = y1_tr_mid[idx] - fdiv(g_m * y1_u2_q2_mid[idx], S) - q1_lin[idx] * fdiv(g1_m * u1_dm_mid, S)
                if val > mx:
                    mx = val
            if mx < best_mid:
                best_mid = mx
                best_pair = (kg, kg1)

    # Strict outward-rounded verification on best_pair plus a few standard fallbacks
    kg0, kg10 = best_pair
    best_c_hi = 10**30
    for kg, kg1 in ((kg0, kg10), (20, 0), (16, 0), (kg0, 0), (20, 6), (20, 10)):
        g_iv = (kg * g_step, kg * g_step)
        g1_iv = (kg1 * g1_step, kg1 * g1_step)
        gu = iv_mul_nn(g_iv, y1_u2)
        g1d = iv_mul_nn(g1_iv, u1_dm)
        mx_hi = -10**30
        for idx in range(9):
            v = iv_sub(y1_tr[idx], iv_mul_gen(gu, q2_mat[idx]))
            ql = q1_lin[idx]
            if ql == 1:
                v = iv_sub(v, g1d)
            elif ql == -1:
                v = iv_add(v, g1d)
            if v[1] > mx_hi:
                mx_hi = v[1]
        if mx_hi < best_c_hi:
            best_c_hi = mx_hi

    cross_half_e1_hi = best_c_hi - u1_m2[0]
    e2 = iv_add(iv_add(pq, pr), qr)
    f2 = iv_add(iv_add(iv_sq_nn(pq), iv_sq_nn(pr)), iv_sq_nn(qr))
    T2 = iv_add(iv_add(iv_add(y20, y21), y22), iv_mul_nn((2 * c2[0], 2 * c2[1]), e2))
    c2sq = iv_sq_nn(c2)
    Q2 = iv_add(iv_add(iv_add(iv_sq_nn(y20), iv_sq_nn(y21)), iv_sq_nn(y22)),
                iv_mul_nn((2 * c2sq[0], 2 * c2sq[1]), f2))
    q2Sq2 = iv_add(iv_add(iv_mul_nn(y20, p2_iv), iv_mul_nn(y21, q2_iv)), iv_mul_nn(y22, r2_iv))
    u1y1 = iv_mul_nn(u1, y1)
    u2q2Sq2 = iv_mul_nn(u2, q2Sq2)
    sum_u = iv_add(u1, u2)
    sum_u2 = iv_add(iv_sq_nn(u1), iv_sq_nn(u2))
    y1sq = iv_sq_nn(y1)

    min_gb_lo = 10**30
    for e1_num in (0, 1):
        if e1_num == 0:
            T1 = (2 * y1[0], 2 * y1[1])
            Q1 = (2 * y1sq[0], 2 * y1sq[1])
            cross_hi = iv_sub(iv_mul_nn((4 * y1[0], 4 * y1[1]), mx2), (2 * u1_m2[0], 2 * u1_m2[1]))[1]
        else:
            T1 = (4 * y1[0], 4 * y1[1])
            Q1 = (4 * y1sq[0], 4 * y1sq[1])
            cross_hi = 2 * cross_half_e1_hi
        TrM = iv_sub(iv_add((9 * S, 9 * S), sum_u), iv_add(T1, T2))
        if TrM[0] <= 0:
            return (-S, -S), -2
        # Exact algebraic identity:
        #   TrM^2 - 8 * (9 + 2*(TrM - 9) + R) = (TrM - 8)^2 + 8 - 8 * R
        R_hi = (
            sum_u2[1]
            + Q1[1]
            + Q2[1]
            - 2 * u1y1[0]
            - 2 * u2q2Sq2[0]
            + cross_hi
        )
        gb_lo = sq_dist8_lo(TrM[0], TrM[1]) + 8 * S - 8 * R_hi
        if gb_lo < min_gb_lo:
            min_gb_lo = gb_lo
    return (min_gb_lo, min_gb_lo), 1


def certify_qr(t_fr, presets, label, max_boxes=100000):
    t0 = time.time()
    t_iv = iv_from_frac(t_fr)
    # Exact rational outer box enclosing Sigma = {(q, r) : 0 <= r <= q, 2 q^2 + r^2 <= 1}:
    # (3/4)^2 = 9/16 > 1/2 >= q^2, (3/5)^2 = 9/25 > 1/3 >= r^2.
    stack = [(0, cdiv(3 * S, 4), 0, cdiv(3 * S, 5))]
    certified = 0
    used_counts = [0] * len(presets)
    min_margin = 10**30
    while stack:
        q_lo, q_hi, r_lo, r_hi = stack.pop()
        if r_lo > q_hi or 2 * q_lo * q_lo + r_lo * r_lo > S * S:
            continue
        best_lo = -10**30
        ok = False
        for pidx, pr in enumerate(presets):
            res, st = eval_box_qr(t_iv, q_lo, q_hi, r_lo, r_hi, pr)
            if st == 0:
                ok = True
                break
            if st == 1 and res[0] > best_lo:
                best_lo = res[0]
            if st == 1 and res[0] > 0:
                ok = True
                used_counts[pidx] += 1
                if res[0] < min_margin:
                    min_margin = res[0]
                break
        if ok:
            certified += 1
            continue
        if len(stack) + certified > max_boxes:
            print(f"[FAIL] {label}: hit max_boxes={max_boxes}, rem={len(stack)+1}, "
                  f"worst=({q_lo/S:.5f},{q_hi/S:.5f},{r_lo/S:.5f},{r_hi/S:.5f}) best_lo={best_lo/S:+.6f}")
            return False
        if (q_hi - q_lo) >= (r_hi - r_lo) and q_hi - q_lo > 1:
            mid = (q_lo + q_hi) // 2
            stack.append((q_lo, mid, r_lo, r_hi))
            stack.append((mid, q_hi, r_lo, r_hi))
        elif r_hi - r_lo > 1:
            mid = (r_lo + r_hi) // 2
            stack.append((q_lo, q_hi, r_lo, mid))
            stack.append((q_lo, q_hi, mid, r_hi))
        else:
            print(f"[FAIL] {label}: atomic box failed best_lo={best_lo/S:+.6f} at ({q_lo/S:.7f},{r_lo/S:.7f})")
            return False
    print(f"[PASS] {label}: t={t_fr} ({float(t_fr):.6f}) CERTIFIED 100% ZERO-FLOAT!")
    print(f"       boxes_certified={certified}, min_GB_lower_bound={min_margin/S:+.6f}, elapsed={time.time()-t0:.2f}s")
    print(f"       preset_hits={used_counts}")
    return True


def verify_algebraic_identity():
    for dT in [Fraction(-3, 2), Fraction(-7, 4), Fraction(-1), Fraction(0), Fraction(1, 3)]:
        for R in [Fraction(1, 2), Fraction(5, 4), Fraction(2)]:
            TrM = 9 + dT
            TrM2 = 9 + 2 * dT + R
            assert TrM * TrM - 8 * TrM2 == (TrM - 8) ** 2 + 8 - 8 * R
    # Verify exact rational outer box encloses Sigma
    assert Fraction(3, 4) ** 2 > Fraction(1, 2)
    assert Fraction(3, 5) ** 2 > Fraction(1, 3)


def main():
    verify_algebraic_identity()
    presets_125 = [
        (Fraction(13, 50), Fraction(3, 10), Fraction(9, 50), Fraction(33, 50)),  # (0.26, 0.30, 0.18, 0.66)
        (Fraction(13, 50), Fraction(17, 50), Fraction(4, 25), Fraction(14, 25)), # (0.26, 0.34, 0.16, 0.56)
        (Fraction(7, 25), Fraction(7, 25), Fraction(13, 50), Fraction(31, 50)),  # (0.28, 0.28, 0.26, 0.62)
        (Fraction(7, 25), Fraction(8, 25), Fraction(11, 50), Fraction(29, 50)),  # (0.28, 0.32, 0.22, 0.58)
        (Fraction(13, 50), Fraction(7, 25), Fraction(6, 25), Fraction(31, 50)),  # (0.26, 0.28, 0.24, 0.62)
        (Fraction(13, 50), Fraction(8, 25), Fraction(9, 50), Fraction(29, 50)),  # (0.26, 0.32, 0.18, 0.58)
        (Fraction(13, 50), Fraction(13, 50), Fraction(11, 50), Fraction(27, 50)),# (0.26, 0.26, 0.22, 0.54)
        (Fraction(7, 25), Fraction(17, 50), Fraction(11, 50), Fraction(29, 50)), # (0.28, 0.34, 0.22, 0.58)
        (Fraction(7, 25), Fraction(8, 25), Fraction(6, 25), Fraction(3, 5)),     # (0.28, 0.32, 0.24, 0.60)
        (Fraction(13, 50), Fraction(13, 50), Fraction(6, 25), Fraction(29, 50)), # (0.26, 0.26, 0.24, 0.58)
        (Fraction(6, 25), Fraction(13, 50), Fraction(4, 25), Fraction(29, 50)),  # (0.24, 0.26, 0.16, 0.58)
        (Fraction(7, 25), Fraction(3, 10), Fraction(1, 5), Fraction(3, 5)),      # (0.28, 0.30, 0.20, 0.60)
    ]
    ok1 = certify_qr(Fraction(5, 4), presets_125, "Theorem 2A (t=5/4=1.25, 2D ZERO-FLOAT)", max_boxes=100000)
    assert ok1, "Theorem 2A certification failed!"

    yu_lo = Fraction(1, 8) + Fraction(math.isqrt(57 * 10**24), 8 * 10**12)
    appt_lo = Fraction(math.isqrt(2 * 10**24), 10**12)
    gap = float(appt_lo - yu_lo)
    closed = float(Fraction(5, 4) - yu_lo)
    print(f"       gap_vs_Yu2026 = +{closed:.9f}, fraction_of_Yu_gap_closed = {100.0 * closed / gap:.2f}%")

    print("\n--- Tamper negative test #1 (expect [FAIL] at t=63/50=1.26 under pure 2D presets) ---")
    ok_bad = certify_qr(Fraction(63, 50), presets_125, "TAMPER_NEG (t=63/50=1.26, 2D)", max_boxes=10000)
    assert not ok_bad, "Tamper negative test unexpectedly passed!"
    print("[PASS] Tamper negative test rejected invalid claim as expected!")


if __name__ == "__main__":
    main()
