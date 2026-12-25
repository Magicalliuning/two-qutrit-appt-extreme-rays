#!/usr/bin/env python3
"""[正刊冲刺-J5-Deep] Independent pure-Python ZERO-FLOAT cross-verifier
for dynamic 0.01-quantized proof tree z2_1260_dyn.bin (Theorem 2B: zeta_2 = 63/50 = 1.26).
Uses ONLY Python int, math.isqrt, and fractions.Fraction (zero float!).
- Parses 100% of the binary tree verifying exact EOF, valid tags/axes/leaf bounds.
- Re-verifies every 250th 'L' leaf (plus first 100 leaves) and sampled 'E' leaves
  with exact outward-rounded Python int + math.isqrt arithmetic at S = 10**9.
"""
import math, sys
from fractions import Fraction

S = 10**9
mul_lo = lambda a, b: (a * b) // S
mul_hi = lambda a, b: (a * b + S - 1) // S
mul_lo_s = lambda a, b: (a * b) // S if b >= 0 else -((a * (-b) + S - 1) // S)
neg_yugq_hi = lambda y1, u2, g, qv: -mul_lo(y1, mul_lo(mul_lo(u2, g), qv)) if qv >= 0 else mul_hi(y1, mul_hi(mul_hi(u2, g), -qv))
div_lo = lambda a, b: (a * S) // b
div_hi = lambda a, b: (a * S + b - 1) // b
sqrt_lo = lambda x: 0 if x <= 0 else math.isqrt(x * S)
def sqrt_hi(x):
    if x <= 0: return 0
    n = x * S; r = math.isqrt(n); return r + 1 if r * r < n else r

def verts(l0, h0, l1, h1):
    out = []
    for x0, x1 in ((l0,l1),(l0,h1),(h0,l1),(h0,h1),(l0,S-l0),(h0,S-h0),(S-l1,l1),(S-h1,h1)):
        x2 = S - x0 - x1
        if l0 <= x0 <= h0 and l1 <= x1 <= h1 and 0 <= x2 <= S and (x0, x1, x2) not in out:
            out.append((x0, x1, x2))
    return out

def check_leaf(t, q, r, al0, al1, be0, be1, cert, empty_only=False):
    if al0[1] < be0[0] or r[0] > q[1] or 2 * mul_lo(q[0], q[0]) + mul_lo(r[0], r[0]) > S:
        return 0, 0
    va = verts(al0[0], al0[1], al1[0], al1[1])
    vb = verts(be0[0], be0[1], be1[0], be1[1])
    if not va or not vb: return 0, 0
    qr = (max(0, q[0], r[0]), q[1]); rr = (max(0, r[0]), min(q[1], r[1]))
    if qr[0] > qr[1] or rr[0] > rr[1]: return 0, 0
    a = (mul_lo(qr[0], qr[0]), mul_hi(qr[1], qr[1]))
    b = (mul_lo(rr[0], rr[0]), mul_hi(rr[1], rr[1]))
    if 2 * a[0] + b[0] > S: return 0, 0
    if empty_only: return -1, -1
    y1, y20, y21, y22c, c2, l0, l1, db = cert
    assert l0 > 0 and l1 > 0 and 0 <= db < S
    p2 = (max(0, S - a[1] - b[1]), min(S, S - a[0] - b[0]))
    sv = ((sqrt_lo(p2[0]), sqrt_hi(p2[1])), qr, rr)
    Ma = S - b[0]
    p01_v_hi = (Ma * Ma + 4 * S - 1) // (4 * S) if (2 * a[0] <= Ma <= 2 * a[1]) else max((a[0] * max(0, Ma - a[0]) + S - 1) // S, (a[1] * max(0, Ma - a[1]) + S - 1) // S)
    p01_hi = sqrt_hi(p01_v_hi)
    p01_lo = sqrt_lo(min(mul_lo(a[0], S - b[1] - a[0]) if S > b[1] + a[0] else 0,
                         mul_lo(a[1], S - b[1] - a[1]) if S > b[1] + a[1] else 0))
    Mb = S - a[0]
    p02_v_hi = (Mb * Mb + 4 * S - 1) // (4 * S) if (2 * b[0] <= Mb <= 2 * b[1]) else max((b[0] * max(0, Mb - b[0]) + S - 1) // S, (b[1] * max(0, Mb - b[1]) + S - 1) // S)
    p02_hi = sqrt_hi(p02_v_hi)
    p02_lo = sqrt_lo(min(mul_lo(b[0], S - a[1] - b[0]) if S > a[1] + b[0] else 0,
                         mul_lo(b[1], S - a[1] - b[1]) if S > a[1] + b[1] else 0))
    p12 = (mul_lo(qr[0], rr[0]), mul_hi(qr[1], rr[1]))
    pkl = [[(0,0),(p01_lo,p01_hi),(p02_lo,p02_hi)],[(p01_lo,p01_hi),(0,0),p12],[(p02_lo,p02_hi),p12,(0,0)]]
    al_lo = [min(v[k] for v in va) for k in range(3)]
    be_lo = [min(v[k] for v in vb) for k in range(3)]
    c1 = 2 * y1; u1 = t - c1; u2 = t - c2
    if u1 < 0 or u2 < 0: return -1, -1
    rho = (l0, l1, S); D = [[(0,0)]*3 for _ in range(3)]
    mxD = max(y20, y21); min_off = 10 * S
    for k in range(3):
        for l in range(3):
            if k != l:
                fl = div_lo(mul_lo(c2, rho[k]), rho[l]); fh = div_hi(mul_hi(c2, rho[k]), rho[l])
                D[k][l] = (mul_lo(fl, pkl[k][l][0]), mul_hi(fh, pkl[k][l][1]))
                mxD = max(mxD, D[k][l][1]); min_off = min(min_off, D[k][l][0])
    D[0][0] = (y20, y20); D[1][1] = (y21, y21)
    y22 = max(0, min(y22c, y21, min_off)); D[2][2] = (y22, y22)
    psd_ok = (mxD + y1 <= S)
    if not psd_ok and S - db - y1 > 0:
        ep_max = max(sum(mul_hi(D[k][l][1] - db, mul_hi(S - v_a[k], S - v_b[l]))
                         for k in range(3) for l in range(3) if D[k][l][1] > db)
                     for v_a in va for v_b in vb)
        psd_ok = (mxD + div_hi(mul_hi(y1, ep_max), S - db - y1) <= S)
    if not psd_ok: return -1, -1
    T2_lo = sum(D[k][l][0] for k in range(3) for l in range(3))
    T2_hi = sum(D[k][l][1] for k in range(3) for l in range(3))
    Q2_hi = sum(mul_hi(D[k][l][1], D[k][l][1]) for k in range(3) for l in range(3))
    m_all = min(D[k][l][0] for k in range(3) for l in range(3))
    dm = max(0, min(D[0][0][0], D[1][1][0], D[0][1][0], D[1][0][0]) - m_all)
    ov_lb = 0
    for k in range(3):
        sm = max(sv[m][1] for m in range(3) if m != k)
        t1 = mul_lo(sv[k][0], sqrt_lo(mul_lo(al_lo[k], be_lo[k])))
        t2 = mul_hi(sm, sqrt_hi(mul_hi(S - al_lo[k], S - be_lo[k])))
        if t1 > t2: ov_lb = max(ov_lb, mul_lo(t1 - t2, t1 - t2))
    tau_v, q2_v, q1_m1_v = [], [], []
    for v_a in va:
        for v_b in vb:
            ts = sum(mul_hi(D[k][l][1], mul_hi(S - v_a[k], S - v_b[l])) for k in range(3) for l in range(3))
            c0 = v_a[0] + v_b[0]; d1 = c0 - (v_a[1] + v_b[1]); d2 = c0 - (v_a[2] + v_b[2])
            t1 = mul_lo(d1, a[0]) if d1 >= 0 else -mul_hi(-d1, a[1])
            t2 = mul_lo(d2, b[0]) if d2 >= 0 else -mul_hi(-d2, b[1])
            tau_v.append(ts); q2_v.append((S - c0) + t1 + t2 + ov_lb); q1_m1_v.append(v_a[2] + v_b[2] - S)
    orth_bon = m_all
    for k_ex in range(3):
        m8 = min(D[k][l][0] for k in range(3) for l in range(3) if not (k == k_ex and l == k_ex))
        if m8 <= D[k_ex][k_ex][0]: continue
        o_ub = sqrt_hi(mul_hi(S - al_lo[k_ex], S - be_lo[k_ex]))
        if sv[k_ex][0] > 0:
            rhs = sum(mul_hi(sv[j][1], sqrt_hi(mul_hi(S - al_lo[j], S - be_lo[j]))) for j in range(3) if j != k_ex)
            o_ub = min(o_ub, div_hi(rhs, sv[k_ex][0]))
        o_ub = min(o_ub, S)
        orth_bon = max(orth_bon, m8 - mul_hi(m8 - D[k_ex][k_ex][0], mul_hi(o_ub, o_ub)))
    e21, e22 = y21 - y20, y22 - y20
    q2Sq2 = y20 + (mul_lo(e21, a[0]) if e21 >= 0 else -mul_hi(-e21, a[1])) + (mul_lo(e22, b[0]) if e22 >= 0 else -mul_hi(-e22, b[1]))
    def q1t(g1, qm):
        return m_all + (g1 * mul_lo(dm, qm)) // S if qm >= 0 else m_all - (g1 * mul_hi(dm, -qm) + S - 1) // S
    best_c1, bg, bg1 = 100 * S, 0, 0
    for ig in range(11):
        g = ig * (S // 10)
        for ig1 in range(0, 11, 2):
            g1 = ig1 * (S // 10)
            mx = max(mul_hi(y1, tau_v[i]) + neg_yugq_hi(y1, u2, g, q2_v[i]) - mul_lo_s(u1, q1t(g1, q1_m1_v[i])) for i in range(len(tau_v)))
            if mx < best_c1: best_c1, bg, bg1 = mx, g, g1
    for dg in range(-2, 3):
        for dg1 in range(-2, 3):
            g = min(S, max(0, bg + dg * (S // 40))); g1 = min(S, max(0, bg1 + dg1 * (S // 20)))
            best_c1 = min(best_c1, max(mul_hi(y1, tau_v[i]) + neg_yugq_hi(y1, u2, g, q2_v[i]) - mul_lo_s(u1, q1t(g1, q1_m1_v[i])) for i in range(len(tau_v))))
    if orth_bon > m_all:
        for ig in range(21):
            g = ig * (S // 20)
            best_c1 = min(best_c1, max(mul_hi(y1, tau_v[i]) + neg_yugq_hi(y1, u2, g, q2_v[i]) - mul_lo(u1, orth_bon) for i in range(len(tau_v))))
    ab2 = al_lo[2] + be_lo[2]
    if ab2 > S:
        m1s = m_all + mul_lo(dm, ab2 - S)
        for ig in range(11):
            g = ig * (S // 10)
            best_c1 = min(best_c1, max(mul_hi(y1, tau_v[i]) + neg_yugq_hi(y1, u2, g, q2_v[i]) - mul_lo(u1, m1s) for i in range(len(tau_v))))
    cap0 = 2 * mxD
    q1_0 = max(orth_bon, m_all + mul_lo(dm, max(0, ab2 - S)))
    best_c0 = mul_hi(y1, min(cap0, max(tau_v))) - mul_lo(u1, q1_0)
    for ig1 in range(0, 11, 2):
        g1 = ig1 * (S // 10)
        mx_cap = max(mul_hi(y1, cap0) - mul_lo_s(u1, q1t(g1, q1_m1_v[i])) for i in range(len(tau_v)))
        mx_tau = max(mul_hi(y1, tau_v[i]) - mul_lo_s(u1, q1t(g1, q1_m1_v[i])) for i in range(len(tau_v)))
        best_c0 = min(best_c0, min(mx_cap, mx_tau))
    mn = 100 * S
    for ie in (0, 1):
        T1 = 2 * y1 if ie == 0 else 4 * y1; Q1 = (2 if ie == 0 else 4) * mul_hi(y1, y1)
        cross = 2 * (best_c0 if ie == 0 else best_c1)
        TrM_lo = 9 * S + u1 + u2 - T1 - T2_hi; TrM_hi = 9 * S + u1 + u2 - T1 - T2_lo
        if TrM_lo <= 0: return -1, -1
        d8 = (TrM_lo - 8 * S) if TrM_lo > 8 * S else ((8 * S - TrM_hi) if TrM_hi < 8 * S else 0)
        R_hi = mul_hi(u1, u1) + mul_hi(u2, u2) + Q1 + Q2_hi - 2 * mul_lo(u1, y1) - 2 * mul_lo(u2, q2Sq2) + cross
        mn = min(mn, mul_lo(d8, d8) + 8 * S - 8 * R_hi)
    return (1 if mn > 0 else -1), mn

def main():
    path = sys.argv[1]
    t_num, t_den = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) >= 4 else (63, 50)
    t = int(Fraction(t_num, t_den) * S)
    assert t * t_den <= t_num * S
    data = open(path, "rb").read()
    stack = [((0, 3*S//4), (0, 3*S//5), (0, S), (0, S), (0, S), (0, S))]
    pos = 0; n_ok = 0; n_e = 0; n_checked = 0; min_gb = 100 * S
    u = S // 100
    while stack:
        box = stack.pop(); tag = data[pos]; pos += 1
        if tag == ord('E'):
            if n_e < 50 or n_e % 250 == 0:
                st, _ = check_leaf(t, *box, None, True); assert st == 0; n_checked += 1
            n_e += 1
        elif tag == ord('L'):
            cert = tuple(b * u for b in data[pos:pos+8]); pos += 8
            if n_ok < 100 or n_ok % 250 == 0:
                st, gb = check_leaf(t, *box, cert, False); assert st in (0, 1), f"fail at ok={n_ok} st={st} gb={gb}"
                if st == 1 and gb < min_gb: min_gb = gb
                n_checked += 1
            n_ok += 1
        elif tag == ord('S'):
            ax = data[pos]; pos += 1; assert 0 <= ax <= 5
            lo, hi = box[ax]; ml = (lo + hi) >> 1; mh = (lo + hi + 1) >> 1
            b0 = list(box); b0[ax] = (lo, mh); b1 = list(box); b1[ax] = (ml, hi)
            stack.append(tuple(b1)); stack.append(tuple(b0))
        else:
            raise AssertionError(f"bad tag {tag} at {pos-1}")
    assert pos == len(data), f"pos {pos} != len {len(data)}"
    print(f"PURE PYTHON ZERO-FLOAT CROSS-CHECK (t={t_num}/{t_den}): exact EOF {pos}/{len(data)}, ok={n_ok}, empty={n_e}, sampled_verified={n_checked}, min_sampled_GB=+{min_gb}/10^9 [PASS]!")

if __name__ == "__main__":
    main()
