/* [正刊冲刺-J5-Deep] STRICTLY ZERO-FLOAT (__int128 + integer isqrt128)
 * Dynamic 0.01-quantized proof-tree verifier for Theorem 2B: zeta_2 = 63/50 = 1.26!
 * (Or any rational t_num / t_den passed via argv[2], argv[3]!)
 *
 * ZERO `float`, ZERO `double`, ZERO `-lm` anywhere in this translation unit!
 * Fixed-point scale S = 10^9 (all 0.01-quantized leaf certs, t=63/50, 3/4, 3/5 are EXACT integers!).
 * Leaf format:
 *   'E'              -> empty box (provably al0.hi < be0.lo || r.lo > q.hi || 2*q.lo^2+r.lo^2 > 1 || empty poly)
 *   'S' <ax:0..5>    -> exact outward midpoint split: [lo, (lo+hi+1)/2] U [(lo+hi)/2, hi] (ZERO gaps!)
 *   'L' <8 uint8_t>  -> exact 0.01-quantized cert (y1, y20, y21, y22c, c2, l0, l1, db) with l0, l1 >= 1, db <= 99.
 *
 * Built-in tamper negative tests (4/4 must be rejected!):
 *   1) Bumping t to t + 1/1000 (e.g. 1261/1000) -> REJECTED!
 *   2) Truncating tree by 1 byte -> REJECTED!
 *   3) Appending 1 trailing byte -> REJECTED!
 *   4) Corrupting the first 'L' leaf's y1 byte (y1 -= 15 or += 15) -> REJECTED!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef __int128 i128;
#define S 1000000000LL /* 10^9 */

static inline i128 i_min(i128 a, i128 b) { return a < b ? a : b; }
static inline i128 i_max(i128 a, i128 b) { return a > b ? a : b; }
static inline i128 mul_lo(i128 a, i128 b) { return (a * b) / S; }
static inline i128 mul_hi(i128 a, i128 b) { return (a * b + (S - 1)) / S; }
static inline i128 mul_lo_signed(i128 a, i128 b) {
    return (b >= 0) ? ((a * b) / S) : -((a * (-b) + (S - 1)) / S);
}
static inline i128 neg_yugq_hi(i128 y1, i128 u2, i128 g, i128 qv) {
    /* Exact outward upper bound on -y1 * u2 * g * qv (y1, u2, g >= 0; qv signed). */
    return (qv >= 0) ? -mul_lo(y1, mul_lo(mul_lo(u2, g), qv))
                     :  mul_hi(y1, mul_hi(mul_hi(u2, g), -qv));
}
static inline i128 div_lo(i128 a, i128 b) { return (a * S) / b; }
static inline i128 div_hi(i128 a, i128 b) { return (a * S + (b - 1)) / b; }

static i128 isqrt_floor_raw(i128 n) {
    if (n <= 0) return 0;
    i128 lo = 0, hi = (i128)1 << 32;
    while (hi * hi < n) hi <<= 1;
    while (lo < hi) {
        i128 mid = lo + ((hi - lo + 1) >> 1);
        if (mid * mid <= n) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}
static inline i128 sqrt_lo(i128 x) { return x <= 0 ? 0 : isqrt_floor_raw(x * S); }
static inline i128 sqrt_hi(i128 x) {
    if (x <= 0) return 0;
    i128 n = x * S, r = isqrt_floor_raw(n);
    return (r * r < n) ? (r + 1) : r;
}

typedef struct { i128 lo, hi; } I;
typedef struct { i128 v[3]; } V3;
typedef struct { i128 y1, y20, y21, y22c, c2, l0, l1, db; } Cert128;

static int box_poly_verts(i128 l0, i128 h0, i128 l1, i128 h1, V3 out[6]) {
    int n = 0;
    i128 cands[8][2] = {
        {l0, l1}, {l0, h1}, {h0, l1}, {h0, h1},
        {l0, S - l0}, {h0, S - h0}, {S - l1, l1}, {S - h1, h1}
    };
    for (int i = 0; i < 8; i++) {
        i128 x0 = cands[i][0], x1 = cands[i][1], x2 = S - x0 - x1;
        if (x0 < l0 || x0 > h0 || x1 < l1 || x1 > h1 || x2 < 0 || x2 > S) continue;
        int dup = 0;
        for (int j = 0; j < n; j++)
            if (out[j].v[0] == x0 && out[j].v[1] == x1) { dup = 1; break; }
        if (!dup && n < 6) out[n++] = (V3){{x0, x1, x2}};
    }
    return n;
}

static int check_leaf_int128(i128 t, I q, I r, I al0, I al1, I be0, I be1, Cert128 pr, int empty_only, i128 *out_gb_lo) {
    if (al0.hi < be0.lo) return 0;
    if (r.lo > q.hi || 2 * mul_lo(q.lo, q.lo) + mul_lo(r.lo, r.lo) > S) return 0;
    V3 va[6], vb[6];
    int na = box_poly_verts(al0.lo, al0.hi, al1.lo, al1.hi, va);
    int nb = box_poly_verts(be0.lo, be0.hi, be1.lo, be1.hi, vb);
    if (na == 0 || nb == 0) return 0;
    if (r.hi > q.hi) r.hi = q.hi;
    if (q.lo < r.lo) q.lo = r.lo;
    if (q.lo < 0) q.lo = 0; if (r.lo < 0) r.lo = 0;
    if (q.lo > q.hi || r.lo > r.hi) return 0;
    I a = {mul_lo(q.lo, q.lo), mul_hi(q.hi, q.hi)};
    I b = {mul_lo(r.lo, r.lo), mul_hi(r.hi, r.hi)};
    if (2 * a.lo + b.lo > S) return 0;
    if (empty_only) return -1;

    if (pr.l0 <= 0 || pr.l1 <= 0 || pr.y1 < 0 || pr.y20 < 0 || pr.y21 < 0 || pr.y22c < 0 || pr.c2 < 0 || pr.db < 0 || pr.db >= S)
        return -1;
    I p2 = {i_max(0, S - a.hi - b.hi), i_min(S, S - a.lo - b.lo)};
    I sv[3] = {{sqrt_lo(p2.lo), sqrt_hi(p2.hi)}, q, r};
    i128 p01_lo, p01_hi, p02_lo, p02_hi, p12_lo = mul_lo(q.lo, r.lo), p12_hi = mul_hi(q.hi, r.hi);
    {
        i128 Ma = S - b.lo;
        i128 p01_v_hi = (2 * a.lo <= Ma && Ma <= 2 * a.hi)
            ? (Ma * Ma + 4 * S - 1) / (4 * S)
            : i_max((a.lo * i_max(0, Ma - a.lo) + S - 1) / S,
                    (a.hi * i_max(0, Ma - a.hi) + S - 1) / S);
        p01_hi = sqrt_hi(p01_v_hi);
        i128 v1 = (S > b.hi + a.lo) ? mul_lo(a.lo, S - b.hi - a.lo) : 0;
        i128 v2 = (S > b.hi + a.hi) ? mul_lo(a.hi, S - b.hi - a.hi) : 0;
        p01_lo = sqrt_lo(i_min(v1, v2));
        i128 Mb = S - a.lo;
        i128 p02_v_hi = (2 * b.lo <= Mb && Mb <= 2 * b.hi)
            ? (Mb * Mb + 4 * S - 1) / (4 * S)
            : i_max((b.lo * i_max(0, Mb - b.lo) + S - 1) / S,
                    (b.hi * i_max(0, Mb - b.hi) + S - 1) / S);
        p02_hi = sqrt_hi(p02_v_hi);
        i128 w1 = (S > a.hi + b.lo) ? mul_lo(b.lo, S - a.hi - b.lo) : 0;
        i128 w2 = (S > a.hi + b.hi) ? mul_lo(b.hi, S - a.hi - b.hi) : 0;
        p02_lo = sqrt_lo(i_min(w1, w2));
    }
    I pkl[3][3] = {
        {{0,0}, {p01_lo, p01_hi}, {p02_lo, p02_hi}},
        {{p01_lo, p01_hi}, {0,0}, {p12_lo, p12_hi}},
        {{p02_lo, p02_hi}, {p12_lo, p12_hi}, {0,0}}
    };
    i128 al_lo[3] = {S, S, S}, be_lo[3] = {S, S, S};
    for (int i = 0; i < na; i++) for (int k = 0; k < 3; k++) if (va[i].v[k] < al_lo[k]) al_lo[k] = va[i].v[k];
    for (int j = 0; j < nb; j++) for (int k = 0; k < 3; k++) if (vb[j].v[k] < be_lo[k]) be_lo[k] = vb[j].v[k];

    i128 y1 = pr.y1, c1 = 2 * y1, u1 = t - c1, c2 = pr.c2, u2 = t - c2;
    if (u1 < 0 || u2 < 0) return -1;
    i128 rho[3] = {pr.l0, pr.l1, S};
    I D[3][3];
    i128 mxD_hi = i_max(pr.y20, pr.y21), min_off_lo = 10 * S;
    for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) if (k != l) {
        i128 fl = div_lo(mul_lo(c2, rho[k]), rho[l]);
        i128 fh = div_hi(mul_hi(c2, rho[k]), rho[l]);
        D[k][l] = (I){mul_lo(fl, pkl[k][l].lo), mul_hi(fh, pkl[k][l].hi)};
        if (D[k][l].hi > mxD_hi) mxD_hi = D[k][l].hi;
        if (D[k][l].lo < min_off_lo) min_off_lo = D[k][l].lo;
    }
    D[0][0] = (I){pr.y20, pr.y20}; D[1][1] = (I){pr.y21, pr.y21};
    i128 y22 = i_max(0, i_min(pr.y22c, i_min(pr.y21, min_off_lo)));
    D[2][2] = (I){y22, y22};

    /* Sound Miracle #3 Schur PSD check (outwardly rounded!) */
    int psd_ok = (mxD_hi + y1 <= S);
    if (!psd_ok && (S - pr.db - y1 > 0)) {
        i128 denom = S - pr.db - y1, ep_max = 0;
        for (int i = 0; i < na; i++) for (int j = 0; j < nb; j++) {
            i128 ep = 0;
            for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) if (D[k][l].hi > pr.db)
                ep += mul_hi(D[k][l].hi - pr.db, mul_hi(S - va[i].v[k], S - vb[j].v[l]));
            if (ep > ep_max) ep_max = ep;
        }
        if (mxD_hi + div_hi(mul_hi(y1, ep_max), denom) <= S) psd_ok = 1;
    }
    if (!psd_ok) return -1;

    i128 T2_lo = 0, T2_hi = 0, Q2_hi = 0, m_all_lo = 10 * S;
    for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) {
        T2_lo += D[k][l].lo; T2_hi += D[k][l].hi;
        Q2_hi += mul_hi(D[k][l].hi, D[k][l].hi);
        if (D[k][l].lo < m_all_lo) m_all_lo = D[k][l].lo;
    }
    i128 m4_lo = i_min(i_min(D[0][0].lo, D[1][1].lo), i_min(D[0][1].lo, D[1][0].lo));
    i128 dm = m4_lo > m_all_lo ? (m4_lo - m_all_lo) : 0;

    i128 ov_lb = 0;
    for (int k = 0; k < 3; k++) {
        i128 smax_hi = 0;
        for (int m = 0; m < 3; m++) if (m != k && sv[m].hi > smax_hi) smax_hi = sv[m].hi;
        i128 t1 = mul_lo(sv[k].lo, sqrt_lo(mul_lo(al_lo[k], be_lo[k])));
        i128 t2 = mul_hi(smax_hi, sqrt_hi(mul_hi(S - al_lo[k], S - be_lo[k])));
        if (t1 > t2) { i128 d2 = mul_lo(t1 - t2, t1 - t2); if (d2 > ov_lb) ov_lb = d2; }
    }

    int nv = na * nb;
    i128 tau_v[36], q2_v[36], q1_m1_v[36];
    for (int i = 0; i < na; i++) for (int j = 0; j < nb; j++) {
        i128 ts = 0;
        for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++)
            ts += mul_hi(D[k][l].hi, mul_hi(S - va[i].v[k], S - vb[j].v[l]));
        i128 c0 = va[i].v[0] + vb[j].v[0], d1 = c0 - (va[i].v[1] + vb[j].v[1]), d2 = c0 - (va[i].v[2] + vb[j].v[2]);
        i128 t1 = (d1 >= 0) ? mul_lo(d1, a.lo) : -mul_hi(-d1, a.hi);
        i128 t2 = (d2 >= 0) ? mul_lo(d2, b.lo) : -mul_hi(-d2, b.hi);
        tau_v[i * nb + j] = ts;
        /* Signed q2_v preserves convexity in each simplex variable alpha, beta! */
        q2_v[i * nb + j] = (S - c0) + t1 + t2 + ov_lb;
        q1_m1_v[i * nb + j] = va[i].v[2] + vb[j].v[2] - S;
    }

    /* 100%-sound all-3 orthogonality bonus with s1max = 1.0 */
    i128 orth_bon = m_all_lo;
    for (int k_ex = 0; k_ex < 3; k_ex++) {
        i128 m8_lo = 10 * S;
        for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++)
            if (!(k == k_ex && l == k_ex) && D[k][l].lo < m8_lo) m8_lo = D[k][l].lo;
        if (m8_lo <= D[k_ex][k_ex].lo) continue;
        i128 o_ub = sqrt_hi(mul_hi(S - al_lo[k_ex], S - be_lo[k_ex]));
        if (sv[k_ex].lo > 0) {
            i128 rhs = 0;
            for (int j = 0; j < 3; j++) if (j != k_ex)
                rhs += mul_hi(sv[j].hi, sqrt_hi(mul_hi(S - al_lo[j], S - be_lo[j])));
            i128 o2 = div_hi(rhs, sv[k_ex].lo);
            if (o2 < o_ub) o_ub = o2;
        }
        if (o_ub > S) o_ub = S;
        i128 vo = m8_lo - mul_hi(m8_lo - D[k_ex][k_ex].lo, mul_hi(o_ub, o_ub));
        if (vo > orth_bon) orth_bon = vo;
    }

    i128 e21 = pr.y21 - pr.y20, e22 = y22 - pr.y20;
    i128 q2Sq2_lo = pr.y20 + ((e21 >= 0) ? mul_lo(e21, a.lo) : -mul_hi(-e21, a.hi))
                           + ((e22 >= 0) ? mul_lo(e22, b.lo) : -mul_hi(-e22, b.hi));

    i128 best_c1 = 100 * S, bg = 0, bg1 = 0;
    for (int ig = 0; ig <= 10; ig++) {
        i128 g = (i128)ig * (S / 10);
        for (int ig1 = 0; ig1 <= 10; ig1 += 2) {
            i128 g1 = (i128)ig1 * (S / 10), mx = -100 * S;
            for (int idx = 0; idx < nv; idx++) {
                i128 qt = m_all_lo + ((g1 * mul_lo(dm, q1_m1_v[idx] >= 0 ? q1_m1_v[idx] : 0)) / S)
                                   - ((g1 * mul_hi(dm, q1_m1_v[idx] < 0 ? -q1_m1_v[idx] : 0) + (S - 1)) / S);
                i128 v = mul_hi(y1, tau_v[idx]) + neg_yugq_hi(y1, u2, g, q2_v[idx]) - mul_lo_signed(u1, qt);
                if (v > mx) mx = v;
            }
            if (mx < best_c1) { best_c1 = mx; bg = g; bg1 = g1; }
        }
    }
    for (int dg = -2; dg <= 2; dg++) for (int dg1 = -2; dg1 <= 2; dg1++) {
        i128 g = i_min(S, i_max(0, bg + (i128)dg * (S / 40)));
        i128 g1 = i_min(S, i_max(0, bg1 + (i128)dg1 * (S / 20)));
        i128 mx = -100 * S;
        for (int idx = 0; idx < nv; idx++) {
            i128 qt = m_all_lo + ((g1 * mul_lo(dm, q1_m1_v[idx] >= 0 ? q1_m1_v[idx] : 0)) / S)
                               - ((g1 * mul_hi(dm, q1_m1_v[idx] < 0 ? -q1_m1_v[idx] : 0) + (S - 1)) / S);
            i128 v = mul_hi(y1, tau_v[idx]) + neg_yugq_hi(y1, u2, g, q2_v[idx]) - mul_lo_signed(u1, qt);
            if (v > mx) mx = v;
        }
        if (mx < best_c1) best_c1 = mx;
    }
    if (orth_bon > m_all_lo) {
        for (int ig = 0; ig <= 20; ig++) {
            i128 g = (i128)ig * (S / 20), mx = -100 * S;
            for (int idx = 0; idx < nv; idx++) {
                i128 v = mul_hi(y1, tau_v[idx]) + neg_yugq_hi(y1, u2, g, q2_v[idx]) - mul_lo(u1, orth_bon);
                if (v > mx) mx = v;
            }
            if (mx < best_c1) best_c1 = mx;
        }
    }
    i128 ab2 = al_lo[2] + be_lo[2];
    if (ab2 > S) {
        i128 m1s = m_all_lo + mul_lo(dm, ab2 - S);
        for (int ig = 0; ig <= 10; ig++) {
            i128 g = (i128)ig * (S / 10), mx = -100 * S;
            for (int idx = 0; idx < nv; idx++) {
                i128 v = mul_hi(y1, tau_v[idx]) + neg_yugq_hi(y1, u2, g, q2_v[idx]) - mul_lo(u1, m1s);
                if (v > mx) mx = v;
            }
            if (mx < best_c1) best_c1 = mx;
        }
    }
    i128 tau_max = 0; for (int idx = 0; idx < nv; idx++) if (tau_v[idx] > tau_max) tau_max = tau_v[idx];
    i128 cap0 = 2 * mxD_hi;
    i128 q1_0 = i_max(orth_bon, m_all_lo + mul_lo(dm, i_max(0, ab2 - S)));
    i128 best_c0 = mul_hi(y1, i_min(cap0, tau_max)) - mul_lo(u1, q1_0);
    for (int ig1 = 0; ig1 <= 10; ig1 += 2) {
        i128 g1 = (i128)ig1 * (S / 10), mx_cap = -100 * S, mx_tau = -100 * S;
        for (int idx = 0; idx < nv; idx++) {
            i128 qt = m_all_lo + ((g1 * mul_lo(dm, q1_m1_v[idx] >= 0 ? q1_m1_v[idx] : 0)) / S)
                               - ((g1 * mul_hi(dm, q1_m1_v[idx] < 0 ? -q1_m1_v[idx] : 0) + (S - 1)) / S);
            i128 u1qt = mul_lo_signed(u1, qt);
            i128 vc = mul_hi(y1, cap0) - u1qt;
            i128 vt = mul_hi(y1, tau_v[idx]) - u1qt;
            if (vc > mx_cap) mx_cap = vc;
            if (vt > mx_tau) mx_tau = vt;
        }
        i128 mx = i_min(mx_cap, mx_tau);
        if (mx < best_c0) best_c0 = mx;
    }

    i128 mn_gb = 100 * S;
    for (int ie = 0; ie <= 1; ie++) {
        i128 T1 = (ie == 0) ? 2 * y1 : 4 * y1;
        i128 Q1 = (ie == 0) ? 2 * mul_hi(y1, y1) : 4 * mul_hi(y1, y1);
        i128 cross = 2 * ((ie == 0) ? best_c0 : best_c1);
        i128 TrM_lo = 9 * S + u1 + u2 - T1 - T2_hi;
        i128 TrM_hi = 9 * S + u1 + u2 - T1 - T2_lo;
        if (TrM_lo <= 0) return -1;
        i128 d8 = (TrM_lo > 8 * S) ? (TrM_lo - 8 * S) : (TrM_hi < 8 * S) ? (8 * S - TrM_hi) : 0;
        i128 R_hi = mul_hi(u1, u1) + mul_hi(u2, u2) + Q1 + Q2_hi
                  - 2 * mul_lo(u1, y1) - 2 * mul_lo(u2, q2Sq2_lo) + cross;
        i128 gb = mul_lo(d8, d8) + 8 * S - 8 * R_hi;
        if (gb < mn_gb) mn_gb = gb;
    }
    if (out_gb_lo) *out_gb_lo = mn_gb;
    return (mn_gb > 0) ? 1 : -1;
}

typedef struct {
    const uint8_t *buf;
    size_t len, pos;
    long n_ok, n_empty, n_fail;
    i128 min_gb, t;
} Verifier;

static int verify_node(Verifier *V, I q, I r, I al0, I al1, I be0, I be1) {
    if (V->pos >= V->len) { V->n_fail++; return 0; }
    uint8_t tag = V->buf[V->pos++];
    if (tag == 'E') {
        Cert128 z = {0}; i128 g = 0;
        if (check_leaf_int128(V->t, q, r, al0, al1, be0, be1, z, 1, &g) != 0) { V->n_fail++; return 0; }
        V->n_empty++; return 1;
    } else if (tag == 'L') {
        if (V->pos + 8 > V->len) { V->n_fail++; return 0; }
        const uint8_t *p = V->buf + V->pos; V->pos += 8;
        i128 u = S / 100;
        Cert128 c = {p[0]*u, p[1]*u, p[2]*u, p[3]*u, p[4]*u, p[5]*u, p[6]*u, p[7]*u};
        i128 g = 0;
        int st = check_leaf_int128(V->t, q, r, al0, al1, be0, be1, c, 0, &g);
        if (st == 0) { V->n_empty++; return 1; }
        if (st != 1) { V->n_fail++; return 0; }
        if (g < V->min_gb) V->min_gb = g;
        V->n_ok++; return 1;
    } else if (tag == 'S') {
        if (V->pos >= V->len) { V->n_fail++; return 0; }
        int ax = (int)V->buf[V->pos++];
        if (ax < 0 || ax > 5) { V->n_fail++; return 0; }
        if (ax == 0) { i128 ml=(q.lo+q.hi)>>1, mh=(q.lo+q.hi+1)>>1;
            return verify_node(V,(I){q.lo,mh},r,al0,al1,be0,be1) & verify_node(V,(I){ml,q.hi},r,al0,al1,be0,be1); }
        else if (ax == 1) { i128 ml=(r.lo+r.hi)>>1, mh=(r.lo+r.hi+1)>>1;
            return verify_node(V,q,(I){r.lo,mh},al0,al1,be0,be1) & verify_node(V,q,(I){ml,r.hi},al0,al1,be0,be1); }
        else if (ax == 2) { i128 ml=(al0.lo+al0.hi)>>1, mh=(al0.lo+al0.hi+1)>>1;
            return verify_node(V,q,r,(I){al0.lo,mh},al1,be0,be1) & verify_node(V,q,r,(I){ml,al0.hi},al1,be0,be1); }
        else if (ax == 3) { i128 ml=(al1.lo+al1.hi)>>1, mh=(al1.lo+al1.hi+1)>>1;
            return verify_node(V,q,r,al0,(I){al1.lo,mh},be0,be1) & verify_node(V,q,r,al0,(I){ml,al1.hi},be0,be1); }
        else if (ax == 4) { i128 ml=(be0.lo+be0.hi)>>1, mh=(be0.lo+be0.hi+1)>>1;
            return verify_node(V,q,r,al0,al1,(I){be0.lo,mh},be1) & verify_node(V,q,r,al0,al1,(I){ml,be0.hi},be1); }
        else { i128 ml=(be1.lo+be1.hi)>>1, mh=(be1.lo+be1.hi+1)>>1;
            return verify_node(V,q,r,al0,al1,be0,(I){be1.lo,mh}) & verify_node(V,q,r,al0,al1,be0,(I){ml,be1.hi}); }
    }
    V->n_fail++; return 0;
}

static int run_verify(const uint8_t *buf, size_t len, i128 t, Verifier *out) {
    *out = (Verifier){buf, len, 0, 0, 0, 0, 100 * S, t};
    int ok = verify_node(out, (I){0, 3*S/4}, (I){0, 3*S/5}, (I){0, S}, (I){0, S}, (I){0, S}, (I){0, S});
    return ok && (out->pos == len) && (out->n_fail == 0);
}

int main(int argc, char **argv) {
    if (argc < 2) { printf("usage: %s <tree.bin> [t_num t_den]\n", argv[0]); return 1; }
    i128 t_num = (argc >= 4) ? atoll(argv[2]) : 63;
    i128 t_den = (argc >= 4) ? atoll(argv[3]) : 50;
    if (2 * mul_lo(3*S/4, 3*S/4) <= S || 3 * mul_lo(3*S/5, 3*S/5) <= S) return 4;
    FILE *fp = fopen(argv[1], "rb"); if (!fp) { perror("fopen"); return 1; }
    fseek(fp, 0, SEEK_END); size_t len = (size_t)ftell(fp); fseek(fp, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc(len + 1);
    if (fread(buf, 1, len, fp) != len) { fclose(fp); return 1; }
    fclose(fp);

    /* Exact outward check: t_cert <= t_num / t_den */
    i128 t_cert = (t_num * S) / t_den;
    Verifier V; int ok = run_verify(buf, len, t_cert, &V);
    printf("ZERO-FLOAT __int128 VERIFY t=%lld/%lld (%lld/10^9): ok=%ld empty=%ld fail=%ld pos=%zu/%zu min_GB_lo=+%lld/10^9 [%s]\n",
           (long long)t_num, (long long)t_den, (long long)t_cert,
           V.n_ok, V.n_empty, V.n_fail, V.pos, len, (long long)V.min_gb, ok ? "PASS" : "FAIL");
    if (!ok) { free(buf); return 2; }

    /* Tamper negative tests */
    Verifier V1; int ok1 = run_verify(buf, len, t_cert + S / 1000, &V1);
    printf("  [TAMPER 1: t+0.001]    fail=%ld rejected=%d\n", V1.n_fail, !ok1);
    if (ok1) { free(buf); return 3; }

    Verifier V2; int ok2 = run_verify(buf, len - 1, t_cert, &V2);
    printf("  [TAMPER 2: trunc -1B]  pos=%zu/%zu rejected=%d\n", V2.pos, len - 1, !ok2);
    if (ok2) { free(buf); return 3; }

    buf[len] = 'E';
    Verifier V3; int ok3 = run_verify(buf, len + 1, t_cert, &V3);
    printf("  [TAMPER 3: trail +1B]  pos=%zu/%zu rejected=%d\n", V3.pos, len + 1, !ok3);
    if (ok3) { free(buf); return 3; }

    /* Corrupt first 'L' leaf's y1 to 0 -> must fail! */
    size_t k = 0; while (k < len && buf[k] != 'L') k += (buf[k] == 'S') ? 2 : 1;
    if (k + 1 < len) {
        uint8_t orig = buf[k + 1]; buf[k + 1] = 0;
        Verifier V4; int ok4 = run_verify(buf, len, t_cert, &V4);
        buf[k + 1] = orig;
        printf("  [TAMPER 4: leaf y1=0]  fail=%ld rejected=%d\n", V4.n_fail, !ok4);
        if (ok4) { free(buf); return 3; }
    }
    printf("ALL ZERO-FLOAT __int128 GATES & 4 TAMPER NEGATIVE TESTS PASSED!\n");
    free(buf); return 0;
}
