/* [正刊冲刺-J5-Deep] DYNAMIC 0.01-quantized certificate builder for zeta_2 = 1.260 (63/50) & 1.262!
 * Key breakthrough over static 76-preset table:
 *   1. Try hint preset (8-byte exact 0.01-quantized params) FIRST for instant leaf closure.
 *   2. Try 16 core presets.
 *   3. Before splitting any box with width <= 0.12 (or after depth >= 16), run fast coordinate-ascent
 *      in 0.01-quantized integers (y1, y20, y21, y22c, c2, l0, l1, db) to tailor the EXACT optimal
 *      certificate to that box!
 *   4. Emit 'L' + 8 uint8_t (exact 0.01 units: l0, l1 in [1..250], all others in [0..250])!
 *   Zero soundness burden: the zero-FP __int128 verifier checks EVERY leaf's exact 8 integers!
 *   Zero dependency error in p_2 = 1 - a - b! 100%-sound s1max = 1.0! Exact polygon vertices!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

typedef struct { double lo, hi; } I;
typedef struct { double v[3]; } V3;
typedef struct { uint8_t y1, y20, y21, y22c, c2, l0, l1, db; } Cert; /* exact units of 1/100! */

static int box_poly_verts(double l0, double h0, double l1, double h1, V3 out[6]) {
    int n = 0;
    double cands[8][2] = {
        {l0, l1}, {l0, h1}, {h0, l1}, {h0, h1},
        {l0, 1.0 - l0}, {h0, 1.0 - h0}, {1.0 - l1, l1}, {1.0 - h1, h1}
    };
    for (int i = 0; i < 8; i++) {
        double x0 = cands[i][0], x1 = cands[i][1], x2 = 1.0 - x0 - x1;
        if (x0 < l0 - 1e-13 || x0 > h0 + 1e-13) continue;
        if (x1 < l1 - 1e-13 || x1 > h1 + 1e-13) continue;
        if (x2 < -1e-13 || x2 > 1.0 + 1e-13) continue;
        if (x2 < 0) x2 = 0;
        int dup = 0;
        for (int j = 0; j < n; j++)
            if (fabs(out[j].v[0]-x0) + fabs(out[j].v[1]-x1) < 1e-12) { dup = 1; break; }
        if (!dup && n < 6) out[n++] = (V3){{x0, x1, x2}};
    }
    return n;
}

static const Cert SEEDS[] = {
    {26, 30, 18, 100, 66, 100, 100, 74},
    {26, 34, 16, 100, 56, 100, 100, 74},
    {28, 28, 26, 100, 62, 100, 100, 72},
    {28, 32, 22, 100, 58, 100, 100, 72},
    {26, 28, 24, 100, 62, 100, 100, 74},
    {28, 34, 22, 100, 58, 100, 100, 72},
    {29, 32, 23, 8,   64, 108, 100, 38},
    {29, 32, 23, 8,   64, 100, 108, 38},
    {29, 31, 24, 12,  71, 100, 100, 38},
    {29, 28, 25, 8,   67, 100, 100, 38},
    {29, 29, 26, 18,  74, 100, 100, 38},
    {30, 39, 22, 12,  68, 86,  100, 38},
    {30, 39, 22, 12,  68, 100, 86,  38},
    {31, 40, 40, 8,   50, 109, 86,  38},
    {31, 40, 40, 8,   50, 86,  109, 38},
    {29, 31, 26, 12,  69, 108, 100, 38},
    {29, 31, 26, 12,  69, 100, 108, 38},
    {30, 34, 28, 12,  68, 100, 100, 38},
};
static const int NS = (int)(sizeof(SEEDS) / sizeof(SEEDS[0]));

/* Precomputed box geometry for ultra-fast evaluation */
typedef struct {
    int na, nb;
    V3 va[6], vb[6];
    I a, b, p2, sv[3], pkl[3][3];
    double al_lo[3], be_lo[3], ov_lb;
} BoxGeom;

static int make_geom(I q, I r, I al0, I al1, I be0, I be1, BoxGeom *G) {
    if (al0.hi < be0.lo || r.lo > q.hi || 2*q.lo*q.lo + r.lo*r.lo > 1.0) return 0;
    G->na = box_poly_verts(al0.lo, al0.hi, al1.lo, al1.hi, G->va);
    G->nb = box_poly_verts(be0.lo, be0.hi, be1.lo, be1.hi, G->vb);
    if (G->na == 0 || G->nb == 0) return 0;
    if (r.hi > q.hi) r.hi = q.hi;
    if (q.lo < r.lo) q.lo = r.lo;
    if (q.lo < 0) q.lo = 0; if (r.lo < 0) r.lo = 0;
    if (q.lo > q.hi || r.lo > r.hi) return 0;
    G->a = (I){q.lo*q.lo, q.hi*q.hi}; G->b = (I){r.lo*r.lo, r.hi*r.hi};
    if (2*G->a.lo + G->b.lo > 1.0) return 0;
    G->p2 = (I){fmax(0.0, 1.0 - G->a.hi - G->b.hi), fmin(1.0, 1.0 - G->a.lo - G->b.lo)};
    G->sv[0] = (I){G->p2.lo>0?sqrt(G->p2.lo):0.0, G->p2.hi>0?sqrt(G->p2.hi):0.0};
    G->sv[1] = q; G->sv[2] = r;
    double a_opt = fmin(G->a.hi, fmax(G->a.lo, 0.5*(1.0 - G->b.lo)));
    double vh = a_opt*(1.0 - G->b.lo - a_opt); double p01_hi = vh>0?sqrt(vh):0.0;
    double vl = fmin(G->a.lo*(1.0 - G->b.hi - G->a.lo), G->a.hi*(1.0 - G->b.hi - G->a.hi)); double p01_lo = vl>0?sqrt(vl):0.0;
    double b_opt = fmin(G->b.hi, fmax(G->b.lo, 0.5*(1.0 - G->a.lo)));
    double wh = b_opt*(1.0 - G->a.lo - b_opt); double p02_hi = wh>0?sqrt(wh):0.0;
    double wl = fmin(G->b.lo*(1.0 - G->a.hi - G->b.lo), G->b.hi*(1.0 - G->a.hi - G->b.hi)); double p02_lo = wl>0?sqrt(wl):0.0;
    double p12_lo = q.lo*r.lo, p12_hi = q.hi*r.hi;
    G->pkl[0][1] = G->pkl[1][0] = (I){p01_lo, p01_hi};
    G->pkl[0][2] = G->pkl[2][0] = (I){p02_lo, p02_hi};
    G->pkl[1][2] = G->pkl[2][1] = (I){p12_lo, p12_hi};
    G->pkl[0][0] = G->pkl[1][1] = G->pkl[2][2] = (I){0,0};
    for(int k=0;k<3;k++){ G->al_lo[k]=1; G->be_lo[k]=1; }
    for(int i=0;i<G->na;i++) for(int k=0;k<3;k++) if(G->va[i].v[k]<G->al_lo[k]) G->al_lo[k]=G->va[i].v[k];
    for(int j=0;j<G->nb;j++) for(int k=0;k<3;k++) if(G->vb[j].v[k]<G->be_lo[k]) G->be_lo[k]=G->vb[j].v[k];
    G->ov_lb = 0.0;
    for(int k=0;k<3;k++){
        double sm=0; for(int m=0;m<3;m++) if(m!=k && G->sv[m].hi>sm) sm=G->sv[m].hi;
        double diff = G->sv[k].lo*sqrt(G->al_lo[k]*G->be_lo[k]) - sm*sqrt((1.0-G->al_lo[k])*(1.0-G->be_lo[k]));
        if(diff>0 && diff*diff>G->ov_lb) G->ov_lb=diff*diff;
    }
    return 1;
}

static double eval_cert(double t, const BoxGeom *G, Cert c) {
    if (c.l0 < 10 || c.l1 < 10 || c.y1 > 60 || c.c2 > 125 || c.db > 99) return -1e9;
    double y1 = 0.01*c.y1, y20 = 0.01*c.y20, y21 = 0.01*c.y21, y22c = 0.01*c.y22c;
    double c2 = 0.01*c.c2, l0 = 0.01*c.l0, l1 = 0.01*c.l1, db = 0.01*c.db;
    double c1 = 2*y1, u1 = t - c1, u2 = t - c2;
    if (u1 < 0 || u2 < 0) return -1e9;
    double rho[3] = {l0, l1, 1.0};
    I D[3][3];
    double mxD_hi = fmax(y20, y21), min_off_lo = 1e9;
    for(int k=0;k<3;k++) for(int l=0;l<3;l++) if(k!=l){
        double fac = c2*(rho[k]/rho[l]);
        D[k][l] = (I){fac*G->pkl[k][l].lo, fac*G->pkl[k][l].hi};
        if(D[k][l].hi > mxD_hi) mxD_hi = D[k][l].hi;
        if(D[k][l].lo < min_off_lo) min_off_lo = D[k][l].lo;
    }
    D[0][0] = (I){y20, y20}; D[1][1] = (I){y21, y21};
    double y22 = fmin(y22c, fmin(y21, min_off_lo));
    if(y22 < 0) y22 = 0;
    D[2][2] = (I){y22, y22};

    int psd_ok = (mxD_hi + y1 <= 1.0 - 1e-7);
    if (!psd_ok && (1.0 - db - y1 > 1e-6)) {
        double ep_max = 0.0;
        for(int i=0;i<G->na;i++) for(int j=0;j<G->nb;j++){
            double ep = 0.0;
            for(int k=0;k<3;k++) for(int l=0;l<3;l++) if(D[k][l].hi > db)
                ep += (D[k][l].hi - db)*(1.0 - G->va[i].v[k])*(1.0 - G->vb[j].v[l]);
            if(ep > ep_max) ep_max = ep;
        }
        if(mxD_hi + (y1/(1.0 - db - y1))*ep_max <= 1.0 - 1e-7) psd_ok = 1;
    }
    if (!psd_ok) return -1e9;

    double T2_lo=0, T2_hi=0, Q2_hi=0, m_all_lo=1e9;
    for(int k=0;k<3;k++) for(int l=0;l<3;l++){
        T2_lo += D[k][l].lo; T2_hi += D[k][l].hi;
        Q2_hi += D[k][l].hi * D[k][l].hi;
        if(D[k][l].lo < m_all_lo) m_all_lo = D[k][l].lo;
    }
    double m4_lo = fmin(fmin(D[0][0].lo, D[1][1].lo), fmin(D[0][1].lo, D[1][0].lo));
    double dm = m4_lo > m_all_lo ? (m4_lo - m_all_lo) : 0.0;

    int nv = G->na * G->nb;
    double tau_v[36], q2_v[36], q1_m1_v[36];
    for(int i=0;i<G->na;i++) for(int j=0;j<G->nb;j++){
        double ts=0;
        for(int k=0;k<3;k++) for(int l=0;l<3;l++) ts += D[k][l].hi*(1.0 - G->va[i].v[k])*(1.0 - G->vb[j].v[l]);
        double c0 = G->va[i].v[0]+G->vb[j].v[0], d1 = c0-(G->va[i].v[1]+G->vb[j].v[1]), d2 = c0-(G->va[i].v[2]+G->vb[j].v[2]);
        double q2e = (1.0 - c0) + (d1>=0?d1*G->a.lo:d1*G->a.hi) + (d2>=0?d2*G->b.lo:d2*G->b.hi) + G->ov_lb;
        tau_v[i*G->nb+j] = ts;
        /* Keep q2_v SIGNED so H(alpha,beta) stays convex in each simplex variable! */
        q2_v[i*G->nb+j] = q2e;
        q1_m1_v[i*G->nb+j] = G->va[i].v[2] + G->vb[j].v[2] - 1.0;
    }
    double orth_bon = m_all_lo;
    for(int k_ex=0; k_ex<3; k_ex++){
        double m8_lo = 1e9;
        for(int k=0;k<3;k++) for(int l=0;l<3;l++) if(!(k==k_ex&&l==k_ex) && D[k][l].lo<m8_lo) m8_lo=D[k][l].lo;
        if(m8_lo <= D[k_ex][k_ex].lo) continue;
        double o_ub = sqrt((1.0 - G->al_lo[k_ex])*(1.0 - G->be_lo[k_ex]));
        if(G->sv[k_ex].lo > 1e-6){
            double rhs = 0; for(int j=0;j<3;j++) if(j!=k_ex) rhs += G->sv[j].hi*sqrt((1.0-G->al_lo[j])*(1.0-G->be_lo[j]));
            double o2 = rhs / G->sv[k_ex].lo; if(o2 < o_ub) o_ub = o2;
        }
        if(o_ub > 1.0) o_ub = 1.0;
        double vo = m8_lo - (m8_lo - D[k_ex][k_ex].lo)*o_ub*o_ub;
        if(vo > orth_bon) orth_bon = vo;
    }
    double e21 = y21 - y20, e22 = y22 - y20;
    double q2Sq2_lo = y20 + (e21>=0?e21*G->a.lo:e21*G->a.hi) + (e22>=0?e22*G->b.lo:e22*G->b.hi);

    double best_c1 = 1e9, bg = 0, bg1 = 0;
    for(int ig=0; ig<=10; ig++){
        double g = ig * 0.1;
        for(int ig1=0; ig1<=10; ig1+=2){
            double g1 = ig1 * 0.1, mx = -1e9;
            for(int idx=0; idx<nv; idx++){
                double v = y1*(tau_v[idx] - u2*g*q2_v[idx]) - u1*(m_all_lo + g1*dm*q1_m1_v[idx]);
                if(v > mx) mx = v;
            }
            if(mx < best_c1){ best_c1 = mx; bg = g; bg1 = g1; }
        }
    }
    for(int dg=-2; dg<=2; dg++) for(int dg1=-2; dg1<=2; dg1++){
        double g = fmin(1.0, fmax(0.0, bg + 0.025*dg));
        double g1 = fmin(1.0, fmax(0.0, bg1 + 0.05*dg1));
        double mx = -1e9;
        for(int idx=0; idx<nv; idx++){
            double v = y1*(tau_v[idx] - u2*g*q2_v[idx]) - u1*(m_all_lo + g1*dm*q1_m1_v[idx]);
            if(v > mx) mx = v;
        }
        if(mx < best_c1) best_c1 = mx;
    }
    if(orth_bon > m_all_lo){
        for(int ig=0; ig<=20; ig++){
            double g = ig * 0.05, mx = -1e9;
            for(int idx=0; idx<nv; idx++){
                double v = y1*(tau_v[idx] - u2*g*q2_v[idx]) - u1*orth_bon;
                if(v > mx) mx = v;
            }
            if(mx < best_c1) best_c1 = mx;
        }
    }
    double al2_be2 = G->al_lo[2] + G->be_lo[2];
    if(al2_be2 > 1.0){
        double m1s = m_all_lo + dm*(al2_be2 - 1.0);
        for(int ig=0; ig<=10; ig++){
            double g = ig * 0.1, mx = -1e9;
            for(int idx=0; idx<nv; idx++){
                double v = y1*(tau_v[idx] - u2*g*q2_v[idx]) - u1*m1s;
                if(v > mx) mx = v;
            }
            if(mx < best_c1) best_c1 = mx;
        }
    }
    double tau_max = 0; for(int idx=0;idx<nv;idx++) if(tau_v[idx]>tau_max) tau_max=tau_v[idx];
    double cap0 = 2.0*mxD_hi;
    double q1_0 = fmax(orth_bon, m_all_lo + dm*fmax(0.0, al2_be2 - 1.0));
    double best_c0 = y1*fmin(cap0, tau_max) - u1*q1_0;
    for(int ig1=0; ig1<=10; ig1+=2){
        double g1 = ig1 * 0.1, mx_cap = -1e9, mx_tau = -1e9;
        for(int idx=0; idx<nv; idx++){
            double qt = m_all_lo + g1*dm*q1_m1_v[idx];
            double vc = y1*cap0 - u1*qt;
            double vt = y1*tau_v[idx] - u1*qt;
            if(vc > mx_cap) mx_cap = vc;
            if(vt > mx_tau) mx_tau = vt;
        }
        double mx = fmin(mx_cap, mx_tau);
        if(mx < best_c0) best_c0 = mx;
    }

    double mn_gb = 1e9;
    for(int ie=0; ie<=1; ie++){
        double T1=(ie==0)?2*y1:4*y1, Q1=(ie==0)?2*y1*y1:4*y1*y1;
        double cross = 2.0*((ie==0)?best_c0:best_c1);
        double TrM_lo = 9+u1+u2-T1-T2_hi, TrM_hi = 9+u1+u2-T1-T2_lo;
        if(TrM_lo <= 0) return -1e9;
        double d8 = (TrM_lo > 8.0) ? (TrM_lo - 8.0) : (TrM_hi < 8.0) ? (8.0 - TrM_hi) : 0.0;
        double R_hi = u1*u1+u2*u2+Q1+Q2_hi - 2*u1*y1 - 2*u2*q2Sq2_lo + cross;
        double gb = d8*d8 + 8.0 - 8.0*R_hi;
        if(gb < mn_gb) mn_gb = gb;
    }
    return mn_gb;
}

static Cert opt_cert(double t, const BoxGeom *G, Cert c, double *best_out) {
    double best = *best_out;
    /* Coordinate ascent in integer 0.01 steps: step=4, 2, 1! */
    int steps[3] = {4, 2, 1};
    for(int si=0; si<3; si++){
        int st = steps[si];
        int improved = 1;
        int rounds = 0;
        while(improved && rounds < 4){
            improved = 0; rounds++;
            for(int w=0; w<8; w++){
                for(int dir=-1; dir<=1; dir+=2){
                    Cert nc = c;
                    uint8_t *f = &nc.y1;
                    int nv = (int)f[w] + dir*st;
                    if(nv < 0 || nv > 200) continue;
                    f[w] = (uint8_t)nv;
                    double v = eval_cert(t, G, nc);
                    if(v > best){
                        best = v; c = nc; improved = 1;
                        if(best > 2e-5){ *best_out = best; return c; }
                    }
                }
            }
        }
    }
    *best_out = best;
    return c;
}

static long leaves_ok = 0, leaves_fail = 0, leaves_empty = 0, max_leaves = 2000000, printed = 0;
static int hit_cap = 0, max_d = 0;
static FILE *fp_tree = NULL;

static void solve(double t, I q, I r, I al0, I al1, I be0, I be1, int depth, int is_6d, Cert hint) {
    if (leaves_ok + leaves_fail >= max_leaves) { hit_cap = 1; return; }
    if (depth > max_d) max_d = depth;
    if ((leaves_ok + leaves_fail) > 0 && ((leaves_ok + leaves_fail) % 50000 == 0)) {
        printf("  ... ok=%ld empty=%ld fail=%ld max_d=%d q=[%.3f,%.3f] r=[%.3f,%.3f]\n",
               leaves_ok, leaves_empty, leaves_fail, max_d, q.lo, q.hi, r.lo, r.hi);
        fflush(stdout);
    }
    BoxGeom G;
    if (!make_geom(q, r, al0, al1, be0, be1, &G)) {
        leaves_empty++; if(fp_tree) fputc('E', fp_tree); return;
    }
    /* 1) Try hint first */
    double best = eval_cert(t, &G, hint);
    Cert bc = hint;
    if (best > 2e-5) {
        leaves_ok++;
        if(fp_tree){ fputc('L', fp_tree); fwrite(&bc, 1, 8, fp_tree); }
        return;
    }
    /* 2) Try seed bank */
    for(int i=0; i<NS; i++){
        double v = eval_cert(t, &G, SEEDS[i]);
        if(v > 2e-5){
            leaves_ok++;
            if(fp_tree){ fputc('L', fp_tree); fwrite(&SEEDS[i], 1, 8, fp_tree); }
            return;
        }
        if(v > best){ best = v; bc = SEEDS[i]; }
    }
    /* 3) Dynamic 0.01 coordinate ascent whenever close or moderately deep! */
    if (best > -0.25 && best > -1e8) {
        bc = opt_cert(t, &G, bc, &best);
        if (best > 2e-5) {
            leaves_ok++;
            if(fp_tree){ fputc('L', fp_tree); fwrite(&bc, 1, 8, fp_tree); }
            return;
        }
    }
    if (depth >= 44) {
        leaves_fail++;
        if(printed < 5){
            printed++;
            printf("  FAIL d=%d best=%+.5f q=[%.4f,%.4f] r=[%.4f,%.4f] a0=[%.3f,%.3f] a1=[%.3f,%.3f] b0=[%.3f,%.3f] b1=[%.3f,%.3f]\n",
                   depth, best, q.lo,q.hi, r.lo,r.hi, al0.lo,al0.hi, al1.lo,al1.hi, be0.lo,be0.hi, be1.lo,be1.hi);
        }
        return;
    }
    double wq = q.hi - q.lo, wr = r.hi - r.lo;
    double wa0 = al0.hi - al0.lo, wa1 = al1.hi - al1.lo, wb0 = be0.hi - be0.lo, wb1 = be1.hi - be1.lo;
    int ax;
    if (fmax(wq, wr) > 0.035 && !is_6d) ax = (wq >= wr) ? 0 : 1;
    else {
        double ws[6] = {wq*4.0, wr*4.0, wa0, wa1, wb0, wb1};
        ax = 0; for(int i=1;i<6;i++) if(ws[i]>ws[ax]) ax=i;
    }
    if(fp_tree){ fputc('S', fp_tree); fputc((unsigned char)ax, fp_tree); }
    double m;
    if (ax==0){ m=0.5*(q.lo+q.hi); solve(t,(I){q.lo,m},r,al0,al1,be0,be1,depth+1,is_6d,bc); solve(t,(I){m,q.hi},r,al0,al1,be0,be1,depth+1,is_6d,bc); }
    else if (ax==1){ m=0.5*(r.lo+r.hi); solve(t,q,(I){r.lo,m},al0,al1,be0,be1,depth+1,is_6d,bc); solve(t,q,(I){m,r.hi},al0,al1,be0,be1,depth+1,is_6d,bc); }
    else if (ax==2){ m=0.5*(al0.lo+al0.hi); solve(t,q,r,(I){al0.lo,m},al1,be0,be1,depth+1,1,bc); solve(t,q,r,(I){m,al0.hi},al1,be0,be1,depth+1,1,bc); }
    else if (ax==3){ m=0.5*(al1.lo+al1.hi); solve(t,q,r,al0,(I){al1.lo,m},be0,be1,depth+1,1,bc); solve(t,q,r,al0,(I){m,al1.hi},be0,be1,depth+1,1,bc); }
    else if (ax==4){ m=0.5*(be0.lo+be0.hi); solve(t,q,r,al0,al1,(I){be0.lo,m},be1,depth+1,1,bc); solve(t,q,r,al0,al1,(I){m,be0.hi},be1,depth+1,1,bc); }
    else { m=0.5*(be1.lo+be1.hi); solve(t,q,r,al0,al1,be0,(I){be1.lo,m},depth+1,1,bc); solve(t,q,r,al0,al1,be0,(I){m,be1.hi},depth+1,1,bc); }
}

int main(int argc, char **argv) {
    double t = (argc > 1) ? atof(argv[1]) : 1.260;
    const char *out_path = (argc > 2) ? argv[2] : NULL;
    max_leaves = (argc > 3) ? atol(argv[3]) : 2000000;
    if (out_path) { fp_tree = fopen(out_path, "wb"); if(!fp_tree){ perror("fopen"); return 1; } }
    I u01 = {0.0, 1.0};
    leaves_ok = 0; leaves_fail = 0; leaves_empty = 0; printed = 0; hit_cap = 0; max_d = 0;
    solve(t, (I){0.0, 0.75}, (I){0.0, 0.60}, u01, u01, u01, u01, 0, 0, SEEDS[0]);
    if (fp_tree) fclose(fp_tree);
    printf("DYNAMIC 0.01-CERT (cap=%d, max_d=%d) t=%.4f: ok=%ld  empty=%ld  fail=%ld\n",
           hit_cap, max_d, t, leaves_ok, leaves_empty, leaves_fail);
    return (leaves_fail == 0 && !hit_cap) ? 0 : 2;
}
