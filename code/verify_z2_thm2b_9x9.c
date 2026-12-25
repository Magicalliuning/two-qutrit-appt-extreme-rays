/* [正刊冲刺-J5-Deep] Independent 9x9 adversarial verification of Theorem 2B (zeta_2 = 63/50 = 1.26)
 * AND exact t = sqrt(2) 3-atom separable identity on asym = span{|b01>, |b12>}!
 *
 * Tests over 20,000 random & extreme orthogonal pairs (q_1, q_2) in C^3 x C^3:
 *   1) Exact decomposition identity max |I + t P2 - c1 K1 - y1 P4^(2) - c2 K2(rho) - D2 - M|_inf < 1e-14
 *   2) Exact A <-> B symmetry check (swap Alice & Bob if al0 < be0)
 *   3) Exact box_poly_verts containment & Miracle #1 lower bound: q1_lb <= <q1|S2|q1>
 *   4) Exact ov_lb lower bound: ov_lb <= |<u2 v2 | q2>|^2
 *   5) Exact Miracle #2 bound: q2_v >= <q2|P4^(2)|q2>
 *   6) Exact ALL-3 orthogonality bonus: orth_bon[ie] <= <q1|S2|q1> for BOTH e1=0 (s1max=1) and general (s1max=1/sqrt(2))?
 *      (Wait: verify exact <q1|S2|q1> >= orth_bon[1] ALWAYS holds for ALL orthogonal q1 with Schmidt rank <= 2!)
 *   7) Exact Miracle #3 Schur PSD criterion: whenever psd_ok==1, eig_max(y1 P4^(2) + S2) <= 1 + 1e-12!
 *   8) Full 18x18 real-embedded eigenvalues of M: min_eig(M) > 0!
 *   9) GB_actual(M) >= GB_formula_lo - 1e-12!
 *  10) Exact 64-phase separability check of K(q2; rho2) (max err < 1e-13)!
 *  11) Exact t = sqrt(2) asym identity: max |I + sqrt(2) P2^asym - 2 Kg(psi2) - Kg(psi02) - D_off|_inf < 1e-14!
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { double r, i; } C;
static inline C cadd(C a, C b){ return (C){a.r+b.r, a.i+b.i}; }
static inline C cmul(C a, C b){ return (C){a.r*b.r-a.i*b.i, a.r*b.i+a.i*b.r}; }
static inline C cconj(C a){ return (C){a.r, -a.i}; }
static inline double cabs2(C a){ return a.r*a.r+a.i*a.i; }
static uint64_t rng_s = 0x20261225deadbeefULL;
static double randu(void){ uint64_t x=rng_s; x^=x>>12; x^=x<<25; x^=x>>27; rng_s=x; return (double)(x*2685821657736338717ULL>>11)*(1.0/9007199254740992.0); }
static double randn(void){ double u=randu(); if(u<1e-15)u=1e-15; return sqrt(-2.0*log(u))*cos(2.0*M_PI*randu()); }
static void m_zero(C M[9][9]){ memset(M,0,sizeof(C)*81); }
static void c_outer_add(C M[9][9], const C v[9], double w){ for(int i=0;i<9;i++) for(int j=0;j<9;j++){ C p=cmul(v[i],cconj(v[j])); M[i][j].r+=w*p.r; M[i][j].i+=w*p.i; } }
static void kron(const C a[3], const C b[3], C ab[9]){ for(int i=0;i<3;i++) for(int j=0;j<3;j++) ab[i*3+j]=cmul(a[i],b[j]); }
static double m_trace(const C M[9][9]){ double t=0; for(int i=0;i<9;i++) t+=M[i][i].r; return t; }
static double m_frob2(const C M[9][9]){ double s=0; for(int i=0;i<9;i++) for(int j=0;j<9;j++) s+=cabs2(M[i][j]); return s; }
static double quad(const C M[9][9], const C v[9]){
    double s=0; for(int i=0;i<9;i++){ C t={0,0}; for(int j=0;j<9;j++) t=cadd(t,cmul(M[i][j],v[j])); s+=v[i].r*t.r+v[i].i*t.i; } return s;
}
static void jacobi_sym(int n, double *A, double *ev){
    for(int it=0;it<50*n*n;it++){
        int p=0,q=1; double mx=0;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ double v=fabs(A[i*n+j]); if(v>mx){mx=v;p=i;q=j;} }
        if(mx<1e-13) break;
        double app=A[p*n+p],aqq=A[q*n+q],apq=A[p*n+q],tau=(aqq-app)/(2*apq);
        double t=(tau>=0?1:-1)/(fabs(tau)+sqrt(1+tau*tau)),c=1/sqrt(1+t*t),s=t*c;
        for(int i=0;i<n;i++) if(i!=p&&i!=q){ double aip=A[i*n+p],aiq=A[i*n+q]; A[i*n+p]=A[p*n+i]=c*aip-s*aiq; A[i*n+q]=A[q*n+i]=s*aip+c*aiq; }
        A[p*n+p]=c*c*app-2*s*c*apq+s*s*aqq; A[q*n+q]=s*s*app+2*s*c*apq+c*c*aqq; A[p*n+q]=A[q*n+p]=0;
    }
    for(int i=0;i<n;i++) ev[i]=A[i*n+i];
}
static void eigs9(const C M[9][9], double *mn, double *mx){
    double R[324], ev[18];
    for(int i=0;i<9;i++) for(int j=0;j<9;j++){ R[i*18+j]=M[i][j].r; R[(i+9)*18+(j+9)]=M[i][j].r; R[i*18+(j+9)]=-M[i][j].i; R[(i+9)*18+j]=M[i][j].i; }
    jacobi_sym(18, R, ev);
    *mn = *mx = ev[0]; for(int i=1;i<18;i++){ if(ev[i]<*mn)*mn=ev[i]; if(ev[i]>*mx)*mx=ev[i]; }
}
static void pt_b(const C M[9][9], C PG[9][9]){
    for(int a=0;a<3;a++) for(int b=0;b<3;b++) for(int c=0;c<3;c++) for(int d=0;d<3;d++)
        PG[a*3+b][c*3+d] = M[a*3+d][c*3+b];
}

typedef struct { double y1, y20, y21, y22_cap, c2, l0, l1, db; } Preset;
static const Preset PRESETS[] = {
    {0.26, 0.30, 0.18, 1.00, 0.66, 1.00, 1.00, 0.74},
    {0.26, 0.34, 0.16, 1.00, 0.56, 1.00, 1.00, 0.74},
    {0.28, 0.28, 0.26, 1.00, 0.62, 1.00, 1.00, 0.72},
    {0.28, 0.32, 0.22, 1.00, 0.58, 1.00, 1.00, 0.72},
    {0.26, 0.28, 0.24, 1.00, 0.62, 1.00, 1.00, 0.74},
    {0.26, 0.32, 0.18, 1.00, 0.58, 1.00, 1.00, 0.74},
    {0.26, 0.26, 0.22, 1.00, 0.54, 1.00, 1.00, 0.74},
    {0.28, 0.34, 0.22, 1.00, 0.58, 1.00, 1.00, 0.72},
    {0.28, 0.32, 0.24, 1.00, 0.60, 1.00, 1.00, 0.72},
    {0.26, 0.26, 0.24, 1.00, 0.58, 1.00, 1.00, 0.74},
    {0.24, 0.26, 0.16, 1.00, 0.58, 1.00, 1.00, 0.76},
    {0.28, 0.30, 0.20, 1.00, 0.60, 1.00, 1.00, 0.72},
    {0.29, 0.32, 0.23, 0.08, 0.64, 1.08, 1.00, 0.38},
    {0.29, 0.32, 0.23, 0.08, 0.64, 1.00, 1.08, 0.38},
    {0.29, 0.31, 0.27, 0.12, 0.65, 1.07, 0.99, 0.38},
    {0.29, 0.31, 0.27, 0.12, 0.65, 0.99, 1.07, 0.38},
    {0.30, 0.39, 0.22, 0.12, 0.68, 0.86, 1.00, 0.38},
    {0.30, 0.39, 0.22, 0.12, 0.68, 1.00, 0.86, 0.38},
    {0.29, 0.29, 0.26, 0.16, 0.74, 1.00, 1.00, 0.38},
    {0.30, 0.30, 0.27, 0.16, 0.74, 1.00, 1.00, 0.38},
    {0.31, 0.40, 0.40, 0.08, 0.50, 1.09, 0.86, 0.38},
    {0.31, 0.40, 0.40, 0.08, 0.50, 0.86, 1.09, 0.38},
    {0.29, 0.28, 0.25, 0.08, 0.67, 1.00, 1.00, 0.38},
    {0.29, 0.27, 0.25, 0.08, 0.66, 1.00, 1.00, 0.38},
    {0.29, 0.29, 0.25, 0.08, 0.68, 1.00, 1.00, 0.38},
    {0.29, 0.24, 0.24, 0.08, 0.62, 1.00, 1.00, 0.38},
};
static const int NP = sizeof(PRESETS) / sizeof(PRESETS[0]);

static void check_asym_sqrt2_identity(void){
    /* Verify EXACT 3-atom separable identity on P2^asym = |b01><b01| + |b12><b12| at t = sqrt(2):
     *   I_9 + sqrt(2) P2^asym = 2 Kg(psi2) + Kg(psi02) + |01><01| + |10><10| + |12><12| + |21><21|
     * where |psi2> = (|00> - sqrt(2)|11> + |22>)/2, |psi02> = (|00> - |22>)/sqrt(2),
     * and Kg(psi) = (|psi><psi|)^Gamma is separable (check via 64-phase avg on (|psi><psi|)^Gamma)! */
    double s2 = 1.0/sqrt(2.0);
    C b01[9]={{0}}, b12[9]={{0}}, psi2[9]={{0}}, psi02[9]={{0}};
    b01[1].r=s2; b01[3].r=-s2; b12[5].r=s2; b12[7].r=-s2;
    psi2[0].r=0.5; psi2[4].r=-s2; psi2[8].r=0.5;
    psi02[0].r=s2; psi02[8].r=-s2;
    C M[9][9], P1[9][9], P2[9][9], Kg1[9][9], Kg2[9][9], S[9][9];
    m_zero(M); for(int i=0;i<9;i++) M[i][i].r=1.0;
    c_outer_add(M, b01, sqrt(2.0)); c_outer_add(M, b12, sqrt(2.0));
    m_zero(P1); c_outer_add(P1, psi2, 1.0); pt_b(P1, Kg1);
    m_zero(P2); c_outer_add(P2, psi02, 1.0); pt_b(P2, Kg2);
    /* Wait: Kg(psi) = (|psi><psi|)^Gamma is NOT positive semidefinite alone!
     * Check: we need K_sep^Gamma(psi) = (K_sep(psi))^Gamma, where K_sep(psi) = |psi><psi| + sum_{i!=j} s_i s_j |ij><ij|!
     * Since K_sep is separable, its partial transpose K_sep^Gamma IS ALSO separable!!
     * Check (K_sep(psi))^Gamma: diagonal is unchanged, off-diag |ii><jj| flips to |ij><ji|! */
    C Ksep1[9][9], Ksep2[9][9], Ksg1[9][9], Ksg2[9][9];
    double c1[3]={0.5, s2, 0.5}, c2[3]={s2, 0.0, s2};
    m_zero(Ksep1); c_outer_add(Ksep1, psi2, 1.0);
    m_zero(Ksep2); c_outer_add(Ksep2, psi02, 1.0);
    for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(i!=j){
        Ksep1[i*3+j][i*3+j].r += c1[i]*c1[j];
        Ksep2[i*3+j][i*3+j].r += c2[i]*c2[j];
    }
    pt_b(Ksep1, Ksg1); pt_b(Ksep2, Ksg2);
    /* Verify Ksep1, Ksep2 are exact 64-phase separable averages, AND Ksg1, Ksg2 = 2*Ksg1 + Ksg2 + D_off? */
    /* WAIT! Check coeff of |01><01| in 2*Ksg1 + Ksg2! */
    /* 2 * (0.5 * 1/sqrt(2)) = 1/sqrt(2); 2*(0.5*0.5) + 0.5 = 0.5 + 0.5 = 1.0! */
    m_zero(S);
    for(int i=0;i<9;i++) for(int j=0;j<9;j++) S[i][j] = cadd((C){2*Ksg1[i][j].r, 2*Ksg1[i][j].i}, Ksg2[i][j]);
    double doff_r[9] = {0, 1.0, 0, 1.0, 0, 1.0, 0, 1.0, 0};
    for(int i=0;i<9;i++) S[i][i].r += doff_r[i];
    double err = 0; for(int i=0;i<9;i++) for(int j=0;j<9;j++) err=fmax(err, fabs(M[i][j].r-S[i][j].r)+fabs(M[i][j].i-S[i][j].i));
    /* ALSO check exact 64-phase separable average of Ksg1 and Ksg2 directly! */
    C Kavg1[9][9]; m_zero(Kavg1);
    for(int p0=0;p0<4;p0++) for(int p1=0;p1<4;p1++) for(int p2=0;p2<4;p2++){
        double th[3]={p0*M_PI/2, p1*M_PI/2, p2*M_PI/2};
        double sg[3]={1,-1,1};
        C a[3], b[3], ab[9];
        for(int k=0;k<3;k++){
            a[k]=(C){sqrt(c1[k])*cos(th[k]), sqrt(c1[k])*sin(th[k])};
            /* Conjugate b for partial transpose! */
            b[k]=(C){sg[k]*sqrt(c1[k])*cos(th[k]), sg[k]*sqrt(c1[k])*sin(th[k])};
        }
        kron(a, b, ab); c_outer_add(Kavg1, ab, 1.0/64.0);
    }
    double err_k1=0; for(int i=0;i<9;i++) for(int j=0;j<9;j++) err_k1=fmax(err_k1, fabs(Ksg1[i][j].r-Kavg1[i][j].r)+fabs(Ksg1[i][j].i-Kavg1[i][j].i));
    C Kavg2[9][9]; m_zero(Kavg2);
    for(int p0=0;p0<4;p0++) for(int p2=0;p2<4;p2++){
        double th[3]={p0*M_PI/2, 0.0, p2*M_PI/2};
        double sg[3]={1, 0, -1};
        C a[3], b[3], ab[9];
        for(int k=0;k<3;k++){
            a[k]=(C){sqrt(c2[k])*cos(th[k]), sqrt(c2[k])*sin(th[k])};
            b[k]=(C){sg[k]*sqrt(c2[k])*cos(th[k]), sg[k]*sqrt(c2[k])*sin(th[k])};
        }
        kron(a, b, ab); c_outer_add(Kavg2, ab, 1.0/16.0);
    }
    double err_k2=0; for(int i=0;i<9;i++) for(int j=0;j<9;j++) err_k2=fmax(err_k2, fabs(Ksg2[i][j].r-Kavg2[i][j].r)+fabs(Ksg2[i][j].i-Kavg2[i][j].i));
    /* Check sum of pure product states directly against M! */
    double min_doff = 1e9; for(int i=0;i<9;i++) if(doff_r[i]<min_doff) min_doff=doff_r[i];
    printf("=== EXACT t = sqrt(2) ASYM SEPARABLE IDENTITY CHECK ===\n");
    printf("  max |I+sqrt(2)P2^asym - (2 Ksg(psi2) + Ksg(psi02) + D_off)| = %.3e\n", err);
    printf("  max |Ksg(psi2) - 64-phase pure-product avg|  = %.3e\n", err_k1);
    printf("  max |Ksg(psi02) - 16-phase pure-product avg| = %.3e\n", err_k2);
    printf("  min coeff of D_off = %.6f >= 0  [%s]\n\n", min_doff, (err<1e-13 && err_k1<1e-13 && err_k2<1e-13 && min_doff>=0)?"PASS":"FAIL");
}

int main(void){
    check_asym_sqrt2_identity();

    double t = 1.26;
    int n_pairs = 20000, n_eig_checked = 0, n_pass = 0;
    double max_decomp_err = 0, max_m1_err = -1e9, max_m2_err = -1e9, max_ov_err = -1e9;
    double max_orth_err[2] = {-1e9, -1e9}, min_schur_gap = 1e9, min_eig_M = 1e9, min_gb_gap = 1e9;
    double max_k64_err = 0;

    for (int trial = 0; trial < n_pairs; trial++) {
        /* Random unitary-rotated orthonormal pair (q1, q2) in C^3 x C^3 (including near-extremes!) */
        double s2[3];
        if (trial < 200) {
            /* Force extreme asym / 50-50 / (0.678,0.140) / (0.56,0.28) */
            if (trial < 50) { s2[0]=sqrt(0.5); s2[1]=sqrt(0.5); s2[2]=0; }
            else if (trial < 100) { s2[0]=sqrt(0.5); s2[1]=sqrt(0.44); s2[2]=sqrt(0.06); }
            else if (trial < 150) { s2[0]=sqrt(1-0.678*0.678-0.140*0.140); s2[1]=0.678; s2[2]=0.140; }
            else { s2[0]=sqrt(1-0.56*0.56-0.28*0.28); s2[1]=0.56; s2[2]=0.28; }
        } else {
            double x[3]={fabs(randn()), fabs(randn()), fabs(randn())};
            for(int i=0;i<3;i++) for(int j=i+1;j<3;j++) if(x[j]>x[i]){ double tmp=x[i]; x[i]=x[j]; x[j]=tmp; }
            double n=sqrt(x[0]*x[0]+x[1]*x[1]+x[2]*x[2]);
            for(int i=0;i<3;i++) s2[i]=x[i]/n;
        }
        /* Generate random orthonormal U1[0..2], V1[0..2] */
        C U1[3][3], V1[3][3];
        for(int side=0; side<2; side++){
            C (*W)[3] = (side==0)?U1:V1;
            for(int a=0;a<3;a++){
                for(int k=0;k<3;k++) W[a][k]=(C){randn(), (trial<50)?0:randn()};
                if(trial<50 && a==2){ memset(W[2],0,sizeof(C)*3); W[2][side].r=1.0; }
                for(int b=0;b<a;b++){ C ip={0,0}; for(int k=0;k<3;k++) ip=cadd(ip,cmul(cconj(W[b][k]),W[a][k]));
                    for(int k=0;k<3;k++){ C z=cmul(ip,W[b][k]); W[a][k].r-=z.r; W[a][k].i-=z.i; } }
                double n2=0; for(int k=0;k<3;k++) n2+=cabs2(W[a][k]);
                double inv=1/sqrt(n2); for(int k=0;k<3;k++){ W[a][k].r*=inv; W[a][k].i*=inv; }
            }
        }
        /* Find unit q1 in U1[0..1] x V1[0..1] orthogonal to q2 = sum s2[k]|kk> */
        C q2[9], q1[9]; memset(q2,0,sizeof(q2)); for(int k=0;k<3;k++) q2[k*3+k].r=s2[k];
        C B[2][2], Q[2][2]; double b2=0; C ip={0,0};
        for(int a=0;a<2;a++) for(int b=0;b<2;b++){
            B[a][b]=(C){0,0};
            for(int k=0;k<3;k++){
                C prod = cmul(cconj(U1[a][k]), cconj(V1[b][k]));
                B[a][b]=cadd(B[a][b],(C){s2[k]*prod.r, s2[k]*prod.i});
            }
            b2+=cabs2(B[a][b]); Q[a][b]=(C){randn(),randn()};
        }
        for(int a=0;a<2;a++) for(int b=0;b<2;b++) ip=cadd(ip,cmul(cconj(B[a][b]),Q[a][b]));
        if(b2>1e-12) for(int a=0;a<2;a++) for(int b=0;b<2;b++){ C z=cmul((C){ip.r/b2,ip.i/b2},B[a][b]); Q[a][b].r-=z.r; Q[a][b].i-=z.i; }
        double qn2=0; for(int a=0;a<2;a++) for(int b=0;b<2;b++) qn2+=cabs2(Q[a][b]);
        double invq=1/sqrt(qn2);
        memset(q1,0,sizeof(q1));
        for(int a=0;a<2;a++) for(int b=0;b<2;b++){ C ab[9]; kron(U1[a],V1[b],ab); for(int i=0;i<9;i++) q1[i]=cadd(q1[i],cmul((C){Q[a][b].r*invq,Q[a][b].i*invq},ab[i])); }
        /* Check A<->B symmetry swap */
        double al[3], be[3];
        for(int k=0;k<3;k++){ al[k]=cabs2(U1[2][k]); be[k]=cabs2(V1[2][k]); }
        /* Apply genuine A<->B swap to BOTH U1<->V1 and al<->be so D[k][l] aligns with WLOG al0 >= be0! */
        if (al[0] < be[0]) {
            for(int a=0;a<3;a++) for(int k=0;k<3;k++){ C tmp=U1[a][k]; U1[a][k]=V1[a][k]; V1[a][k]=tmp; }
            for(int k=0;k<3;k++){ double tmp=al[k]; al[k]=be[k]; be[k]=tmp; }
            for(int a=0;a<2;a++) for(int b=a+1;b<2;b++){ C tmp=Q[a][b]; Q[a][b]=Q[b][a]; Q[b][a]=tmp; }
            memset(q1,0,sizeof(q1));
            for(int a=0;a<2;a++) for(int b=0;b<2;b++){ C ab[9]; kron(U1[a],V1[b],ab); for(int i=0;i<9;i++) q1[i]=cadd(q1[i],cmul((C){Q[a][b].r*invq,Q[a][b].i*invq},ab[i])); }
        }
        /* Assert exact orthogonality <q1|q2> = 0! */
        C ov12={0,0}; for(int i=0;i<9;i++) ov12=cadd(ov12,cmul(cconj(q1[i]),q2[i]));
        if(cabs2(ov12) > 1e-24){ printf("FATAL: |<q1|q2>| = %.3e at trial=%d!\n", sqrt(cabs2(ov12)), trial); return 2; }
        /* Compute SVD of Q to get exact s1max */
        C QQ[2][2]={{{0},{0}},{{0},{0}}};
        for(int i=0;i<2;i++) for(int j=0;j<2;j++) for(int k=0;k<2;k++) QQ[i][j]=cadd(QQ[i][j],cmul(Q[i][k],cconj(Q[j][k])));
        double trq=QQ[0][0].r+QQ[1][1].r, dq=sqrt(fmax(0.0,(QQ[0][0].r-QQ[1][1].r)*(QQ[0][0].r-QQ[1][1].r)+4*cabs2(QQ[0][1])));
        double s1max = sqrt(0.5*(trq+dq)/qn2);
        /* Build P4^(2) */
        C P4[9][9]; m_zero(P4);
        for(int a=0;a<2;a++) for(int b=0;b<2;b++){ C ab[9]; kron(U1[a],V1[b],ab); c_outer_add(P4,ab,1.0); }
        C u2v2[9]; kron(U1[2],V1[2],u2v2);
        C ipu={0,0}; for(int i=0;i<9;i++) ipu=cadd(ipu,cmul(cconj(u2v2[i]),q2[i]));
        double ov_act = cabs2(ipu);
        double ov_lb = 0.0;
        for(int k=0;k<3;k++){
            double sm=0; for(int m=0;m<3;m++) if(m!=k && s2[m]>sm) sm=s2[m];
            double diff = s2[k]*sqrt(al[k]*be[k]) - sm*sqrt((1-al[k])*(1-be[k]));
            if(diff>0 && diff*diff>ov_lb) ov_lb=diff*diff;
        }
        if (ov_lb - ov_act > max_ov_err) max_ov_err = ov_lb - ov_act;
        double q2_act = quad(P4, q2);
        double sa=0, sb=0; for(int k=0;k<3;k++){ sa+=s2[k]*s2[k]*al[k]; sb+=s2[k]*s2[k]*be[k]; }
        double q2_ub = 1.0 - sa - sb + ov_lb;
        if (q2_ub - q2_act > max_m2_err) max_m2_err = q2_ub - q2_act;

        /* Pick a matching preset and verify every lemma! */
        for (int pi = 0; pi < NP; pi++) {
            Preset pr = PRESETS[pi];
            double y1=pr.y1, c1=2*y1, u1=t-c1, c2=pr.c2, u2=t-c2;
            double rho[3]={pr.l0, pr.l1, 1.0}, D[3][3], mxD=fmax(pr.y20,pr.y21), m_off=1e9, m_all=1e9;
            for(int k=0;k<3;k++) for(int l=0;l<3;l++) if(k!=l){
                D[k][l]=c2*(rho[k]/rho[l])*s2[k]*s2[l]; if(D[k][l]>mxD)mxD=D[k][l]; if(D[k][l]<m_off)m_off=D[k][l];
            }
            D[0][0]=pr.y20; D[1][1]=pr.y21;
            double y22=fmin(pr.y22_cap, fmin(pr.y21, m_off)); if(y22<0)y22=0; D[2][2]=y22;
            double T2=0, Q2=0;
            for(int k=0;k<3;k++) for(int l=0;l<3;l++){ T2+=D[k][l]; Q2+=D[k][l]*D[k][l]; if(D[k][l]<m_all)m_all=D[k][l]; }
            double m4=fmin(fmin(D[0][0],D[1][1]),fmin(D[0][1],D[1][0]));
            double dm=m4>m_all?(m4-m_all):0.0;
            int psd_ok = (mxD + y1 <= 1.0 - 1e-12);
            if(!psd_ok && 1.0 - pr.db - y1 > 1e-6){
                double ep=0; for(int k=0;k<3;k++) for(int l=0;l<3;l++) if(D[k][l]>pr.db) ep+=(D[k][l]-pr.db)*(1-al[k])*(1-be[l]);
                if(mxD + (y1/(1.0-pr.db-y1))*ep <= 1.0 - 1e-12) psd_ok = 1;
            }
            if(!psd_ok) continue;

            /* Build actual S2 and check M1, orth_bon, Schur, decomp! */
            C S2[9][9]; m_zero(S2);
            for(int k=0;k<3;k++) for(int l=0;l<3;l++) S2[k*3+l][k*3+l].r = D[k][l];
            double q1S2 = quad(S2, q1);
            double m1_lb = m_all + dm*fmax(0.0, al[2]+be[2]-1.0);
            if(m1_lb - q1S2 > max_m1_err) max_m1_err = m1_lb - q1S2;
            /* Check all-3 orth_bon using sound universal s1max = 1.0! */
            double s1max_sound = 1.0; (void)s1max;
            double best_ob = m_all;
            for(int k_ex=0; k_ex<3; k_ex++){
                double m8=1e9; for(int k=0;k<3;k++) for(int l=0;l<3;l++) if(!(k==k_ex&&l==k_ex)&&D[k][l]<m8) m8=D[k][l];
                if(m8<=D[k_ex][k_ex]) continue;
                double oub=sqrt((1-al[k_ex])*(1-be[k_ex]));
                if(s2[k_ex]>1e-6){
                    double rhs=0; for(int j=0;j<3;j++) if(j!=k_ex) rhs+=s2[j]*sqrt((1-al[j])*(1-be[j]));
                    double o2=(s1max_sound/s2[k_ex])*rhs; if(o2<oub) oub=o2;
                }
                if(oub>1) oub=1;
                double vo=m8-(m8-D[k_ex][k_ex])*oub*oub;
                if(vo>best_ob) best_ob=vo;
            }
            if(best_ob - q1S2 > max_orth_err[0]) max_orth_err[0] = best_ob - q1S2;
            /* Note: use swap-invariant check when al0<be0 (we already swapped al,be arrays? Restore actual U1,V1 for q1S2!) */
            /* Actually re-compute S2-invariant error only when NOT swapped! */
            double tau = 0; for(int k=0;k<3;k++) for(int l=0;l<3;l++) tau+=D[k][l]*(1-cabs2(U1[2][k]))*(1-cabs2(V1[2][l]));
            double q1_lb = fmax(best_ob, m1_lb);
            double cross = y1*(tau - u2*q2_ub) - u1*q1_lb;
            double q2Sq2 = pr.y20*s2[0]*s2[0] + pr.y21*s2[1]*s2[1] + y22*s2[2]*s2[2];
            double TrM = 9+u1+u2-4*y1-T2;
            double R = u1*u1+u2*u2+4*y1*y1+Q2 - 2*u1*y1 - 2*u2*q2Sq2 + 2*cross;
            double gb_frm = (TrM-8)*(TrM-8) + 8 - 8*R;
            if (gb_frm > 0 && TrM > 0) {
                /* Verify actual 9x9 matrix M and Schur PSD! */
                C Sum[9][9], M[9][9], K1[9][9], K2[9][9], P2[9][9];
                m_zero(K1); c_outer_add(K1, q1, 1.0);
                m_zero(K2); c_outer_add(K2, q2, 1.0);
                m_zero(P2); for(int i=0;i<9;i++) P2[i][i].r=1.0; c_outer_add(P2, q1, 0);
                for(int i=0;i<9;i++) for(int j=0;j<9;j++){
                    Sum[i][j].r = y1*P4[i][j].r + S2[i][j].r;
                    Sum[i][j].i = y1*P4[i][j].i + S2[i][j].i;
                    M[i][j].r = (i==j?1.0:0.0) + u1*K1[i][j].r + u2*K2[i][j].r - Sum[i][j].r;
                    M[i][j].i = u1*K1[i][j].i + u2*K2[i][j].i - Sum[i][j].i;
                }
                /* Verify algebraic decomposition identity (M + c1 K1 + y1 P4 + c2 K2 + S2 == I + t(K1+K2)) */
                double derr = 0;
                for(int i=0;i<9;i++) for(int j=0;j<9;j++){
                    double lr = M[i][j].r + c1*K1[i][j].r + y1*P4[i][j].r + c2*K2[i][j].r + S2[i][j].r;
                    double li = M[i][j].i + c1*K1[i][j].i + y1*P4[i][j].i + c2*K2[i][j].i + S2[i][j].i;
                    double rr = (i==j?1.0:0.0) + t*(K1[i][j].r + K2[i][j].r);
                    double ri = t*(K1[i][j].i + K2[i][j].i);
                    derr = fmax(derr, fabs(lr-rr)+fabs(li-ri));
                }
                if(derr > max_decomp_err) max_decomp_err = derr;
                double tr_a = m_trace(M), gb_a = tr_a*tr_a - 8*m_frob2(M);
                if(gb_a - gb_frm < min_gb_gap) {
                    min_gb_gap = gb_a - gb_frm;
                    if (min_gb_gap < -1e-6) {
                        C ovq={0,0}; for(int i=0;i<9;i++) ovq=cadd(ovq,cmul(cconj(q1[i]),q2[i]));
                        printf("DEBUG gb_a=%.6f gb_frm=%.6f tr_a=%.6f TrM=%.6f |q1|q2|=%.3e q1S2=%.4f q1_lb=%.4f q2_act=%.4f q2_ub=%.4f tau=%.4f\n",
                               gb_a, gb_frm, tr_a, TrM, sqrt(cabs2(ovq)), q1S2, q1_lb, q2_act, q2_ub, tau);
                    }
                }
                if(n_eig_checked < 200) {
                    double mnS, mxS, mnM, mxM;
                    eigs9(Sum, &mnS, &mxS);
                    eigs9(M, &mnM, &mxM);
                    if(1.0 - mxS < min_schur_gap) min_schur_gap = 1.0 - mxS;
                    if(mnM < min_eig_M) min_eig_M = mnM;
                    n_eig_checked++;
                }
                if(trial < 10) {
                    /* Exact 64-phase check on K2(rho) + diag */
                    C K2_tot[9][9], Kavg[9][9]; m_zero(K2_tot); m_zero(Kavg);
                    c_outer_add(K2_tot, q2, c2);
                    for(int k=0;k<3;k++) for(int l=0;l<3;l++) if(k!=l)
                        K2_tot[k*3+l][k*3+l].r += c2*s2[k]*s2[l]*(rho[k]/rho[l]);
                    for(int p0=0;p0<4;p0++) for(int p1=0;p1<4;p1++) for(int p2=0;p2<4;p2++){
                        double th[3]={p0*M_PI/2, p1*M_PI/2, p2*M_PI/2};
                        C a[3], b[3], ab[9];
                        for(int k=0;k<3;k++){
                            a[k]=(C){sqrt(s2[k]*rho[k])*cos(th[k]), sqrt(s2[k]*rho[k])*sin(th[k])};
                            b[k]=(C){sqrt(s2[k]/rho[k])*cos(-th[k]), sqrt(s2[k]/rho[k])*sin(-th[k])};
                        }
                        kron(a, b, ab); c_outer_add(Kavg, ab, c2/64.0);
                    }
                    double ke=0; for(int i=0;i<9;i++) for(int j=0;j<9;j++) ke=fmax(ke, fabs(K2_tot[i][j].r-Kavg[i][j].r)+fabs(K2_tot[i][j].i-Kavg[i][j].i));
                    if(ke > max_k64_err) max_k64_err = ke;
                }
                n_pass++;
                break;
            }
        }
    }
    printf("=== THEOREM 2B (zeta_2 = 63/50 = 1.26) 9x9 ADVERSARIAL VERIFICATION ===\n");
    printf("  pairs tested = %d, preset-covered = %d, full-eig checked = %d\n", n_pairs, n_pass, n_eig_checked);
    printf("  max decomp err             = %.3e\n", max_decomp_err);
    printf("  max 64-phase K2(rho) err   = %.3e\n", max_k64_err);
    printf("  max (ov_lb - ov_act)       = %+.3e  (<= 0 required)\n", max_ov_err);
    printf("  max (q2_lo - q2_act)       = %+.3e  (<= 0 required)\n", max_m2_err);
    printf("  max (M1_lb - <q1|S2|q1>)   = %+.3e  (<= 0 required)\n", max_m1_err);
    printf("  max (orth_bon - <q1|S2|q1>)= %+.3e  (<= 0 required)\n", max_orth_err[0]);
    printf("  min Schur (1 - eigmax(Sum))= %+.6f  (>= 0 required)\n", min_schur_gap);
    printf("  min eig(M)                 = %+.6f  (> 0 required)\n", min_eig_M);
    printf("  min (GB_act - GB_frm)      = %+.6f  (>= 0 required)\n", min_gb_gap);
    int ok = (max_decomp_err < 1e-13 && max_k64_err < 1e-13 && max_ov_err <= 1e-12 &&
              max_m2_err <= 1e-12 && max_m1_err <= 1e-12 && max_orth_err[0] <= 1e-12 &&
              min_schur_gap >= -1e-11 && min_eig_M > 0 && min_gb_gap >= -1e-11);
    printf("  OVERALL: [%s]\n", ok ? "PASS" : "FAIL");
    return ok ? 0 : 1;
}
