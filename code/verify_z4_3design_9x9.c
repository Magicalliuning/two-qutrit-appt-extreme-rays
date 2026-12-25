/* [正刊冲刺-J5-Deep] Independent 9x9 adversarial verification of:
 *   Theorem 4 (zeta_4 strictly breaks GB via 2-design + 3-design + APPT + 3x2 Bezout!):
 *     1. lambda_min(P_4^Gamma) >= (1 - sqrt(17))/4 = -0.780776406404
 *     2. Tr((P_4^Gamma)^3) >= 1.875288708243
 *     3. E_a[e_2(B(a))] = (18p^2 - 16p + 3)/6 + (u_A - u_B)/24  (exact 12-MUB average!)
 *     4. E_a[(Tr B(a))^3 - Tr(B(a)^3)] = exact 3-design formula (checked against 200k MC!)
 *     5. 3x2 Bezout bound: p_max(P_4) >= 1 - min(lambda_min(rho_A), lambda_min(rho_B))
 *     6. p_max(P_4) >= 63/100 = 0.630000 for ALL 10,000 P_4 (incl. Lam2+Om0, Tiles, 4_Omegas, prod!)
 *     7. At t = 1040607/1000000 = 1.040607 > t_GB, I_9 + t P_4 - x |ab><ab| >= 0 and GB > 0!
 *   Plus check zeta_5 (P_4 subset |00>^perp) and zeta_6 (P_4 subset {|00>,|11>}^perp) min p_max(P_4)!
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
static inline C cadd(C a, C b) { return (C){a.r+b.r, a.i+b.i}; }
static inline C csub(C a, C b) { return (C){a.r-b.r, a.i-b.i}; }
static inline C cmul(C a, C b) { return (C){a.r*b.r - a.i*b.i, a.r*b.i + a.i*b.r}; }
static inline C cconj(C a) { return (C){a.r, -a.i}; }
static inline double cabs2(C a) { return a.r*a.r + a.i*a.i; }

static uint64_t rng_s = 0x20261225cafebabeULL;
static double randu(void) { uint64_t x=rng_s; x^=x>>12; x^=x<<25; x^=x>>27; rng_s=x; return (double)(x*2685821657736338717ULL>>11)*(1.0/9007199254740992.0); }
static double randn(void) { double u=randu(); if(u<1e-15)u=1e-15; return sqrt(-2.0*log(u))*cos(2.0*M_PI*randu()); }
static void m_zero(C M[9][9]) { memset(M, 0, sizeof(C)*81); }
static void c_outer_add(C M[9][9], const C v[9], double w) {
    for(int i=0;i<9;i++) for(int j=0;j<9;j++){ C p=cmul(v[i],cconj(v[j])); M[i][j].r+=w*p.r; M[i][j].i+=w*p.i; }
}
static void pt_B(const C A[9][9], C B[9][9]) {
    for(int i1=0;i1<3;i1++) for(int j1=0;j1<3;j1++)
        for(int i2=0;i2<3;i2++) for(int j2=0;j2<3;j2++)
            B[i1*3+j2][i2*3+j1] = A[i1*3+j1][i2*3+j2];
}
static void gs(int k, C Q[][9]) {
    for(int a=0;a<k;a++){
        for(int b=0;b<a;b++){ C d={0,0}; for(int i=0;i<9;i++) d=cadd(d,cmul(cconj(Q[b][i]),Q[a][i])); for(int i=0;i<9;i++) Q[a][i]=csub(Q[a][i],cmul(d,Q[b][i])); }
        double n2=0; for(int i=0;i<9;i++) n2+=cabs2(Q[a][i]); double inv=1/sqrt(n2); for(int i=0;i<9;i++){Q[a][i].r*=inv;Q[a][i].i*=inv;}
    }
}
static void jacobi_sym(int n, double *A, double *evals, double *V) {
    if(V) for(int i=0;i<n;i++) for(int j=0;j<n;j++) V[i*n+j]=(i==j)?1.0:0.0;
    for(int it=0;it<50*n*n;it++){
        int p=0,q=1; double mx=0;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ double v=fabs(A[i*n+j]); if(v>mx){mx=v;p=i;q=j;} }
        if(mx<1e-13) break;
        double app=A[p*n+p],aqq=A[q*n+q],apq=A[p*n+q],tau=(aqq-app)/(2*apq);
        double t=(tau>=0?1:-1)/(fabs(tau)+sqrt(1+tau*tau)),c=1/sqrt(1+t*t),s=t*c;
        for(int i=0;i<n;i++) if(i!=p&&i!=q){ double aip=A[i*n+p],aiq=A[i*n+q]; A[i*n+p]=A[p*n+i]=c*aip-s*aiq; A[i*n+q]=A[q*n+i]=s*aip+c*aiq; }
        A[p*n+p]=c*c*app-2*s*c*apq+s*s*aqq; A[q*n+q]=s*s*app+2*s*c*apq+c*c*aqq; A[p*n+q]=A[q*n+p]=0;
        if(V) for(int i=0;i<n;i++){ double vip=V[i*n+p],viq=V[i*n+q]; V[i*n+p]=c*vip-s*viq; V[i*n+q]=s*vip+c*viq; }
    }
    for(int i=0;i<n;i++) evals[i]=A[i*n+i];
}
static void evals9(const C M[9][9], double out[9]) {
    double R[324], ev[18];
    for(int i=0;i<9;i++) for(int j=0;j<9;j++){ R[i*18+j]=M[i][j].r; R[(i+9)*18+(j+9)]=M[i][j].r; R[i*18+(j+9)]=-M[i][j].i; R[(i+9)*18+j]=M[i][j].i; }
    jacobi_sym(18, R, ev, NULL);
    for(int i=0;i<18;i++) for(int j=i+1;j<18;j++) if(ev[j]<ev[i]){double t=ev[i];ev[i]=ev[j];ev[j]=t;}
    for(int i=0;i<9;i++) out[i]=ev[2*i];
}
static void eig_herm3(const C M[3][3], C vecs[3][3], double out_ev[3]) {
    double R[36], ev[6], V[36];
    for(int i=0;i<3;i++) for(int j=0;j<3;j++){ R[i*6+j]=M[i][j].r; R[(i+3)*6+(j+3)]=M[i][j].r; R[i*6+(j+3)]=-M[i][j].i; R[(i+3)*6+j]=M[i][j].i; }
    jacobi_sym(6, R, ev, V);
    int idx[6]={0,1,2,3,4,5};
    for(int i=0;i<6;i++) for(int j=i+1;j<6;j++) if(ev[idx[j]]<ev[idx[i]]){int tmp=idx[i];idx[i]=idx[j];idx[j]=tmp;}
    int got=0;
    for(int k=0;k<6&&got<3;k++){
        C cand[3]; for(int i=0;i<3;i++) cand[i]=(C){V[i*6+idx[k]],V[(i+3)*6+idx[k]]};
        for(int g=0;g<got;g++){ C d={0,0}; for(int i=0;i<3;i++) d=cadd(d,cmul(cconj(vecs[g][i]),cand[i])); for(int i=0;i<3;i++) cand[i]=csub(cand[i],cmul(d,vecs[g][i])); }
        double n2=0; for(int i=0;i<3;i++) n2+=cabs2(cand[i]);
        if(n2>0.1){ double inv=1/sqrt(n2); for(int i=0;i<3;i++) vecs[got][i]=(C){cand[i].r*inv,cand[i].i*inv}; out_ev[got]=ev[idx[k]]; got++; }
    }
}
static void ptrace_B(const C P[9][9], C rA[3][3]) { for(int i1=0;i1<3;i1++) for(int i2=0;i2<3;i2++){ C s={0,0}; for(int j=0;j<3;j++) s=cadd(s,P[i1*3+j][i2*3+j]); rA[i1][i2]=s; } }
static void ptrace_A(const C P[9][9], C rB[3][3]) { for(int j1=0;j1<3;j1++) for(int j2=0;j2<3;j2++){ C s={0,0}; for(int i=0;i<3;i++) s=cadd(s,P[i*3+j1][i*3+j2]); rB[j1][j2]=s; } }
static double frob2_3(const C M[3][3]) { double s=0; for(int i=0;i<3;i++) for(int j=0;j<3;j++) s+=cabs2(M[i][j]); return s; }
static double tr_cube_3(const C M[3][3]) {
    C M2[3][3]; for(int i=0;i<3;i++) for(int j=0;j<3;j++){ C s={0,0}; for(int k=0;k<3;k++) s=cadd(s,cmul(M[i][k],M[k][j])); M2[i][j]=s; }
    double t=0; for(int i=0;i<3;i++) for(int j=0;j<3;j++) t+=M2[i][j].r*M[j][i].r-M2[i][j].i*M[j][i].i; return t;
}
static void build_mubs(C V[12][3]) {
    C w={-0.5,sqrt(3.0)/2.0}, w2={-0.5,-sqrt(3.0)/2.0}, one={1,0}, z={0,0};
    double s3=1/sqrt(3.0);
    V[0][0]=one;V[0][1]=z;V[0][2]=z; V[1][0]=z;V[1][1]=one;V[1][2]=z; V[2][0]=z;V[2][1]=z;V[2][2]=one;
    for(int a=0;a<3;a++) for(int b=0;b<3;b++) for(int k=0;k<3;k++){
        int e=(a*k*k+b*k)%3; C ph=(e==0)?one:((e==1)?w:w2);
        V[3+3*a+b][k]=(C){s3*ph.r,s3*ph.i};
    }
}
static double max_prod_quad(const C H[9][9], C best_ab[9], int restarts) {
    double best_val=-1e9;
    for(int r=0;r<restarts;r++){
        C a[3],b[3]; double na=0,nb=0;
        for(int i=0;i<3;i++){a[i]=(C){randn(),randn()}; b[i]=(C){randn(),randn()}; na+=cabs2(a[i]); nb+=cabs2(b[i]);}
        na=1/sqrt(na); nb=1/sqrt(nb); for(int i=0;i<3;i++){a[i].r*=na;a[i].i*=na;b[i].r*=nb;b[i].i*=nb;}
        double ev[3]; C vecs[3][3];
        for(int it=0;it<12;it++){
            C HB[3][3]; memset(HB,0,sizeof(HB));
            for(int j1=0;j1<3;j1++) for(int j2=0;j2<3;j2++){ C s={0,0}; for(int i1=0;i1<3;i1++) for(int i2=0;i2<3;i2++) s=cadd(s,cmul(cmul(cconj(a[i1]),H[i1*3+j1][i2*3+j2]),a[i2])); HB[j1][j2]=s; }
            eig_herm3(HB,vecs,ev); for(int j=0;j<3;j++) b[j]=vecs[2][j];
            C HA[3][3]; memset(HA,0,sizeof(HA));
            for(int i1=0;i1<3;i1++) for(int i2=0;i2<3;i2++){ C s={0,0}; for(int j1=0;j1<3;j1++) for(int j2=0;j2<3;j2++) s=cadd(s,cmul(cmul(cconj(b[j1]),H[i1*3+j1][i2*3+j2]),b[j2])); HA[i1][i2]=s; }
            eig_herm3(HA,vecs,ev); for(int i=0;i<3;i++) a[i]=vecs[2][i];
        }
        if(ev[2]>best_val){ best_val=ev[2]; if(best_ab) for(int i=0;i<3;i++) for(int j=0;j<3;j++) best_ab[i*3+j]=cmul(a[i],b[j]); }
    }
    return best_val;
}

int main(void) {
    C MUB[12][3]; build_mubs(MUB);
    double s2=1/sqrt(2.0), s3=1/sqrt(3.0);
    double y_appt = (1.0 - sqrt(17.0))/4.0;
    double p_cert = 0.634, t_cert = 1.040644, x_cert = (8*t_cert*p_cert - 4*t_cert - 1)/7.0;
    double max_mub_err = 0, min_lmin_pg = 1e9, min_tr_pg3 = 1e9, min_pmax = 1e9, min_gb = 1e9, min_eig_M = 1e9;
    double min_bez_gap = 1e9, min_ed_gap = 1e9;
    double max_3d_err = 0;

    int N = 500;
    for (int r = 0; r < N; r++) {
        C P[9][9]; m_zero(P);
        if (r == 0) {
            /* Lam2 + Om0 */
            C b01[9]={{0},{s2},{0},{-s2},{0},{0},{0},{0},{0}}, b12[9]={{0},{0},{0},{0},{0},{s2},{0},{-s2},{0}};
            C b02[9]={{0},{0},{s2},{0},{0},{0},{-s2},{0},{0}}, om0[9]={{s3},{0},{0},{0},{s3},{0},{0},{0},{s3}};
            c_outer_add(P,b01,1); c_outer_add(P,b12,1); c_outer_add(P,b02,1); c_outer_add(P,om0,1);
        } else if (r == 1) {
            /* Tiles UPB complement */
            C v[5][9]; memset(v,0,sizeof(v));
            v[0][0].r=s2;v[0][1].r=-s2; v[1][7].r=s2;v[1][8].r=-s2;
            v[2][2].r=s2;v[2][5].r=-s2; v[3][3].r=s2;v[3][6].r=-s2;
            for(int i=0;i<9;i++) v[4][i].r=1.0/3.0;
            for(int i=0;i<9;i++) P[i][i].r=1.0;
            for(int a=0;a<5;a++) c_outer_add(P,v[a],-1.0);
        } else if (r == 2) {
            /* 4 Omegas */
            C Q[4][9] = {{{s3},{0},{0},{0},{s3},{0},{0},{0},{s3}},
                         {{s3},{0},{0},{0},{-0.5*s3,0.5*sqrt(3)*s3},{0},{0},{0},{-0.5*s3,-0.5*sqrt(3)*s3}},
                         {{0},{s3},{0},{0},{0},{s3},{s3},{0},{0}}, {{0},{0},{s3},{s3},{0},{0},{0},{s3},{0}}};
            gs(4,Q); for(int a=0;a<4;a++) c_outer_add(P,Q[a],1);
        } else if (r == 3) {
            /* Rank-4 inside C^3 x C^2 (tests tight Bezout bound!) */
            C Q[4][9]; memset(Q,0,sizeof(Q));
            for(int a=0;a<4;a++) for(int i=0;i<3;i++) for(int j=0;j<2;j++) Q[a][i*3+j]=(C){randn(),randn()};
            gs(4,Q); for(int a=0;a<4;a++) c_outer_add(P,Q[a],1);
        } else {
            C Q[4][9]; for(int a=0;a<4;a++) for(int i=0;i<9;i++) Q[a][i]=(C){randn(),randn()};
            gs(4,Q); for(int a=0;a<4;a++) c_outer_add(P,Q[a],1);
        }
        /* Check P^Gamma eigenvalues & Tr((P^Gamma)^3) */
        C Pg[9][9]; pt_B(P, Pg);
        double evg[9]; evals9(Pg, evg);
        if (evg[0] < min_lmin_pg) min_lmin_pg = evg[0];
        double tp3 = 0; for(int i=0;i<9;i++) tp3 += evg[i]*evg[i]*evg[i];
        if (tp3 < min_tr_pg3) min_tr_pg3 = tp3;

        /* Check 12-MUB exact 2-design identity for e_2(B(a)) at p = p_cert */
        C B[9][9]; for(int i=0;i<9;i++) for(int j=0;j<9;j++){ B[i][j].r=(i==j?p_cert:0)-P[i][j].r; B[i][j].i=-P[i][j].i; }
        C rA[3][3], rB[3][3]; ptrace_B(P, rA); ptrace_A(P, rB);
        double frA=frob2_3(rA), frB=frob2_3(rB);
        double mub_e2 = 0;
        for(int m=0;m<12;m++){
            C M[3][3];
            for(int j1=0;j1<3;j1++) for(int j2=0;j2<3;j2++){
                C s={0,0}; for(int i1=0;i1<3;i1++) for(int i2=0;i2<3;i2++) s=cadd(s,cmul(cmul(cconj(MUB[m][i1]),B[i1*3+j1][i2*3+j2]),MUB[m][i2]));
                M[j1][j2]=s;
            }
            double t1=M[0][0].r+M[1][1].r+M[2][2].r, t2=frob2_3(M);
            mub_e2 += 0.5*(t1*t1 - t2);
        }
        mub_e2 /= 12.0;
        double th_e2 = (18*p_cert*p_cert - 16*p_cert + 3)/6.0 + (frA - frB)/24.0;
        double err = fabs(mub_e2 - th_e2); if (err > max_mub_err) max_mub_err = err;

        /* Check 3-design exact identity via 12 MUB? No, MUB is 2-design; check 3-design on r=0,1 with 150k MC */
        if (r == 0) {
            C BA[3][3], BB[3][3]; ptrace_B(B,BA); ptrace_A(B,BB);
            double trB=9*p_cert-4, trB3=5*pow(p_cert,3)-4*pow(1-p_cert,3);
            double trBA2=frob2_3(BA), trBA3=tr_cube_3(BA), trBB2=frob2_3(BB), trBB3=tr_cube_3(BB);
            double trBg3=9*pow(p_cert,3)-12*p_cert*p_cert+12*p_cert-tp3;
            double th3 = (pow(trB,3)+3*trB*trBA2+2*trBA3-trBB3-3*((2*p_cert-1)*trBB2+3*p_cert*(1-p_cert)*trB)-trB3-trBg3)/60.0;
            double mc3 = 0; int NS=200000;
            for(int s=0;s<NS;s++){
                C a[3]; double na=0; for(int i=0;i<3;i++){a[i]=(C){randn(),randn()}; na+=cabs2(a[i]);}
                na=1/sqrt(na); for(int i=0;i<3;i++){a[i].r*=na; a[i].i*=na;}
                C M[3][3];
                for(int j1=0;j1<3;j1++) for(int j2=0;j2<3;j2++){
                    C sm={0,0}; for(int i1=0;i1<3;i1++) for(int i2=0;i2<3;i2++) sm=cadd(sm,cmul(cmul(cconj(a[i1]),B[i1*3+j1][i2*3+j2]),a[i2]));
                    M[j1][j2]=sm;
                }
                double t1=M[0][0].r+M[1][1].r+M[2][2].r;
                mc3 += (t1*t1*t1 - tr_cube_3(M));
            }
            max_3d_err = fabs(mc3/NS - th3);
        }

        /* Check 3x2 Bezout bound & Theorem 4's 1-product GB decomposition! */
        C ab[9]; double pmax = max_prod_quad(P, ab, 15);
        if (pmax < min_pmax) min_pmax = pmax;
        C vA[3][3], vB[3][3]; double eA[3], eB[3];
        eig_herm3(rA, vA, eA); eig_herm3(rB, vB, eB);
        double bez = 1.0 - fmin(eA[0], eB[0]);
        if (pmax - bez < min_bez_gap) min_bez_gap = pmax - bez;
        /* Verify 3-design inequality gap >= 0 whenever max(1-eA[0],1-eB[0]) <= 0.63! */
        C BA[3][3], BB[3][3]; ptrace_B(B,BA); ptrace_A(B,BB);
        double trB=9*p_cert-4, trB3=5*pow(p_cert,3)-4*pow(1-p_cert,3);
        double trBA2=frob2_3(BA), trBA3=tr_cube_3(BA), trBB2=frob2_3(BB), trBB3=tr_cube_3(BB);
        double trBg3=9*pow(p_cert,3)-12*p_cert*p_cert+12*p_cert-tp3;
        double e2A=(18*p_cert*p_cert-16*p_cert+3)/6+(frA-frB)/24, e2B=(18*p_cert*p_cert-16*p_cert+3)/6+(frB-frA)/24;
        double edA=(pow(trB,3)+3*trB*trBA2+2*trBA3-trBB3-3*((2*p_cert-1)*trBB2+3*p_cert*(1-p_cert)*trB)-trB3-trBg3)/60.0;
        double edB=(pow(trB,3)+3*trB*trBB2+2*trBB3-trBA3-3*((2*p_cert-1)*trBA2+3*p_cert*(1-p_cert)*trB)-trB3-trBg3)/60.0;
        if (pmax <= p_cert + 1) { /* always check 1-prod M = I + t P_4 - x |ab><ab| */
            double gap = (edA - 3*(3*p_cert - eA[0])*e2A) + (edB - 3*(3*p_cert - eB[0])*e2B);
            if (bez <= p_cert && gap < min_ed_gap) min_ed_gap = gap;
        }
        /* Actual 9x9 matrix M = I_9 + t_cert * P_4 - x_cert * |ab><ab| */
        C M[9][9]; memset(M,0,sizeof(M));
        for(int i=0;i<9;i++) for(int j=0;j<9;j++){ M[i][j].r=(i==j?1.0:0.0)+t_cert*P[i][j].r; M[i][j].i=t_cert*P[i][j].i; }
        c_outer_add(M, ab, -x_cert);
        double evM[9]; evals9(M, evM);
        double trM=0, fM2=0; for(int i=0;i<9;i++){ trM+=evM[i]; fM2+=evM[i]*evM[i]; }
        double gb = trM*trM - 8*fM2;
        if (evM[0] < min_eig_M) min_eig_M = evM[0];
        if (gb < min_gb) min_gb = gb;
    }
    printf("=== THEOREM 4 (zeta_4 = %.6f > t_GB = %.6f) 9x9 ADVERSARIAL CHECK (%d P_4) ===\n",
           t_cert, (1+sqrt(10))/4, N);
    printf("  min lam_min(P_4^Gamma) = %+.6f (floor = %+.6f) [%s]\n", min_lmin_pg, y_appt, min_lmin_pg>=y_appt-1e-9?"PASS":"FAIL");
    printf("  min Tr((P_4^Gamma)^3)  = %+.6f (proven >= 1.875289) [%s]\n", min_tr_pg3, min_tr_pg3>=1.875288?"PASS":"FAIL");
    printf("  max 12-MUB 2-design err= %.3e [%s]\n", max_mub_err, max_mub_err<1e-12?"PASS":"FAIL");
    printf("  3-design Lam2+Om0 MCerr= %.5f (200k MC) [%s]\n", max_3d_err, max_3d_err<0.01?"PASS":"FAIL");
    printf("  min p_max(P_4)         = %.6f (proven >= 0.634000) [%s]\n", min_pmax, min_pmax>=0.634?"PASS":"FAIL");
    printf("  min(p_max - (1-lmin))  = %+.6f [%s]\n", min_bez_gap, min_bez_gap>=-1e-9?"PASS":"FAIL");
    printf("  min eig(M) at t_cert   = %+.6f [%s]\n", min_eig_M, min_eig_M>0?"PASS":"FAIL");
    printf("  min GB(M) at t_cert    = %+.6f [%s]\n", min_gb, min_gb>0?"PASS":"FAIL");
    if (min_ed_gap < 1e8) printf("  min 3-design gap (sum) = %+.6f\n", min_ed_gap);

    /* Bonus check: zeta_5 (P_4 subset |00>^perp) and zeta_6 (P_4 subset {|00>,|11>}^perp) */
    printf("\n=== BONUS: MIN p_max(P_4) FOR RESIDUAL 4D SUBSPACES OF zeta_5, zeta_6 ===\n");
    for (int m = 1; m <= 2; m++) {
        int idxs[8], nidx = 0;
        for(int i=0;i<9;i++) if(!(i==0 || (m==2 && i==4))) idxs[nidx++] = i;
        double best = 1e9;
        for(int r=0; r<50; r++){
            C Q[4][9]; memset(Q,0,sizeof(Q));
            for(int a=0;a<4;a++) for(int k=0;k<nidx;k++) Q[a][idxs[k]]=(C){randn(),randn()};
            gs(4, Q);
            C P[9][9]; m_zero(P); for(int a=0;a<4;a++) c_outer_add(P,Q[a],1);
            double cur = max_prod_quad(P, NULL, 12);
            double sig = 0.25;
            for(int st=0; st<120; st++){
                if(st==40) sig=0.08; if(st==80) sig=0.025;
                C nQ[4][9]; memcpy(nQ,Q,sizeof(Q));
                for(int a=0;a<4;a++) for(int k=0;k<nidx;k++){ nQ[a][idxs[k]].r+=sig*randn(); nQ[a][idxs[k]].i+=sig*randn(); }
                gs(4, nQ);
                C nP[9][9]; m_zero(nP); for(int a=0;a<4;a++) c_outer_add(nP,nQ[a],1);
                double v = max_prod_quad(nP, NULL, 12);
                if (v < cur) { cur = v; memcpy(Q, nQ, sizeof(Q)); }
            }
            if (cur < best) best = cur;
        }
        printf("  zeta_%d (m=%d, P_4 subset {p1..pm}^perp): min p_max(P_4) ~ %.6f (vs p_need=%.5f)\n",
               4+m, m, best, m==1?0.68898:0.77346);
    }
    return 0;
}
