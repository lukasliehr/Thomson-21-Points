// Cluster systems: independent pieces (each with its own Hessian) tied together and to the core by linear matching constraints
//   sum_s R_s u_s + Rc y = 0.   Search only.
#include <vector>
#include <cmath>
#include <algorithm>
#include <omp.h>
extern "C" {
void dgeqrf_(const int*,const int*,double*,const int*,double*,double*,const int*,int*);
void dpotrf_(const char*,const int*,double*,const int*,int*);
void dtrsm_(const char*,const char*,const char*,const char*,const int*,const int*,const double*,const double*,const int*,double*,const int*);
void dsyrk_(const char*,const char*,const int*,const int*,const double*,const double*,const int*,const double*,double*,const int*);
void dgemm_(const char*,const char*,const int*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dgemv_(const char*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
}
typedef std::vector<double> Vd;static const double one=1,zero=0,mone=-1;static const int i1=1;
struct Piece{int w;const double*H;long hoff;int m;const int*rows,*rp,*rk;const double*R;Vd d,Y,U;long uoff;};       // R: m x w, by columns: entries R[rp[i]..rp[i+1]) in rows rk (rows = constraint indices)
struct Clu{int me,p;const int*ci;const double*Rc;int p0,p1;Vd L,W;long goff;};                                 // Rc: me x p column major
struct Sys{std::vector<Piece>P;std::vector<Clu>C;long ng;int nth;};
extern "C" {
void* cs_new(int nc,const int*me,const int*p,const int*const*ci,const double*const*Rc,const int*pstart,const int*w,const long*hoff,const int*m,const int*const*rows,const int*const*rp,const int*const*rk,const double*const*R,const long*uoff,const long*goff,long ng,int nth){
  Sys*S=new Sys();S->ng=ng;S->nth=nth;S->C.resize(nc);int np=pstart[nc];S->P.resize(np);for(int c=0;c<nc;c++){Clu&C=S->C[c];C.me=me[c];C.p=p[c];C.ci=ci[c];C.Rc=Rc[c];C.p0=pstart[c];C.p1=pstart[c+1];C.goff=goff[c];}
  for(int q=0;q<np;q++){Piece&P=S->P[q];P.w=w[q];P.hoff=hoff[q];P.m=m[q];P.rows=rows[q];P.rp=rp[q];P.rk=rk[q];P.R=R[q];P.uoff=uoff[q];}return S;}
// big holds the piece Hessians (row-major lower triangle)
int cs_factor(void*v,double*big,double eps){Sys&S=*(Sys*)v;int bad=0;
  #pragma omp parallel for schedule(dynamic,1) num_threads(S.nth) reduction(max:bad)
  for(int q=0;q<(int)S.P.size();q++){Piece&P=S.P[q];int w=P.w,m=P.m,info;double*H=big+P.hoff;P.d.resize(w);for(int i=0;i<w;i++){double&x=H[(long)i*w+i];x+=eps*std::max(x,1e-16);P.d[i]=1/std::sqrt(std::max(x,1e-22));}
    for(int i=0;i<w;i++)for(int j=0;j<=i;j++)H[(long)i*w+j]*=P.d[i]*P.d[j];dpotrf_("U",&w,H,&w,&info);if(info){bad=std::max(bad,q+1);continue;}
    P.H=H;P.Y.assign((long)m*w,0.);for(int i=0;i<w;i++)for(int e=P.rp[i];e<P.rp[i+1];e++)P.Y[P.rk[e]+(long)i*m]=P.R[e]*P.d[i];dtrsm_("R","U","N","N",&m,&w,&one,H,&w,P.Y.data(),&m);}
  if(bad)return bad;
  #pragma omp parallel for schedule(dynamic,1) num_threads(S.nth) reduction(max:bad)
  for(int c=0;c<(int)S.C.size();c++){Clu&C=S.C[c];int me=C.me,p=C.p,info;C.L.assign((long)me*me,0.);
    // S = Z'Z with Z = (R H^-1/2)' stacked over the pieces.  A QR factorisation of Z avoids squaring its condition number.
    int rows=0;for(int q=C.p0;q<C.p1;q++)rows+=S.P[q].w;Vd Z((long)rows*me,0.),dd(me),tau(me);int off=0;for(int q=C.p0;q<C.p1;q++){Piece&P=S.P[q];for(int k=0;k<P.m;k++){double*z=Z.data()+(long)P.rows[k]*rows+off;for(int i=0;i<P.w;i++)z[i]=P.Y[k+(long)i*P.m];}off+=P.w;}
    for(int k=0;k<me;k++){double*z=Z.data()+(long)k*rows,a=0;for(int i=0;i<rows;i++)a+=z[i]*z[i];dd[k]=std::sqrt(a);for(int i=0;i<rows;i++)z[i]/=dd[k];}
    int lw=64*me;Vd wk(lw);dgeqrf_(&rows,&me,Z.data(),&rows,tau.data(),wk.data(),&lw,&info);if(info){bad=std::max(bad,100000+c);continue;}
    for(int a=0;a<me;a++)for(int b=0;b<=a;b++)C.L[a+(long)b*me]=dd[a]*Z[b+(long)a*rows];       // L = D R'
    for(int k=0;k<me;k++){double x=C.L[k+(long)k*me];if(!(std::fabs(x)>1e-300))bad=std::max(bad,100000+c);if(x<0)for(int a=k;a<me;a++)C.L[a+(long)k*me]=-C.L[a+(long)k*me];}
    C.W.assign(C.Rc,C.Rc+(long)me*p);dtrsm_("L","L","N","N",&me,&p,&one,C.L.data(),&me,C.W.data(),&me);}
  return bad;}
// add W'W to the lower triangle of the core matrix (row major)
void cs_scatter(void*v,double*G){Sys&S=*(Sys*)v;std::vector<Vd>Q(S.C.size());
  #pragma omp parallel for schedule(dynamic,1) num_threads(S.nth)
  for(int c=0;c<(int)S.C.size();c++){Clu&C=S.C[c];int p=C.p,me=C.me;Q[c].assign((long)p*p,0.);dsyrk_("U","T",&p,&me,&one,C.W.data(),&me,&zero,Q[c].data(),&p);}
  #pragma omp parallel num_threads(S.nth)
  {int t=omp_get_thread_num(),T=omp_get_num_threads();for(size_t c=0;c<S.C.size();c++){Clu&C=S.C[c];int p=C.p;for(int a=0;a<p;a++)for(int b=0;b<=a;b++){int r=C.ci[a],s=C.ci[b];if(r<s)std::swap(r,s);if(r%T!=t)continue;double x=Q[c][b+(long)a*p];G[(long)r*S.ng+s]+=x*((a!=b&&r==s)?2.:1.);}}}}
// forward: u: piece right-hand sides (in place -> a), core rhs += -Rc' S^-1 b ; g keeps L^-1 b
void cs_fwd(void*v,double*u,double*g,double*yc){Sys&S=*(Sys*)v;std::vector<Vd>acc(S.nth);
  #pragma omp parallel num_threads(S.nth)
  {Vd&A=acc[omp_get_thread_num()];A.assign(S.ng,0.);Vd t;
   #pragma omp for schedule(dynamic,1)
   for(int c=0;c<(int)S.C.size();c++){Clu&C=S.C[c];int me=C.me,p=C.p;double*gg=g+C.goff;std::fill(gg,gg+me,0.);for(int q=C.p0;q<C.p1;q++){Piece&P=S.P[q];int w=P.w,m=P.m;double*x=u+P.uoff;for(int i=0;i<w;i++)x[i]*=P.d[i];dtrsm_("L","U","T","N",&w,&i1,&one,P.H,&w,x,&w);t.resize(m);dgemv_("N",&m,&w,&one,P.Y.data(),&m,x,&i1,&zero,t.data(),&i1);for(int k=0;k<m;k++)gg[P.rows[k]]+=t[k];}
     dtrsm_("L","L","N","N",&me,&i1,&one,C.L.data(),&me,gg,&me);t.resize(p);dgemv_("T",&me,&p,&mone,C.W.data(),&me,gg,&i1,&zero,t.data(),&i1);for(int a=0;a<p;a++)A[C.ci[a]]+=t[a];}}
  for(auto&A:acc)if(!A.empty())for(long i=0;i<S.ng;i++)yc[i]+=A[i];}
void cs_back(void*v,double*u,double*g,const double*xc){Sys&S=*(Sys*)v;
  #pragma omp parallel num_threads(S.nth)
  {Vd t,s;
   #pragma omp for schedule(dynamic,1)
   for(int c=0;c<(int)S.C.size();c++){Clu&C=S.C[c];int me=C.me,p=C.p;double*q_=g+C.goff;t.resize(p);for(int a=0;a<p;a++)t[a]=xc[C.ci[a]];dgemv_("N",&me,&p,&one,C.W.data(),&me,t.data(),&i1,&one,q_,&i1);dtrsm_("L","L","T","N",&me,&i1,&one,C.L.data(),&me,q_,&me);
     for(int q=C.p0;q<C.p1;q++){Piece&P=S.P[q];int w=P.w,m=P.m;double*x=u+P.uoff;s.resize(m);for(int k=0;k<m;k++)s[k]=q_[P.rows[k]];dgemv_("T",&m,&w,&mone,P.Y.data(),&m,s.data(),&i1,&one,x,&i1);dtrsm_("L","U","N","N",&w,&i1,&one,P.H,&w,x,&w);for(int i=0;i<w;i++)x[i]*=P.d[i];}}}}
}
