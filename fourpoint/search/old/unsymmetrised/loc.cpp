// Local kernels of a reduced-feature interior point method for labelled three-point SDPs (search only, never part of a proof).
// Items = triples or pairs. Item i has a functional given by weights x on N points, x = W m, m = (1 | core | local) moments.
// Block b: S_b = Phi_b' diag(w_ib * x) Phi_b.  All matrices are stored full (symmetric), row major.
#include <vector>
#include <cmath>
#include <cstring>
#include <algorithm>
#include <omp.h>
extern "C" {
void dgemm_(const char*,const char*,const int*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dsyrk_(const char*,const char*,const int*,const int*,const double*,const double*,const int*,const double*,double*,const int*);
void dpotrf_(const char*,const int*,double*,const int*,int*);
void dtrsm_(const char*,const char*,const char*,const char*,const int*,const int*,const double*,const double*,const int*,double*,const int*);
void dsyevd_(const char*,const char*,const int*,double*,const int*,double*,double*,const int*,int*,const int*,int*);
}
typedef std::vector<double> V;
static const double one=1,zero=0,mone=-1;
// column-major helpers; C = A(mxk) B(kxn)
static inline void mm(char ta,char tb,int m,int n,int k,double al,const double*A,int la,const double*B,int lb,double be,double*C,int lc){dgemm_(&ta,&tb,&m,&n,&k,&al,A,&la,B,&lb,&be,C,&lc);}
static int eig(int n,double*A,double*w,V&wk,std::vector<int>&iw){int info,lw=1+6*n+2*n*n,li=3+5*n;if((int)wk.size()<lw)wk.resize(lw);if((int)iw.size()<li)iw.resize(li);dsyevd_("V","L",&n,A,&n,w,wk.data(),&lw,iw.data(),&li,&info);return info;}
static int eigv(int n,double*A,double*w,V&wk,std::vector<int>&iw){int info,lw=1+6*n+2*n*n,li=3+5*n;if((int)wk.size()<lw)wk.resize(lw);if((int)iw.size()<li)iw.resize(li);dsyevd_("N","L",&n,A,&n,w,wk.data(),&lw,iw.data(),&li,&info);return info;}
static void symm(int n,double*A){for(int j=0;j<n;j++)for(int i=j+1;i<n;i++)A[j+i*n]=A[i+j*n];}
extern "C" {
// NT scaling: C with C'ZC=v^2... ; outputs C, Y=C^{-T}, D=Y v Y', v
int loc_scale(int nI,int nB,const int*nb,const double*S,const double*Z,double*C,double*Y,double*D,double*v,double*minv){
  long bs=0,vs=0;for(int b=0;b<nB;b++){bs+=(long)nb[b]*nb[b];vs+=nb[b];}
  int bad=0;double mn=1e300;
  #pragma omp parallel reduction(max:bad) reduction(min:mn)
  {V L,M,T,wk;std::vector<int> iw;
   #pragma omp for schedule(dynamic,4)
   for(int i=0;i<nI;i++){long o=i*bs,q=i*vs;
    for(int b=0;b<nB;b++){int n=nb[b],info;L.assign(S+o,S+o+n*n);dpotrf_("L",&n,L.data(),&n,&info);if(info){bad=std::max(bad,1);o+=n*n;q+=n;continue;}
      for(int j=0;j<n;j++)for(int k=0;k<j;k++)L[k+j*n]=0;
      T.resize(n*n);M.resize(n*n);
      mm('N','N',n,n,n,1,Z+o,n,L.data(),n,0,T.data(),n);mm('T','N',n,n,n,1,L.data(),n,T.data(),n,0,M.data(),n);
      if(eig(n,M.data(),v+q,wk,iw))bad=std::max(bad,2);
      for(int j=0;j<n;j++){mn=std::min(mn,v[q+j]);if(!(v[q+j]>0)){bad=std::max(bad,3);v[q+j]=1e-300;}v[q+j]=std::sqrt(v[q+j]);}
      mm('N','N',n,n,n,1,L.data(),n,M.data(),n,0,C+o,n);
      std::copy(M.begin(),M.begin()+n*n,Y+o);dtrsm_("L","L","T","N",&n,&n,&one,L.data(),&n,Y+o,&n);
      for(int j=0;j<n;j++)for(int k=0;k<n;k++)T[k+j*n]=Y[o+k+j*n]*std::sqrt(v[q+j]);
      dsyrk_("L","N",&n,&n,&one,T.data(),&n,&zero,D+o,&n);symm(n,D+o);
      o+=n*n;q+=n;}}
  }
  *minv=mn;return bad;}
// S = blocks of the functional with point weights x (nI x N)
void loc_forward(int nI,int N,int nB,const int*nb,const double*Phi,const double*wt,int wstride,const double*x,double*S){
  long bs=0;for(int b=0;b<nB;b++)bs+=(long)nb[b]*nb[b];
  #pragma omp parallel
  {V T;
   #pragma omp for schedule(static)
   for(int i=0;i<nI;i++){long o=i*bs;const double*ph=Phi;for(int b=0;b<nB;b++){int n=nb[b];const double*w=wt+(long)i*wstride+(long)b*N;T.resize((size_t)N*n);
     // Phi stored row major N x n  == column major n x N
     for(int p=0;p<N;p++){double g=w[p]*x[(long)i*N+p];for(int k=0;k<n;k++)T[k+p*n]=ph[k+p*n]*g;}
     mm('N','T',n,n,N,1,T.data(),n,ph,n,0,S+o,n);
     for(int j=0;j<n;j++)for(int k=0;k<j;k++){double a=.5*(S[o+k+j*n]+S[o+j+k*n]);S[o+k+j*n]=S[o+j+k*n]=a;}
     o+=n*n;ph+=(long)N*n;}}
  }}
// adjoint: g_ip = sum_b w_ibp phi' Z_b phi
void loc_adjoint(int nI,int N,int nB,const int*nb,const double*Phi,const double*wt,int wstride,const double*Z,double*g){
  long bs=0;for(int b=0;b<nB;b++)bs+=(long)nb[b]*nb[b];
  #pragma omp parallel
  {V T;
   #pragma omp for schedule(static)
   for(int i=0;i<nI;i++){long o=i*bs;const double*ph=Phi;double*G=g+(long)i*N;std::fill(G,G+N,0.);
     for(int b=0;b<nB;b++){int n=nb[b];const double*w=wt+(long)i*wstride+(long)b*N;T.resize((size_t)N*n);mm('N','N',n,N,n,1,Z+o,n,ph,n,0,T.data(),n);
      for(int p=0;p<N;p++){double a=0;for(int k=0;k<n;k++)a+=T[k+p*n]*ph[k+p*n];G[p]+=w[p]*a;}
      o+=n*n;ph+=(long)N*n;}}
  }}
// out = D X D
void loc_nr(int nI,int nB,const int*nb,const double*D,const double*X,double*out){
  long bs=0;for(int b=0;b<nB;b++)bs+=(long)nb[b]*nb[b];
  #pragma omp parallel
  {V T;
   #pragma omp for schedule(static)
   for(int i=0;i<nI;i++){long o=i*bs;for(int b=0;b<nB;b++){int n=nb[b];T.resize(n*n);mm('N','N',n,n,n,1,D+o,n,X+o,n,0,T.data(),n);mm('N','N',n,n,n,1,T.data(),n,D+o,n,0,out+o,n);
     for(int j=0;j<n;j++)for(int k=0;k<j;k++){double a=.5*(out[o+k+j*n]+out[o+j+k*n]);out[o+k+j*n]=out[o+j+k*n]=a;}o+=n*n;}}
  }}
// smallest eigenvalue of Q dX Q' : prim -> Q=Y', dual -> Q=diag(1/v)C'
double loc_alpha(int nI,int nB,const int*nb,const double*C,const double*Y,const double*v,const double*dX,int prim){
  long bs=0,vs=0;for(int b=0;b<nB;b++){bs+=(long)nb[b]*nb[b];vs+=nb[b];}double am=-1;
  #pragma omp parallel reduction(min:am)
  {V T,M,w,wk;std::vector<int> iw;
   #pragma omp for schedule(dynamic,4)
   for(int i=0;i<nI;i++){long o=i*bs,q=i*vs;for(int b=0;b<nB;b++){int n=nb[b];T.resize(n*n);M.resize(n*n);w.resize(n);const double*A=prim?Y+o:C+o;
     mm('N','N',n,n,n,1,dX+o,n,A,n,0,T.data(),n);mm('T','N',n,n,n,1,A,n,T.data(),n,0,M.data(),n);
     if(!prim)for(int j=0;j<n;j++)for(int k=0;k<n;k++)M[k+j*n]/=v[q+j]*v[q+k];
     eigv(n,M.data(),w.data(),wk,iw);am=std::min(am,w[0]);o+=n*n;q+=n;}}
  }
  return am;}
void loc_correct(int nI,int nB,const int*nb,const double*C,const double*Y,const double*v,const double*ds,const double*dz,double mu,double*out){
  long bs=0,vs=0;for(int b=0;b<nB;b++){bs+=(long)nb[b]*nb[b];vs+=nb[b];}
  #pragma omp parallel
  {V T,K,J,R;
   #pragma omp for schedule(dynamic,4)
   for(int i=0;i<nI;i++){long o=i*bs,q=i*vs;for(int b=0;b<nB;b++){int n=nb[b];T.resize(n*n);K.resize(n*n);J.resize(n*n);R.resize(n*n);
     mm('N','N',n,n,n,1,ds+o,n,Y+o,n,0,T.data(),n);mm('T','N',n,n,n,1,Y+o,n,T.data(),n,0,K.data(),n);
     mm('N','N',n,n,n,1,dz+o,n,C+o,n,0,T.data(),n);mm('T','N',n,n,n,1,C+o,n,T.data(),n,0,J.data(),n);
     // T = K * (J / v_row)   (J/v[:,None]) : row scaling
     for(int j=0;j<n;j++)for(int k=0;k<n;k++)J[k+j*n]/=v[q+k];
     mm('N','N',n,n,n,1,K.data(),n,J.data(),n,0,T.data(),n);
     for(int j=0;j<n;j++)for(int k=0;k<n;k++)R[k+j*n]=-(T[k+j*n]+T[j+k*n])/(v[q+k]+v[q+j]);
     // out = Z R Z' + mu Y Y', Z = Y diag(v)
     for(int j=0;j<n;j++)for(int k=0;k<n;k++)R[k+j*n]=R[k+j*n]*v[q+k]*v[q+j]+(j==k?mu:0.);
     mm('N','N',n,n,n,1,Y+o,n,R.data(),n,0,T.data(),n);mm('N','T',n,n,n,1,T.data(),n,Y+o,n,0,out+o,n);
     for(int j=0;j<n;j++)for(int k=0;k<j;k++){double a=.5*(out[o+k+j*n]+out[o+j+k*n]);out[o+k+j*n]=out[o+j+k*n]=a;}
     o+=n*n;q+=n;}}
  }}
// Hessian in moment coordinates, elimination of local moments.
// W: (nW x N x N) row major [points][moments], nW = 1 or nI ; Fq: nI x nf x nl row major (functional, local moment)
// outputs: Hcc nI x nc x nc (Schur complement), L nI x nl x nl (col major lower), B nI x (nc+nf) x nl row major (= each row L^{-1} rhs), CT nI x nf x nf, Rc nI x nf x nc (minus B B')
int loc_asm(int nI,int N,int nB,const int*nb,const double*Phi,const double*wt,int wstride,const double*W,int nW,int nc,int nl,int nf,const double*Fq,const double*D,double reg,
            double*Hcc,double*Lo,double*Bo,double*CT,double*Rc){
  long bs=0;for(int b=0;b<nB;b++)bs+=(long)nb[b]*nb[b];int bad=0;int M=nc+nl;
  #pragma omp parallel reduction(max:bad)
  {V X,K((size_t)N*N),H((size_t)N*N),T((size_t)N*N),Hm((size_t)M*M),Lb,Q;
   #pragma omp for schedule(dynamic,2)
   for(int i=0;i<nI;i++){long o=i*bs;const double*ph=Phi;std::fill(H.begin(),H.end(),0.);
     for(int b=0;b<nB;b++){int n=nb[b],info;const double*w=wt+(long)i*wstride+(long)b*N;
       Lb.assign(D+o,D+o+n*n);dpotrf_("L",&n,Lb.data(),&n,&info);if(info)bad=std::max(bad,1);
       for(int j=0;j<n;j++)for(int k=0;k<j;k++)Lb[k+j*n]=0;
       X.resize((size_t)N*n); mm('T','N',n,N,n,1,Lb.data(),n,ph,n,0,X.data(),n);          // n x N
       dsyrk_("L","T",&N,&n,&one,X.data(),&n,&zero,K.data(),&N);
       for(int q=0;q<N;q++){double wq=w[q];double*h=H.data()+(size_t)q*N;const double*k=K.data()+(size_t)q*N;for(int p=q;p<N;p++)h[p]+=wq*w[p]*k[p]*k[p];}
       o+=n*n;ph+=(long)N*n;}
     symm(N,H.data());
     // Hm = W1' H W1, W1 = columns 1.. of W ; W row major [p][m] = col major (N x N) transposed: element (m,p)
     const double*Wi=W+(nW>1?(long)i*N*N:0);
     // T(M x N) = W1' H : W1' is col-major with leading N, rows m offset 1
     mm('N','N',M,N,N,1,Wi+1,N,H.data(),N,0,T.data(),M);
     mm('N','T',M,M,N,1,T.data(),M,Wi+1,N,0,Hm.data(),M);
     double*L=Lo+(long)i*nl*nl;
     for(int j=0;j<nl;j++)for(int k=0;k<nl;k++)L[k+j*nl]=.5*(Hm[(nc+k)+(size_t)(nc+j)*M]+Hm[(nc+j)+(size_t)(nc+k)*M]);
     for(int j=0;j<nl;j++)L[j+j*nl]*=1+reg;
     int info;dpotrf_("L",&nl,L,&nl,&info);if(info)bad=std::max(bad,2);
     int nr=nc+nf;double*Bi=Bo+(long)i*nr*nl;                                            // col-major nl x nr
     for(int j=0;j<nc;j++)for(int k=0;k<nl;k++)Bi[k+j*nl]=.5*(Hm[(nc+k)+(size_t)j*M]+Hm[j+(size_t)(nc+k)*M]);
     if(nf)std::memcpy(Bi+(long)nc*nl,Fq+(long)i*nf*nl,sizeof(double)*nf*nl);
     dtrsm_("L","L","N","N",&nl,&nr,&one,L,&nl,Bi,&nl);
     double*Hc=Hcc+(long)i*nc*nc;
     for(int j=0;j<nc;j++)for(int k=0;k<nc;k++)Hc[k+j*nc]=.5*(Hm[k+(size_t)j*M]+Hm[j+(size_t)k*M]);
     mm('T','N',nc,nc,nl,-1,Bi,nl,Bi,nl,1,Hc,nc);
     if(nf){double*Ci=CT+(long)i*nf*nf;dsyrk_("L","T",&nf,&nl,&one,Bi+(long)nc*nl,&nl,&zero,Ci,&nf);symm(nf,Ci);
       mm('T','N',nc,nf,nl,-1,Bi,nl,Bi+(long)nc*nl,nl,0,Rc+(long)i*nf*nc,nc);}
   }}
  return bad;}
// forward/backward substitution with the stored factors: r (nI x nl) in place;  mode 0: L^{-1} r, mode 1: L^{-T} r
void loc_sub(int nI,int nl,const double*L,double*r,int mode){
  #pragma omp parallel for schedule(static)
  for(int i=0;i<nI;i++){int o1=1;dtrsm_("L","L",mode?"T":"N","N",&nl,&o1,&one,L+(long)i*nl*nl,&nl,r+(long)i*nl,&nl);}}
// Aggregation over roots.  Root r has blocks k=0..nk-1 with rank rk[r*nk+k]; row offset ro[r*nk+k] (svec), total rows m.
// ex: for item T and local root position q (0..2): E_{T,q,k} is (rows_k x func_k) row major at Eo + eo[T*3*nk+q*nk+k]; functional offset fo[q*nk+k], count fk[k].
// Cyy (m x m) lower-by-root-pair filled for root(i)>=root(j) blocks, both triangles written afterwards by caller.
void agg_C(int nT,int nk,const int*roots,const int*rows,const long*ro,long m,const int*fk,const int*fo,int nf,const double*E,const long*eo,const double*CT,double*Cyy){
  // list items per root pair
  int nR=0;for(int i=0;i<3*nT;i++)nR=std::max(nR,roots[i]+1);
  std::vector<std::vector<int>> lst(nR*nR);
  for(int t=0;t<nT;t++)for(int a=0;a<3;a++)for(int b=0;b<3;b++){int i=roots[3*t+a],j=roots[3*t+b];if(i>=j)lst[i*nR+j].push_back(t*9+a*3+b);}
  std::vector<int> job;for(int i=0;i<nR*nR;i++)if(!lst[i].empty())job.push_back(i);
  std::sort(job.begin(),job.end(),[&](int a,int b){return lst[a].size()>lst[b].size();});
  #pragma omp parallel
  {V X,F;
   #pragma omp for schedule(dynamic,1)
   for(int z=0;z<(int)job.size();z++){int i=job[z]/nR,j=job[z]%nR;
     long R0=ro[i*nk],C0=ro[j*nk];int nr=0,ncol=0;for(int k=0;k<nk;k++){nr+=rows[i*nk+k];ncol+=rows[j*nk+k];}
     int nfk=nf/3;
     F.assign((size_t)nr*ncol,0.);X.resize((size_t)nr*nfk);
     for(int code:lst[job[z]]){int t=code/9,a=(code/3)%3,b=code%3;const double*c=CT+(long)t*nf*nf;
       // X(nr x nfk) = E_a * C[fa, fb]
       int fb0=fo[b*nk];
       for(int k=0;k<nk;k++){int rk=rows[i*nk+k];if(!rk||!fk[k])continue;const double*Ea=E+eo[(long)t*3*nk+a*nk+k];
         // Ea row major rk x fk -> col-major fk x rk ; X col-major nr x nfk
         mm('T','N',rk,nfk,fk[k],1,Ea,fk[k],c+fo[a*nk+k]+(long)fb0*nf,nf,0,X.data()+(ro[i*nk+k]-R0),nr);}
       for(int k=0;k<nk;k++){int ck=rows[j*nk+k];if(!ck||!fk[k])continue;const double*Eb=E+eo[(long)t*3*nk+b*nk+k];
         mm('N','N',nr,ck,fk[k],1,X.data()+(size_t)nr*(fo[b*nk+k]-fb0),nr,Eb,fk[k],1,F.data()+(size_t)nr*(ro[j*nk+k]-C0),nr);}
     }
     for(int q=0;q<ncol;q++)for(int p=0;p<nr;p++){Cyy[(R0+p)*m+C0+q]+=F[p+(size_t)q*nr];}
     if(i!=j)for(int q=0;q<ncol;q++)for(int p=0;p<nr;p++){Cyy[(C0+q)*m+R0+p]+=F[p+(size_t)q*nr];}
   }}
}
// y-rows of item functionals: out (m) += E_T * u_T  ;  adj: u_T = E_T' y
void agg_fwd(int nT,int nk,const int*roots,const int*rows,const long*ro,long m,const int*fk,const int*fo,int nf,const double*E,const long*eo,const double*u,double*out,int nrhs){
  // u: nT x nf x nrhs , out: m x nrhs
  int nR=0;for(int i=0;i<3*nT;i++)nR=std::max(nR,roots[i]+1);
  std::vector<std::vector<int>> lst(nR);for(int i=0;i<3*nT;i++)lst[roots[i]].push_back(i);
  #pragma omp parallel for schedule(dynamic,1)
  for(int r=0;r<nR;r++)for(int code:lst[r]){int t=code/3,a=code%3;for(int k=0;k<nk;k++){int rk=rows[r*nk+k];if(!rk||!fk[k])continue;
     mm('N','N',nrhs,rk,fk[k],1,u+((long)t*nf+fo[a*nk+k])*nrhs,nrhs,E+eo[(long)t*3*nk+a*nk+k],fk[k],1,out+ro[r*nk+k]*nrhs,nrhs);}}
}
void agg_adj(int nT,int nk,const int*roots,const int*rows,const long*ro,long m,const int*fk,const int*fo,int nf,const double*E,const long*eo,const double*y,double*u){
  #pragma omp parallel for schedule(static)
  for(int t=0;t<nT;t++)for(int a=0;a<3;a++){int r=roots[3*t+a];for(int k=0;k<nk;k++){int rk=rows[r*nk+k];if(!fk[k])continue;double*uu=u+(long)t*nf+fo[a*nk+k];if(!rk){continue;}
     const double*e=E+eo[(long)t*3*nk+a*nk+k];const double*yy=y+ro[r*nk+k];for(int f=0;f<fk[k];f++){double s=0;for(int p=0;p<rk;p++)s+=e[p*fk[k]+f]*yy[p];uu[f]+=s;}}}
}
// Rp (m x npair*D) += E_T * Rc_T scattered on the three pairs of the item (pid) ; Rc_T: nf x (3D)
void agg_P(int nT,int nk,const int*roots,const int*rows,const long*ro,long m,const int*fk,const int*fo,int nf,const double*E,const long*eo,const double*Rc,int Dg,const int*pid,long np,double*Rp){
  int nR=0;for(int i=0;i<3*nT;i++)nR=std::max(nR,roots[i]+1);
  std::vector<std::vector<int>> lst(nR);for(int i=0;i<3*nT;i++)lst[roots[i]].push_back(i);
  #pragma omp parallel
  {V X;
   #pragma omp for schedule(dynamic,1)
   for(int r=0;r<nR;r++)for(int code:lst[r]){int t=code/3,a=code%3,nc=3*Dg;for(int k=0;k<nk;k++){int rk=rows[r*nk+k];if(!rk||!fk[k])continue;X.resize((size_t)nc*rk);
     mm('N','N',nc,rk,fk[k],1,Rc+((long)t*nf+fo[a*nk+k])*nc,nc,E+eo[(long)t*3*nk+a*nk+k],fk[k],0,X.data(),nc);
     for(int p=0;p<rk;p++){double*R=Rp+(ro[r*nk+k]+p)*np;for(int e=0;e<3;e++){double*Q=R+(long)pid[3*t+e]*Dg;const double*x=X.data()+(size_t)p*nc+e*Dg;for(int d=0;d<Dg;d++)Q[d]+=x[d];}}}}
  }}
void set_threads(int n){omp_set_num_threads(n);}
}
