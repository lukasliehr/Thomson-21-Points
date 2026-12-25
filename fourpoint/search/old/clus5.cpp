// Cluster kernels with individual sizes (search only).  All state arrays are flat with offsets.
#include <vector>
#include <cmath>
#include <cstring>
#include <algorithm>
#include <omp.h>
extern "C" {
void dgemm_(const char*,const char*,const int*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dgemv_(const char*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dsyrk_(const char*,const char*,const int*,const int*,const double*,const double*,const int*,const double*,double*,const int*);
void dsyr2k_(const char*,const char*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dsymm_(const char*,const char*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dpotrf_(const char*,const int*,double*,const int*,int*);
void dtrsm_(const char*,const char*,const char*,const char*,const int*,const int*,const double*,const double*,const int*,double*,const int*);
void dtrmm_(const char*,const char*,const char*,const char*,const int*,const int*,const double*,const double*,const int*,double*,const int*);
void dsyevd_(const char*,const char*,const int*,double*,const int*,double*,double*,const int*,int*,const int*,int*);
}
typedef std::vector<double> Vd;typedef std::vector<int> Vi;
static const double one=1,zero=0;static const int i1=1;
static inline void mm(char ta,char tb,int m,int n,int k,double al,const double*A,int la,const double*B,int lb,double be,double*C,int lc){dgemm_(&ta,&tb,&m,&n,&k,&al,A,&la,B,&lb,&be,C,&lc);}
static inline void mv(char t,int m,int n,double al,const double*A,int la,const double*x,double be,double*y){dgemv_(&t,&m,&n,&al,A,&la,x,&i1,&be,y,&i1);}
static int eig(char job,int n,double*A,double*w,Vd&wk,Vi&iw){int info,lw=1+6*n+2*n*n,li=3+5*n;if((int)wk.size()<lw)wk.resize(lw);if((int)iw.size()<li)iw.resize(li);dsyevd_(&job,"L",&n,A,&n,w,wk.data(),&lw,iw.data(),&li,&info);return info;}
static void sy(int n,double*A){for(int j=0;j<n;j++)for(int i=0;i<j;i++){double a=.5*(A[i+(long)j*n]+A[j+(long)i*n]);A[i+(long)j*n]=A[j+(long)i*n]=a;}}
struct Dims{int nC;const int*N,*m,*nB,*b0;const int*nb;const long*so,*no,*mo,*vo;};  // sizes; block list starts; offsets of S-type, nodal, shared, eigenvalue arrays
static Dims U;static std::vector<std::pair<int,int>> blk;static std::vector<long> bo,bv,po;  // all (cluster, block), offset in S, in v ; phi offset
extern "C" {
void c5_dims(int nC,const int*N,const int*m,const int*nB,const int*b0,const int*nb,const long*so,const long*no,const long*mo,const long*vo){U={nC,N,m,nB,b0,nb,so,no,mo,vo};blk.clear();bo.clear();bv.clear();po.clear();
  for(int c=0;c<nC;c++){long o=so[c],v=vo[c],p=0;for(int b=0;b<nB[c];b++){int n=nb[b0[c]+b];blk.push_back({c,b});bo.push_back(o);bv.push_back(v);po.push_back(p);o+=(long)n*n;v+=n;p+=(long)N[c]*n;}}
}
void c5_forward(const double*const*Phi,const double*const*w,const double*x,double*S){
  #pragma omp parallel
  {Vd T;
   #pragma omp for schedule(dynamic,1)
   for(int q=0;q<(int)blk.size();q++){int c=blk[q].first,b=blk[q].second,n=U.nb[U.b0[c]+b],N=U.N[c];const double*ph=Phi[c]+po[q],*wb=w[c]+(long)b*N,*xc=x+U.no[c];double*s=S+bo[q];T.resize((size_t)N*n);
     for(int p=0;p<N;p++){double g=wb[p]*xc[p];for(int k=0;k<n;k++)T[k+(size_t)p*n]=ph[k+(size_t)p*n]*g;}mm('N','T',n,n,N,1,T.data(),n,ph,n,0,s,n);sy(n,s);}}
}
void c5_adjoint(const double*const*Phi,const double*const*w,const double*Z,double*g){
  #pragma omp parallel
  {Vd T;
   #pragma omp for schedule(dynamic,1)
   for(int c=0;c<U.nC;c++){int N=U.N[c];double*G=g+U.no[c];std::fill(G,G+N,0.);long o=U.so[c];const double*ph=Phi[c];for(int b=0;b<U.nB[c];b++){int n=U.nb[U.b0[c]+b];const double*wb=w[c]+(long)b*N;T.resize((size_t)N*n);mm('N','N',n,N,n,1,Z+o,n,ph,n,0,T.data(),n);
      for(int p=0;p<N;p++){double a=0;for(int k=0;k<n;k++)a+=T[k+(size_t)p*n]*ph[k+(size_t)p*n];G[p]+=wb[p]*a;}o+=(long)n*n;ph+=(long)N*n;}}}
}
int c5_scale(const double*S,const double*Z,double*C,double*Y,double*D,double*v,double*minv){int bad=0;double mn=1e300;
  #pragma omp parallel reduction(max:bad) reduction(min:mn)
  {Vd L,M,T,wk;Vi iw;
   #pragma omp for schedule(dynamic,1)
   for(int q=0;q<(int)blk.size();q++){int c=blk[q].first,n=U.nb[U.b0[c]+blk[q].second],info;long o=bo[q];double*vv=v+bv[q];L.assign(S+o,S+o+(long)n*n);dpotrf_("L",&n,L.data(),&n,&info);if(info){bad=std::max(bad,1);continue;}
     for(int j=0;j<n;j++)for(int k=0;k<j;k++)L[k+(long)j*n]=0;T.resize((long)n*n);M.resize((long)n*n);mm('N','N',n,n,n,1,Z+o,n,L.data(),n,0,T.data(),n);mm('T','N',n,n,n,1,L.data(),n,T.data(),n,0,M.data(),n);if(eig('V',n,M.data(),vv,wk,iw))bad=std::max(bad,2);
     for(int j=0;j<n;j++){mn=std::min(mn,vv[j]);if(!(vv[j]>0)){bad=std::max(bad,3);vv[j]=1e-300;}vv[j]=std::sqrt(vv[j]);}
     mm('N','N',n,n,n,1,L.data(),n,M.data(),n,0,C+o,n);std::copy(M.begin(),M.begin()+(long)n*n,Y+o);dtrsm_("L","L","T","N",&n,&n,&one,L.data(),&n,Y+o,&n);
     for(int j=0;j<n;j++)for(int k=0;k<n;k++)T[k+(long)j*n]=Y[o+k+(long)j*n]*std::sqrt(vv[j]);dsyrk_("L","N",&n,&n,&one,T.data(),&n,&zero,D+o,&n);for(int j=0;j<n;j++)for(int i=j+1;i<n;i++)D[o+j+(long)i*n]=D[o+i+(long)j*n];}}
  *minv=mn;return bad;}
void c5_nr(const double*D,const double*X,double*out){
  #pragma omp parallel
  {Vd T;
   #pragma omp for schedule(dynamic,1)
   for(int q=0;q<(int)blk.size();q++){int n=U.nb[U.b0[blk[q].first]+blk[q].second];long o=bo[q];T.resize((long)n*n);mm('N','N',n,n,n,1,D+o,n,X+o,n,0,T.data(),n);mm('N','N',n,n,n,1,T.data(),n,D+o,n,0,out+o,n);sy(n,out+o);}}
}
double c5_alpha(const double*C,const double*Y,const double*v,const double*dX,int prim){double am=-1;
  #pragma omp parallel reduction(min:am)
  {Vd T,M,w,wk;Vi iw;
   #pragma omp for schedule(dynamic,1)
   for(int q=0;q<(int)blk.size();q++){int n=U.nb[U.b0[blk[q].first]+blk[q].second];long o=bo[q];const double*vv=v+bv[q];T.resize((long)n*n);M.resize((long)n*n);w.resize(n);const double*A=prim?Y+o:C+o;mm('N','N',n,n,n,1,dX+o,n,A,n,0,T.data(),n);mm('T','N',n,n,n,1,A,n,T.data(),n,0,M.data(),n);
     if(!prim)for(int j=0;j<n;j++)for(int k=0;k<n;k++)M[k+(long)j*n]/=vv[j]*vv[k];eig('N',n,M.data(),w.data(),wk,iw);am=std::min(am,w[0]);}}
  return am;}
void c5_correct(const double*C,const double*Y,const double*v,const double*ds,const double*dz,double mu,double*out){
  #pragma omp parallel
  {Vd T,K,J,R;
   #pragma omp for schedule(dynamic,1)
   for(int q=0;q<(int)blk.size();q++){int n=U.nb[U.b0[blk[q].first]+blk[q].second];long o=bo[q],nn=(long)n*n;const double*vv=v+bv[q];T.resize(nn);K.resize(nn);J.resize(nn);R.resize(nn);mm('N','N',n,n,n,1,ds+o,n,Y+o,n,0,T.data(),n);mm('T','N',n,n,n,1,Y+o,n,T.data(),n,0,K.data(),n);mm('N','N',n,n,n,1,dz+o,n,C+o,n,0,T.data(),n);mm('T','N',n,n,n,1,C+o,n,T.data(),n,0,J.data(),n);
     for(int j=0;j<n;j++)for(int k=0;k<n;k++)J[k+(long)j*n]/=vv[k];mm('N','N',n,n,n,1,K.data(),n,J.data(),n,0,T.data(),n);
     for(int j=0;j<n;j++)for(int k=0;k<n;k++)R[k+(long)j*n]=-(T[k+(long)j*n]+T[j+(long)k*n])/(vv[k]+vv[j])*vv[k]*vv[j]+(j==k?mu:0.);
     mm('N','N',n,n,n,1,Y+o,n,R.data(),n,0,T.data(),n);mm('N','T',n,n,n,1,T.data(),n,Y+o,n,0,out+o,n);sy(n,out+o);}}
}
// elimination with the shared moments fixed, see cl_factor2 ; G offsets go
int c5_factor(const double*const*Phi,const double*const*w,const double*const*E,const double*const*C,const double*D,double reg,double*const*L,double*const*T,double*const*S){int bad=0;
  #pragma omp parallel reduction(max:bad)
  {Vd X,K,Lb,H,Q,W,HE;
   #pragma omp for schedule(dynamic,1)
   for(int c=0;c<U.nC;c++){int N=U.N[c],m=U.m[c],nv=N-m;long o=U.so[c];const double*ph=Phi[c];K.resize((size_t)N*N);H.assign((size_t)N*N,0.);Q.resize((size_t)m*nv);W.resize((size_t)m*nv);HE.resize((size_t)m*m);
     for(int b=0;b<U.nB[c];b++){int n=U.nb[U.b0[c]+b],info;const double*wb=w[c]+(long)b*N;Lb.assign(D+o,D+o+(long)n*n);dpotrf_("L",&n,Lb.data(),&n,&info);if(info)bad=std::max(bad,1);X.assign(ph,ph+(size_t)N*n);dtrmm_("L","L","T","N",&n,&N,&one,Lb.data(),&n,X.data(),&n);dsyrk_("L","T",&N,&n,&one,X.data(),&n,&zero,K.data(),&N);
       for(int q=0;q<N;q++){double wq=wb[q];double*h=H.data()+(size_t)q*N;const double*k=K.data()+(size_t)q*N;
         #pragma omp simd
         for(int p=q;p<N;p++)h[p]+=wq*wb[p]*k[p]*k[p];}
       o+=(long)n*n;ph+=(long)N*n;}
     dsymm_("L","L",&m,&nv,&one,H.data(),&N,C[c],&m,&zero,Q.data(),&m);for(int j=0;j<nv;j++)for(int i=0;i<m;i++)W[i+(size_t)j*m]=H[(m+j)+(size_t)i*N]+.5*Q[i+(size_t)j*m];
     double*l=L[c];for(int j=0;j<nv;j++)for(int i=j;i<nv;i++)l[i+(size_t)j*nv]=H[(m+i)+(size_t)(m+j)*N];dsyr2k_("L","T",&nv,&m,&one,C[c],&m,W.data(),&m,&one,l,&nv);
     for(int j=0;j<nv;j++)l[j+(size_t)j*nv]*=1+reg;int info;dpotrf_("L",&nv,l,&nv,&info);if(info)bad=std::max(bad,2);
     for(size_t i=0;i<Q.size();i++)W[i]+=.5*Q[i];double*t=T[c];mm('T','N',nv,m,m,1,W.data(),m,E[c],m,0,t,nv);dtrsm_("L","L","N","N",&nv,&m,&one,l,&nv,t,&nv);
     dsymm_("L","L",&m,&m,&one,H.data(),&N,E[c],&m,&zero,HE.data(),&m);double*s=S[c];mm('T','N',m,m,m,1,E[c],m,HE.data(),m,0,s,m);mm('T','N',m,m,nv,-1,t,nv,t,nv,1,s,m);sy(m,s);}}
  return bad;}
void c5_elim(const double*const*E,const double*const*C,double*const*L,double*const*T,const double*g,double*u,double*e){
  #pragma omp parallel for schedule(dynamic,1)
  for(int c=0;c<U.nC;c++){int N=U.N[c],m=U.m[c],nv=N-m;const double*q=g+U.no[c];double*a=u+U.no[c];std::copy(q+m,q+N,a);mv('T',m,nv,1,C[c],m,q,1,a);dtrsm_("L","L","N","N",&nv,&i1,&one,L[c],&nv,a,&nv);double*b=e+U.mo[c];mv('T',m,m,1,E[c],m,q,0,b);mv('T',nv,m,-1,T[c],nv,a,1,b);}}
void c5_back(const double*const*E,const double*const*C,double*const*L,double*const*T,const double*u,const double*dy,double*x){
  #pragma omp parallel for schedule(dynamic,1)
  for(int c=0;c<U.nC;c++){int N=U.N[c],m=U.m[c],nv=N-m;double*q=x+U.no[c],*a=q+m;const double*d=dy+U.mo[c];std::copy(u+U.no[c],u+U.no[c]+nv,a);mv('N',nv,m,-1,T[c],nv,d,1,a);dtrsm_("L","L","T","N",&nv,&i1,&one,L[c],&nv,a,&nv);mv('N',m,m,1,E[c],m,d,0,q);mv('N',m,nv,1,C[c],m,a,1,q);}}
// projections on the span of the shared moments: nu = (VV')^-1 V g , g -= V' nu ; or V x
void c5_canon(const double*const*V,const double*const*VVi,double*g,double*nu){
  #pragma omp parallel
  {Vd t;
   #pragma omp for schedule(dynamic,1)
   for(int c=0;c<U.nC;c++){int N=U.N[c],m=U.m[c];t.resize(m);mv('N',m,N,1,V[c],m,g+U.no[c],0,t.data());mv('N',m,m,1,VVi[c],m,t.data(),0,nu+U.mo[c]);mv('T',m,N,-1,V[c],m,nu+U.mo[c],1,g+U.no[c]);}}}
void c5_fix(const double*const*V,const double*const*VVi,const double*y,double*x){  // x += V'(VV')^-1 (y - V x)
  #pragma omp parallel
  {Vd t,s;
   #pragma omp for schedule(dynamic,1)
   for(int c=0;c<U.nC;c++){int N=U.N[c],m=U.m[c];t.assign(y+U.mo[c],y+U.mo[c]+m);s.resize(m);mv('N',m,N,-1,V[c],m,x+U.no[c],1,t.data());mv('N',m,m,1,VVi[c],m,t.data(),0,s.data());mv('T',m,N,1,V[c],m,s.data(),1,x+U.no[c]);}}}
void c5_scatter(const int*const*idx,const double*const*sc,double*const*M,long ng,double*G){
  #pragma omp parallel
  {int t=omp_get_thread_num(),T=omp_get_num_threads();for(int c=0;c<U.nC;c++){int m=U.m[c],ns=m-1;const int*id=idx[c];const double*s=sc[c];for(int i=0;i<ns;i++){int r=id[i];if(r%T!=t)continue;double*g=G+(long)r*ng;const double*a=M[c]+(long)(i+1)*m+1;for(int j=0;j<ns;j++)g[id[j]]+=a[j]*s[i]*s[j];}}}}
}
