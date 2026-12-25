// Over-relaxed ADMM for the complete (all rooted features, no symmetry) labelled three-point SDP. Search only.
#include <vector>
#include <cmath>
#include <cstring>
#include <algorithm>
#include <omp.h>
extern "C" {
void dgemm_(const char*,const char*,const int*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dgemv_(const char*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dsyrk_(const char*,const char*,const int*,const int*,const double*,const double*,const int*,const double*,double*,const int*);
void dpotrf_(const char*,const int*,double*,const int*,int*);
void dpotri_(const char*,const int*,double*,const int*,int*);
void dtrsm_(const char*,const char*,const char*,const char*,const int*,const int*,const double*,const double*,const int*,double*,const int*);
void dsyevd_(const char*,const char*,const int*,double*,const int*,double*,double*,const int*,int*,const int*,int*);
}
typedef std::vector<double> V;
static const double one=1,zero=0; static const int i1=1;
static inline void mm(char ta,char tb,int m,int n,int k,double al,const double*A,int la,const double*B,int lb,double be,double*C,int lc){dgemm_(&ta,&tb,&m,&n,&k,&al,A,&la,B,&lb,&be,C,&lc);}
static inline void mv(char t,int m,int n,double al,const double*A,int la,const double*x,double be,double*y){dgemv_(&t,&m,&n,&al,A,&la,x,&i1,&be,y,&i1);}
struct Work{V w,wk,Q,T;std::vector<int> iw;};
// G (sym, n x n) -> S=G_+ and Vv=(-G)_+ ; returns
static void split(int n,const double*G,double*S,double*Vv,Work&k){
  // cheap test: positive definite -> S=G, V=0
  int info;k.Q.assign(G,G+n*n);dpotrf_("L",&n,k.Q.data(),&n,&info);if(!info){std::copy(G,G+n*n,S);std::fill(Vv,Vv+n*n,0.);return;}
  k.Q.assign(G,G+n*n);k.w.resize(n);int lw=1+6*n+2*n*n,li=3+5*n;if((int)k.wk.size()<lw)k.wk.resize(lw);if((int)k.iw.size()<li)k.iw.resize(li);
  dsyevd_("V","L",&n,k.Q.data(),&n,k.w.data(),k.wk.data(),&lw,k.iw.data(),&li,&info);
  int neg=0;while(neg<n&&k.w[neg]<0)neg++;
  // build the smaller part explicitly
  k.T.resize(n*n);
  if(neg<=n-neg){for(int j=0;j<neg;j++)for(int i=0;i<n;i++)k.T[i+j*n]=k.Q[i+j*n]*std::sqrt(-k.w[j]);
    if(neg)dsyrk_("L","N",&n,&neg,&one,k.T.data(),&n,&zero,Vv,&n);else std::fill(Vv,Vv+n*n,0.);
    for(int j=0;j<n;j++)for(int i=j;i<n;i++){Vv[j+i*n]=Vv[i+j*n];}
    for(int i=0;i<n*n;i++)S[i]=G[i]+Vv[i];}
  else{int p=n-neg;for(int j=0;j<p;j++)for(int i=0;i<n;i++)k.T[i+j*n]=k.Q[i+(neg+j)*n]*std::sqrt(k.w[neg+j]);
    if(p)dsyrk_("L","N",&n,&p,&one,k.T.data(),&n,&zero,S,&n);else std::fill(S,S+n*n,0.);
    for(int j=0;j<n;j++)for(int i=j;i<n;i++){S[j+i*n]=S[i+j*n];}
    for(int i=0;i<n*n;i++)Vv[i]=S[i]-G[i];}
}
struct Prob{
  int nT,N,nB,nP,D,N1,nf,nk,nl,nl1,npt;const int*nb;const double*Phi,*wt,*W,*F;const int*TRI,*PID;const int*nn;const int*fo;   // fo[q*nk+k]
  const double*Phi1,*wt1,*Wp,*Pjj;const long*pjo;const double*fs;const long*fso;const double*c; // fs per root,k : (g) + 21*nn
  const double*sT,*sP,*sR;  // block weights: nT x nB, nP x 2, 21 x nk
  long bs;int bs1;
  // factors
  V Lq,B,Kpp,L1,B1;  // Lq nT x nl x nl ; B: nT x (3D) x nl  (= L^{-1}H_qp as col-major nl x 3D)
};
static std::vector<int> rsz;static std::vector<long> rof;static long rtot;
static void roots(const Prob&p){rsz.assign(21*p.nk,0);rof.assign(21*p.nk,0);rtot=0;for(int r=0;r<21;r++)for(int k=0;k<p.nk;k++){int s=20*p.nn[k]+(k==0);rsz[r*p.nk+k]=s;rof[r*p.nk+k]=rtot;rtot+=(long)s*s;}}
static inline int pos(int r,int j,int nn,int k){return (j-(j>r))*nn+(k==0);}
extern "C" {
void* admm_new(const long*dims,const int*nb,const double*Phi,const double*wt,const double*W,const double*F,const int*TRI,const int*PID,const int*nn,const int*fo,const double*Phi1,const double*wt1,const double*Wp,const double*Pjj,const long*pjo,const double*fs,const long*fso,const double*c,const double*sT,const double*sP,const double*sR){
  Prob*p=new Prob();p->nT=dims[0];p->N=dims[1];p->nB=dims[2];p->nP=dims[3];p->D=dims[4];p->N1=dims[5];p->nf=dims[6];p->nk=dims[7];p->nl=dims[8];p->nl1=dims[9];omp_set_num_threads(dims[10]);
  p->nb=nb;p->Phi=Phi;p->wt=wt;p->W=W;p->F=F;p->TRI=TRI;p->PID=PID;p->nn=nn;p->fo=fo;p->Phi1=Phi1;p->wt1=wt1;p->Wp=Wp;p->Pjj=Pjj;p->pjo=pjo;p->fs=fs;p->fso=fso;p->c=c;p->sT=sT;p->sP=sP;p->sR=sR;
  p->bs=0;for(int b=0;b<p->nB;b++)p->bs+=nb[b]*nb[b];p->bs1=2*(p->D+1)*(p->D+1);roots(*p);return p;}
void admm_del(void*q){delete (Prob*)q;}
long admm_rtot(){return rtot;}
int admm_factor(void*vp){Prob&p=*(Prob*)vp;int N=p.N,M=N-1,nc=3*p.D,nl=p.nl,D=p.D;int bad=0;p.Lq.assign((size_t)p.nT*nl*nl,0);p.B.assign((size_t)p.nT*nc*nl,0);int G=p.nP*D;p.Kpp.assign((size_t)G*G,0);
  // squared kernels of the local bases
  std::vector<V> K2(p.nB);{const double*ph=p.Phi;for(int b=0;b<p.nB;b++){int n=p.nb[b];K2[b].resize((size_t)N*N);mm('T','N',N,N,n,1,ph,n,ph,n,0,K2[b].data(),N);for(double&x:K2[b])x*=x;ph+=(long)N*n;}}
  #pragma omp parallel reduction(max:bad)
  {V H((size_t)N*N),T((size_t)N*N),Hm((size_t)M*M),X;
   #pragma omp for schedule(dynamic,4)
   for(int i=0;i<p.nT;i++){std::fill(H.begin(),H.end(),0.);
     for(int b=0;b<p.nB;b++){const double*w=p.wt+(long)i*p.nB*N+(long)b*N;double s=p.sT[i*p.nB+b];for(int q=0;q<N;q++){double wq=s*w[q];for(int a=0;a<N;a++)H[a+(size_t)q*N]+=wq*w[a]*K2[b][a+(size_t)q*N];}}
     mm('N','N',M,N,N,1,p.W+1,N,H.data(),N,0,T.data(),M);mm('N','T',M,M,N,1,T.data(),M,p.W+1,N,0,Hm.data(),M);
     // rooted off-diagonal entries (each appears twice)
     X.assign((size_t)M*p.nf,0);const double*Fi=p.F+(long)i*p.nf*N;
     for(int q=0;q<3;q++){int r=p.TRI[3*i+q],o1=p.TRI[3*i+(q==0?1:0)],o2=p.TRI[3*i+(q==2?1:2)];for(int k=0;k<p.nk;k++){int nn=p.nn[k];const double*fs=p.fs+p.fso[r*p.nk+k];int p1=pos(r,o1,nn,k),p2=pos(r,o2,nn,k);double s=std::sqrt(2*p.sR[r*p.nk+k]);
        for(int a=0;a<nn;a++)for(int b=0;b<nn;b++){int f=p.fo[q*p.nk+k]+a*nn+b;double g=s*fs[p1+a]*fs[p2+b];for(int m=0;m<M;m++)X[m+(size_t)f*M]=g*Fi[(size_t)f*N+1+m];}}}
     mm('N','T',M,M,p.nf,1,X.data(),M,X.data(),M,1,Hm.data(),M);
     double*L=p.Lq.data()+(size_t)i*nl*nl;for(int a=0;a<nl;a++)for(int b=0;b<nl;b++)L[b+a*nl]=.5*(Hm[(nc+b)+(size_t)(nc+a)*M]+Hm[(nc+a)+(size_t)(nc+b)*M]);
     for(int a=0;a<nl;a++)L[a+a*nl]*=1+1e-12;
     int info;dpotrf_("L",&nl,L,&nl,&info);if(info)bad=1;
     double*B=p.B.data()+(size_t)i*nc*nl;for(int a=0;a<nc;a++)for(int b=0;b<nl;b++)B[b+a*nl]=Hm[(nc+b)+(size_t)a*M];
     dtrsm_("L","L","N","N",&nl,&nc,&one,L,&nl,B,&nl);
     V C(nc*nc);for(int a=0;a<nc;a++)for(int b=0;b<nc;b++)C[b+a*nc]=Hm[b+(size_t)a*M];mm('T','N',nc,nc,nl,-1,B,nl,B,nl,1,C.data(),nc);
     #pragma omp critical
     {for(int e=0;e<3;e++)for(int g=0;g<3;g++){int I=p.PID[3*i+e]*D,J=p.PID[3*i+g]*D;for(int a=0;a<D;a++)for(int b=0;b<D;b++)p.Kpp[(size_t)(J+b)*G+I+a]+=C[(e*D+a)+(size_t)(g*D+b)*nc];}}
   }}
  int N1=p.N1,n1=D+1,nl1=p.nl1;p.L1.assign((size_t)p.nP*nl1*nl1,0);p.B1.assign((size_t)p.nP*D*nl1,0);
  {V K(N1*N1),H(N1*N1),T(N1*N1),Hm(N1*N1);for(int e=0;e<p.nP;e++){std::fill(H.begin(),H.end(),0.);const double*ph=p.Phi1;for(int b=0;b<2;b++){mm('T','N',N1,N1,n1,1,ph,n1,ph,n1,0,K.data(),N1);const double*w=p.wt1+b*N1;double s=p.sP[2*e+b];for(int q=0;q<N1;q++)for(int a=0;a<N1;a++)H[a+q*N1]+=s*w[a]*w[q]*K[a+q*N1]*K[a+q*N1];ph+=(long)N1*n1;}
     const double*Wi=p.Wp+(long)e*N1*N1;mm('N','N',N1,N1,N1,1,Wi,N1,H.data(),N1,0,T.data(),N1);mm('N','T',N1,N1,N1,1,T.data(),N1,Wi,N1,0,Hm.data(),N1);
     double*L=p.L1.data()+(size_t)e*nl1*nl1;for(int a=0;a<nl1;a++)for(int b=0;b<nl1;b++)L[b+a*nl1]=.5*(Hm[(n1+b)+(n1+a)*N1]+Hm[(n1+a)+(n1+b)*N1]);for(int a=0;a<nl1;a++)L[a+a*nl1]*=1+1e-12;int info;dpotrf_("L",&nl1,L,&nl1,&info);if(info)bad=2;
     double*B=p.B1.data()+(size_t)e*D*nl1;for(int a=0;a<D;a++)for(int b=0;b<nl1;b++)B[b+a*nl1]=Hm[(n1+b)+(1+a)*N1];dtrsm_("L","L","N","N",&nl1,&D,&one,L,&nl1,B,&nl1);
     for(int a=0;a<D;a++)for(int b=0;b<D;b++){double s=Hm[(1+a)+(1+b)*N1];for(int c=0;c<nl1;c++)s-=B[c+a*nl1]*B[c+b*nl1];p.Kpp[(size_t)(e*D+b)*G+e*D+a]+=s;}}}
  // rooted diagonal blocks and the constant row
  for(int r=0;r<21;r++)for(int j=0;j<21;j++){if(j==r)continue;int a0=std::min(r,j),b0=std::max(r,j),e=a0*(41-a0)/2+b0-a0-1;for(int k=0;k<p.nk;k++){int nn=p.nn[k];const double*fs=p.fs+p.fso[r*p.nk+k];int p1=pos(r,j,nn,k);double s=p.sR[r*p.nk+k];const double*Pj=p.Pjj+p.pjo[e*p.nk+k];
     for(int a=0;a<nn;a++)for(int b=0;b<nn;b++){double g=fs[p1+a]*fs[p1+b];g=g*g*s;const double*q=Pj+(a*nn+b)*(D+1)+1;for(int x=0;x<D;x++)for(int y=0;y<D;y++)p.Kpp[(size_t)(e*D+y)*G+e*D+x]+=g*q[x]*q[y];}
     if(k==0)for(int a=0;a<nn;a++){double g=fs[0]*fs[p1+a];p.Kpp[(size_t)(e*D+a)*G+e*D+a]+=2*s*g*g;}}}
  int info;dpotrf_("L",&G,p.Kpp.data(),&G,&info);if(info)return 3;dpotri_("L",&G,p.Kpp.data(),&G,&info);for(int j=0;j<G;j++)for(int i=j+1;i<G;i++)p.Kpp[j+(size_t)i*G]=p.Kpp[i+(size_t)j*G];
  return bad;}
// state: S,Vv for triples (nT x bs), pairs (nP x bs1), roots (rtot). x: pure (nP x D), extra (nP x nl1), mixed (nT x nl)
// stats per call: primal residual, dual change, objective
void admm_run(void*vp,int iters,double alpha,double rho,double*ST,double*VT,double*S1,double*V1,double*SR,double*VR,double*xp,double*xe,double*xq,double*stat){
  Prob&p=*(Prob*)vp;int N=p.N,nc=3*p.D,nl=p.nl,D=p.D,G=p.nP*D,N1=p.N1,n1=D+1,nl1=p.nl1;V gT((size_t)p.nT*N),gq((size_t)p.nT*nl),gp(G),ge((size_t)p.nP*nl1),u((size_t)p.nT*p.nf);double r1=0,r2=0;
  V G1;std::vector<V> priv(omp_get_max_threads(),V(G));
  for(int it=0;it<iters;it++){
    for(auto&v:priv)std::fill(v.begin(),v.end(),0.);
    // right-hand side  sum sigma A'(S+V-b) - c/rho
    #pragma omp parallel
    {V Y,T;V gm(N);V&pp=priv[omp_get_thread_num()];
     #pragma omp for schedule(static)
     for(int i=0;i<p.nT;i++){long o=i*p.bs;const double*ph=p.Phi;double*g=gT.data()+(size_t)i*N;std::fill(g,g+N,0.);
       for(int b=0;b<p.nB;b++){int n=p.nb[b];const double*w=p.wt+(long)i*p.nB*N+(long)b*N;double s=p.sT[i*p.nB+b];Y.resize(n*n);for(int a=0;a<n*n;a++)Y[a]=ST[o+a]+VT[o+a];T.resize((size_t)N*n);mm('N','N',n,N,n,1,Y.data(),n,ph,n,0,T.data(),n);
         for(int q=0;q<N;q++){double a=0;for(int k=0;k<n;k++)a+=T[k+(size_t)q*n]*ph[k+(size_t)q*n];g[q]+=s*w[q]*a;}o+=n*n;ph+=(long)N*n;}
       // subtract sigma A'b : A x + b with x=0 has point weights W[:,0]
       // handled through the constant functional below
       mv('N',N,N,1,p.W,N,g,0,gm.data());
       double*uu=u.data()+(size_t)i*p.nf;
       for(int q=0;q<3;q++){int r=p.TRI[3*i+q],o1=p.TRI[3*i+(q==0?1:0)],o2=p.TRI[3*i+(q==2?1:2)];for(int k=0;k<p.nk;k++){int nn=p.nn[k],sz=rsz[r*p.nk+k];const double*fs=p.fs+p.fso[r*p.nk+k];int p1=pos(r,o1,nn,k),p2=pos(r,o2,nn,k);double s=2*p.sR[r*p.nk+k];const double*A=SR+rof[r*p.nk+k],*B=VR+rof[r*p.nk+k];
          for(int a=0;a<nn;a++)for(int b=0;b<nn;b++){size_t id=(p1+a)+(size_t)(p2+b)*sz;double g=fs[p1+a]*fs[p2+b];const double f0=p.F[((long)i*p.nf+p.fo[q*p.nk+k]+a*nn+b)*N];uu[p.fo[q*p.nk+k]+a*nn+b]=s*g*(A[id]+B[id]-g*f0);}}}
       mv('N',N,p.nf,1,p.F+(long)i*p.nf*N,N,uu,1,gm.data());
       double*gg=gq.data()+(size_t)i*nl;for(int a=0;a<nl;a++)gg[a]=gm[1+nc+a];
       for(int e=0;e<3;e++)for(int a=0;a<D;a++)pp[p.PID[3*i+e]*D+a]+=gm[1+e*D+a];
     }
     #pragma omp for schedule(static)
     for(int e=0;e<p.nP;e++){V g(N1,0.),m(N1);const double*ph=p.Phi1;long o=(long)e*p.bs1;for(int b=0;b<2;b++){const double*w=p.wt1+b*N1;double s=p.sP[2*e+b];Y.resize(n1*n1);for(int a=0;a<n1*n1;a++)Y[a]=S1[o+a]+V1[o+a];T.resize((size_t)N1*n1);mm('N','N',n1,N1,n1,1,Y.data(),n1,ph,n1,0,T.data(),n1);for(int q=0;q<N1;q++){double a=0;for(int k=0;k<n1;k++)a+=T[k+q*n1]*ph[k+q*n1];g[q]+=s*w[q]*a;}o+=n1*n1;ph+=(long)N1*n1;}
       mv('N',N1,N1,1,p.Wp+(long)e*N1*N1,N1,g.data(),0,m.data());for(int a=0;a<D;a++)pp[e*D+a]+=m[1+a];for(int a=0;a<nl1;a++)ge[(size_t)e*nl1+a]=m[1+D+a];}
    }
    std::fill(gp.begin(),gp.end(),0.);for(auto&v:priv)for(int a=0;a<G;a++)gp[a]+=v[a];
    // constant parts of local blocks: stored in the vector passed through c[] (already combined): c = [cp + ... ] see python
    for(int r=0;r<21;r++)for(int j=0;j<21;j++){if(j==r)continue;int a0=std::min(r,j),b0=std::max(r,j),e=a0*(41-a0)/2+b0-a0-1;for(int k=0;k<p.nk;k++){int nn=p.nn[k],sz=rsz[r*p.nk+k];const double*fs=p.fs+p.fso[r*p.nk+k];int p1=pos(r,j,nn,k);double s=p.sR[r*p.nk+k];const double*Pj=p.Pjj+p.pjo[e*p.nk+k];const double*A=SR+rof[r*p.nk+k],*B=VR+rof[r*p.nk+k];
       for(int a=0;a<nn;a++)for(int b=0;b<nn;b++){double g=fs[p1+a]*fs[p1+b];size_t id=(p1+a)+(size_t)(p1+b)*sz;const double*q=Pj+(a*nn+b)*(D+1);double t=s*g*(A[id]+B[id]-g*q[0]);for(int x=0;x<D;x++)gp[e*D+x]+=t*q[1+x];}
       if(k==0)for(int a=0;a<nn;a++){double g=fs[0]*fs[p1+a];size_t id=(p1+a);gp[e*D+a]+=2*s*g*(A[id]+B[id]);}}}
    // c layout: cp (G), ce (nP*nl1), then sigma A'b of local blocks: bp (G), be (nP*nl1), bq (nT*nl)
    const double*cp=p.c,*ce=cp+G,*bp=ce+(long)p.nP*nl1,*be=bp+G,*bq=be+(long)p.nP*nl1;
    for(int a=0;a<G;a++)gp[a]-=bp[a]+cp[a]/rho;for(size_t a=0;a<ge.size();a++)ge[a]-=be[a]+ce[a]/rho;
    for(auto&v:priv)std::fill(v.begin(),v.end(),0.);
    #pragma omp parallel
    {V&pp=priv[omp_get_thread_num()];V w(nc);
     #pragma omp for schedule(static)
     for(int i=0;i<p.nT;i++){double*g=gq.data()+(size_t)i*nl;for(int a=0;a<nl;a++)g[a]-=bq[(size_t)i*nl+a];const double*L=p.Lq.data()+(size_t)i*nl*nl;dtrsm_("L","L","N","N",&nl,&i1,&one,L,&nl,g,&nl);mv('T',nl,nc,1,p.B.data()+(size_t)i*nc*nl,nl,g,0,w.data());for(int e=0;e<3;e++)for(int a=0;a<D;a++)pp[p.PID[3*i+e]*D+a]-=w[e*D+a];}
     #pragma omp for schedule(static)
     for(int e=0;e<p.nP;e++){double*g=ge.data()+(size_t)e*nl1;const double*L=p.L1.data()+(size_t)e*nl1*nl1;dtrsm_("L","L","N","N",&nl1,&i1,&one,L,&nl1,g,&nl1);V w1(D);mv('T',nl1,D,1,p.B1.data()+(size_t)e*D*nl1,nl1,g,0,w1.data());for(int a=0;a<D;a++)pp[e*D+a]-=w1[a];}}
    for(auto&v:priv)for(int a=0;a<G;a++)gp[a]+=v[a];
    #pragma omp parallel for schedule(static)
    for(int a=0;a<G;a++){double s=0;const double*K=p.Kpp.data()+(size_t)a*G;for(int b=0;b<G;b++)s+=K[b]*gp[b];xp[a]=s;}
    r1=r2=0;
    #pragma omp parallel reduction(+:r1,r2)
    {Work k;V m(N),x(N),T,M,w(nc);
     #pragma omp for schedule(static)
     for(int e=0;e<p.nP;e++){double*g=ge.data()+(size_t)e*nl1;mv('N',nl1,D,-1,p.B1.data()+(size_t)e*D*nl1,nl1,xp+e*D,1,g);dtrsm_("L","L","T","N",&nl1,&i1,&one,p.L1.data()+(size_t)e*nl1*nl1,&nl1,g,&nl1);std::copy(g,g+nl1,xe+(size_t)e*nl1);
       V m1(N1),x1(N1);m1[0]=1;for(int a=0;a<D;a++)m1[1+a]=xp[e*D+a];for(int a=0;a<nl1;a++)m1[1+D+a]=g[a];mv('T',N1,N1,1,p.Wp+(long)e*N1*N1,N1,m1.data(),0,x1.data());
       const double*ph=p.Phi1;long o=(long)e*p.bs1;for(int b=0;b<2;b++){const double*wv=p.wt1+b*N1;T.resize((size_t)N1*n1);M.resize(n1*n1);for(int q=0;q<N1;q++){double h=wv[q]*x1[q];for(int c=0;c<n1;c++)T[c+q*n1]=ph[c+q*n1]*h;}mm('N','T',n1,n1,N1,1,T.data(),n1,ph,n1,0,M.data(),n1);
         double s=p.sP[2*e+b];double*S=S1+o,*Vv=V1+o;V Gm(n1*n1);for(int j=0;j<n1;j++)for(int c=0;c<n1;c++){int q=c+j*n1;double h=.5*(M[q]+M[j+c*n1]);r1+=s*(h-S[q])*(h-S[q]);Gm[q]=alpha*h+(1-alpha)*S[q]-Vv[q];}
         V So(S,S+n1*n1);split(n1,Gm.data(),S,Vv,k);for(int q=0;q<n1*n1;q++)r2+=s*(S[q]-So[q])*(S[q]-So[q]);o+=n1*n1;ph+=(long)N1*n1;}}
     #pragma omp for schedule(dynamic,8)
     for(int i=0;i<p.nT;i++){for(int e=0;e<3;e++)for(int a=0;a<D;a++)w[e*D+a]=xp[p.PID[3*i+e]*D+a];double*g=gq.data()+(size_t)i*nl;mv('N',nl,nc,-1,p.B.data()+(size_t)i*nc*nl,nl,w.data(),1,g);dtrsm_("L","L","T","N",&nl,&i1,&one,p.Lq.data()+(size_t)i*nl*nl,&nl,g,&nl);std::copy(g,g+nl,xq+(size_t)i*nl);
       m[0]=1;for(int a=0;a<nc;a++)m[1+a]=w[a];for(int a=0;a<nl;a++)m[1+nc+a]=g[a];mv('T',N,N,1,p.W,N,m.data(),0,x.data());
       mv('T',N,p.nf,1,p.F+(long)i*p.nf*N,N,m.data(),0,u.data()+(size_t)i*p.nf);
       const double*ph=p.Phi;long o=i*p.bs;V Gm,So;for(int b=0;b<p.nB;b++){int n=p.nb[b];const double*wv=p.wt+(long)i*p.nB*N+(long)b*N;T.resize((size_t)N*n);M.resize(n*n);Gm.resize(n*n);for(int q=0;q<N;q++){double h=wv[q]*x[q];for(int c=0;c<n;c++)T[c+(size_t)q*n]=ph[c+(size_t)q*n]*h;}mm('N','T',n,n,N,1,T.data(),n,ph,n,0,M.data(),n);
         double s=p.sT[i*p.nB+b];double*S=ST+o,*Vv=VT+o;for(int j=0;j<n;j++)for(int c=0;c<n;c++){int q=c+j*n;double h=.5*(M[q]+M[j+c*n]);r1+=s*(h-S[q])*(h-S[q]);Gm[q]=alpha*h+(1-alpha)*S[q]-Vv[q];}
         So.assign(S,S+n*n);split(n,Gm.data(),S,Vv,k);for(int q=0;q<n*n;q++)r2+=s*(S[q]-So[q])*(S[q]-So[q]);o+=n*n;ph+=(long)N*n;}}
    }
    // rooted matrices
    G1.assign(rtot,0.);
    #pragma omp parallel for schedule(static)
    for(int i=0;i<p.nT;i++){const double*uu=u.data()+(size_t)i*p.nf;for(int q=0;q<3;q++){int r=p.TRI[3*i+q],o1=p.TRI[3*i+(q==0?1:0)],o2=p.TRI[3*i+(q==2?1:2)];for(int k=0;k<p.nk;k++){int nn=p.nn[k],sz=rsz[r*p.nk+k];const double*fs=p.fs+p.fso[r*p.nk+k];int p1=pos(r,o1,nn,k),p2=pos(r,o2,nn,k);double*M=G1.data()+rof[r*p.nk+k];for(int a=0;a<nn;a++)for(int b=0;b<nn;b++){double v=uu[p.fo[q*p.nk+k]+a*nn+b]*fs[p1+a]*fs[p2+b];M[(p1+a)+(size_t)(p2+b)*sz]=v;M[(p2+b)+(size_t)(p1+a)*sz]=v;}}}}
    #pragma omp parallel reduction(+:r1,r2)
    {Work kk;V Gm,So;
     #pragma omp for schedule(dynamic,1)
     for(int t=0;t<21*p.nk;t++){int r=t/p.nk,k=t%p.nk;/* k ascending: largest first within a root */int nn=p.nn[k],sz=rsz[t];const double*fs=p.fs+p.fso[t];double*M=G1.data()+rof[t];double s=p.sR[t];
       for(int j=0;j<21;j++){if(j==r)continue;int a0=std::min(r,j),b0=std::max(r,j),e=a0*(41-a0)/2+b0-a0-1,p1=pos(r,j,nn,k);const double*Pj=p.Pjj+p.pjo[e*p.nk+k];for(int a=0;a<nn;a++)for(int b=0;b<nn;b++){const double*q=Pj+(a*nn+b)*(D+1);double v=q[0];for(int x=0;x<D;x++)v+=q[1+x]*xp[e*D+x];M[(p1+a)+(size_t)(p1+b)*sz]=v*fs[p1+a]*fs[p1+b];}
         if(k==0)for(int a=0;a<nn;a++){double v=xp[e*D+a]*fs[0]*fs[p1+a];M[p1+a]=v;M[(size_t)(p1+a)*sz]=v;}}
       if(k==0)M[0]=fs[0]*fs[0];
       double*S=SR+rof[t],*Vv=VR+rof[t];size_t L=(size_t)sz*sz;Gm.resize(L);So.assign(S,S+L);for(size_t q=0;q<L;q++){double h=M[q];r1+=s*(h-S[q])*(h-S[q]);Gm[q]=alpha*h+(1-alpha)*S[q]-Vv[q];}
       split(sz,Gm.data(),S,Vv,kk);for(size_t q=0;q<L;q++)r2+=s*(S[q]-So[q])*(S[q]-So[q]);}}
  }
  double ob=0;const double*cp=p.c,*ce=cp+G;for(int a=0;a<G;a++)ob+=cp[a]*xp[a];for(long a=0;a<(long)p.nP*nl1;a++)ob+=ce[a]*xe[a];stat[0]=std::sqrt(r1);stat[1]=std::sqrt(r2);stat[2]=ob;}
}
