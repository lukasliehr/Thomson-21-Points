// Assembly and elimination for the block-structured normal equations (search only, never part of a proof).
// Groups: 0 = global (all variables of the core), i>0 = one local system with p core and v private variables (core first).
#include <algorithm>
#include <vector>
#include <cmath>
#include <cstring>
#include <omp.h>
extern "C" {
void dpotrf_(const char*,const int*,double*,const int*,int*);
void dtrsm_(const char*,const char*,const char*,const char*,const int*,const int*,const double*,const double*,const int*,double*,const int*);
void dsyrk_(const char*,const char*,const int*,const int*,const double*,const double*,const int*,const double*,double*,const int*);
void dgemm_(const char*,const char*,const int*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
void dgemv_(const char*,const int*,const int*,const double*,const double*,const int*,const double*,const int*,const double*,double*,const int*);
}
using std::vector;
struct Entry{int i,j;double v;};
struct Block{int n,gid;long first,D;vector<int>ptr;vector<Entry>C;vector<int>colid;vector<double>coef;};
struct Prob{int ng;vector<vector<Block>>g;vector<int>w;vector<long>off;vector<int>p;vector<const int*>ci;int nth;};
static double one=1,mone=-1,zero=0;static int i1=1;
extern "C" {
// nb blocks: dim, group, first row (svec offset in A), offset of its D ; A in csr with columns already local to the group
void* k_new(int nb,const int*dim,const int*grp,const long*first,const long*doff,const int*indptr,const int*col,const double*val,int ngr,const int*w,const long*off,const int*p,const int*const*ci,int nth){
  Prob*P=new Prob();P->ng=ngr;P->g.resize(ngr);P->w.assign(w,w+ngr);P->off.assign(off,off+ngr);P->p.assign(p,p+ngr);P->ci.assign(ci,ci+ngr);P->nth=nth;
  vector<int>cnt(ngr,0);vector<std::pair<int,int>>loc(nb);for(int b=0;b<nb;b++){loc[b]={grp[b],cnt[grp[b]]++};}for(int g=0;g<ngr;g++)P->g[g].resize(cnt[g]);
  #pragma omp parallel for schedule(dynamic,1) num_threads(nth)
  for(int b=0;b<nb;b++){Block&B=P->g[loc[b].first][loc[b].second];int n=dim[b],W=w[grp[b]];long f=first[b];B.n=n;B.first=f;B.D=doff[b];B.gid=grp[b];long pq=(long)n*(n+1)/2;long nz=indptr[f+pq]-indptr[f];B.ptr.assign(W+1,0);B.C.resize(nz);B.colid.resize(nz);B.coef.resize(nz);
    for(long q=indptr[f];q<indptr[f+pq];q++)B.ptr[col[q]+1]++;for(int i=0;i<W;i++)B.ptr[i+1]+=B.ptr[i];vector<int>pp(B.ptr.begin(),B.ptr.end()-1);long ss=0;
    for(int j=0;j<n;j++)for(int i=0;i<=j;i++,ss++){double fa=i==j?.5:std::sqrt(.5),ga=i==j?1.:std::sqrt(2.);for(long q=indptr[f+ss];q<indptr[f+ss+1];q++){int k=pp[col[q]]++;B.C[k]={i,j,val[q]*fa};B.colid[k]=(int)ss;B.coef[k]=val[q]*ga;}}}
  return P;}
void k_del(void*q){delete (Prob*)q;}
// big: zeroed storage; group g occupies w^2 entries at off[g], row a filled for b<=a
void k_asm(void*vp,const double*D,double*big){Prob&P=*(Prob*)vp;
  struct T{int g,a0,a1;double c;};vector<T>job;
  for(int g=0;g<P.ng;g++){int W=P.w[g];double cost=0;int a0=0;for(int a=0;a<W;a++){for(auto&B:P.g[g]){int m=B.ptr[a+1]-B.ptr[a];if(m)cost+=(double)m*B.n*B.n+B.ptr[a+1]*2.;}if(cost>3e7||a==W-1){job.push_back({g,a0,a+1,cost});a0=a+1;cost=0;}}}
  std::sort(job.begin(),job.end(),[](const T&x,const T&y){return x.c>y.c;});
  #pragma omp parallel num_threads(P.nth)
  {vector<double>X;
   #pragma omp for schedule(dynamic,1)
   for(int q=0;q<(int)job.size();q++){int g=job[q].g,W=P.w[g];
     for(int a=job[q].a0;a<job[q].a1;a++){double*base=big+P.off[g]+(long)a*W;std::fill(base,base+a+1,0.);
       for(auto&B:P.g[g]){int u0=B.ptr[a],u1=B.ptr[a+1];if(u0==u1)continue;int n=B.n;const double*Dm=D+B.D;long pq=(long)n*(n+1)/2;if((long)X.size()<pq)X.resize(pq);std::fill(X.begin(),X.begin()+pq,0.);
         for(int u=u0;u<u1;u++){int i=B.C[u].i,j=B.C[u].j;double v=B.C[u].v;const double*L=Dm+(long)i*n,*R=Dm+(long)j*n;double*x=X.data();for(int k=0;k<n;k++){double aa=v*L[k],bb=v*R[k];
             #pragma omp simd
             for(int l=0;l<=k;l++)x[l]+=aa*R[l]+bb*L[l];
             x+=k+1;}}
         const int*cid=B.colid.data();const double*cf=B.coef.data();for(int b=0;b<=a;b++){double y=0;int e=B.ptr[b+1];for(int u=B.ptr[b];u<e;u++)y+=cf[u]*X[cid[u]];base[b]+=y;}}}}
  }}
// eliminate the private variables of all local groups; Schur complements are added to the lower triangle of group 0
// equality constraints R (dy,dv) = 0 of a group: me[g] rows, R col-major me x w ; work: Y me x v, Wq p x me, Lq me x me
int k_elim(void*vp,double*big,double eps,const long*voff,double*scal,const int*me,const double*const*R,double*const*Y,double*const*Wq,double*const*Lq){Prob&P=*(Prob*)vp;int bad=0;long ng=P.w[0];double*G=big+P.off[0];for(long i=0;i<ng;i++)G[i*ng+i]+=eps*std::max(G[i*ng+i],1e-14);
  vector<int>ord;for(int g=1;g<P.ng;g++)if(me[g]>=0)ord.push_back(g);std::sort(ord.begin(),ord.end(),[&](int a,int b){return P.w[a]>P.w[b];});
  #pragma omp parallel for schedule(dynamic,1) num_threads(P.nth) reduction(max:bad)
  for(int q=0;q<(int)ord.size();q++){int g=ord[q],W=P.w[g],p=P.p[g],v=W-p;double*M=big+P.off[g];for(int a=0;a<W;a++){double&x=M[(long)a*W+a];x+=eps*std::max(x,1e-16);}
    if(!v)continue;  // row-major lower == column-major upper. private block C at rows p.., columns p..
    double*C=M+(long)p*W+p;vector<double>d(v);for(int i=0;i<v;i++)d[i]=1/std::sqrt(std::max(C[(long)i*W+i],1e-22));
    for(int i=0;i<v;i++){for(int j=0;j<=i;j++)C[(long)i*W+j]*=d[i]*d[j];double*B=M+(long)(p+i)*W;for(int j=0;j<p;j++)B[j]*=d[i];}
    int info;dpotrf_("U",&v,C,&W,&info);if(info){bad=std::max(bad,g);continue;}
    // B (v x p, row major, i.e. p x v column major with leading W): solve U' Y = B, i.e. Y' = B' U^-1 on the right
    if(p){dtrsm_("R","U","N","N",&p,&v,&one,C,&W,M+(long)p*W,&W);
      dsyrk_("U","N",&p,&v,&mone,M+(long)p*W,&W,&one,M,&W);}   // column-major upper = row-major lower
    int m=me[g];if(m){double*y=Y[g],*w=Wq[g],*l=Lq[g];const double*rr=R[g];for(int i=0;i<v;i++)for(int k=0;k<m;k++)y[k+(long)i*m]=rr[k+(long)(p+i)*m]*d[i];dtrsm_("R","U","N","N",&m,&v,&one,C,&W,y,&m);
      dsyrk_("L","N",&m,&v,&one,y,&m,&zero,l,&m);for(int k=0;k<m;k++)l[k+(long)k*m]*=1+1e-13;dpotrf_("L",&m,l,&m,&info);if(info){bad=std::max(bad,100000+g);continue;}
      for(int k=0;k<m;k++)for(int a=0;a<p;a++)w[a+(long)k*p]=rr[k+(long)a*m];dgemm_("N","T",&p,&m,&v,&mone,M+(long)p*W,&W,y,&m,&one,w,&p);dtrsm_("R","L","T","N",&p,&m,&one,l,&m,w,&p);dsyrk_("U","N",&p,&m,&one,w,&p,&one,M,&W);}
    std::copy(d.begin(),d.end(),scal+voff[g]);}
  if(bad)return bad;
  #pragma omp parallel num_threads(P.nth)
  {int t=omp_get_thread_num(),T=omp_get_num_threads();for(int g=1;g<P.ng;g++){if(me[g]<0)continue;int W=P.w[g],p=P.p[g];const int*c=P.ci[g];const double*M=big+P.off[g];for(int a=0;a<p;a++)for(int b=0;b<=a;b++){int r=c[a],s=c[b];if(r<s)std::swap(r,s);if(r%T!=t)continue;G[(long)r*ng+s]+=M[(long)a*W+b];}}}
  return 0;}
// forward: for every local group y <- C^-1/2 part of rhs, core contribution; r: local right-hand sides (private variables, offsets voff), y: core accumulation
void k_fwd(void*vp,const double*big,const long*voff,const double*scal,double*r,double*yc,const int*me,double*const*Y,double*const*Wq,double*const*Lq,const long*moff,double*gq){Prob&P=*(Prob*)vp;long ng=P.w[0];vector<vector<double>>acc(P.nth);
  #pragma omp parallel num_threads(P.nth)
  {vector<double>&A=acc[omp_get_thread_num()];A.assign(ng,0.);vector<double>t;
   #pragma omp for schedule(dynamic,1)
   for(int g=1;g<P.ng;g++){if(me[g]<0)continue;int W=P.w[g],p=P.p[g],v=W-p;if(!v)continue;const double*M=big+P.off[g];double*x=r+voff[g];const double*d=scal+voff[g];for(int i=0;i<v;i++)x[i]*=d[i];
     dtrsm_("L","U","T","N",&v,&i1,&one,M+(long)p*W+p,&W,x,&v);if(p){t.resize(p);dgemv_("N",&p,&v,&mone,M+(long)p*W,&W,x,&i1,&zero,t.data(),&i1);for(int a=0;a<p;a++)A[P.ci[g][a]]+=t[a];}
     int m=me[g];if(m){double*q=gq+moff[g];dgemv_("N",&m,&v,&mone,Y[g],&m,x,&i1,&zero,q,&i1);dtrsm_("L","L","N","N",&m,&i1,&one,Lq[g],&m,q,&m);t.resize(p);dgemv_("N",&p,&m,&one,Wq[g],&p,q,&i1,&zero,t.data(),&i1);for(int a=0;a<p;a++)A[P.ci[g][a]]+=t[a];}}}
  for(auto&A:acc)if(!A.empty())for(long i=0;i<ng;i++)yc[i]+=A[i];}
void k_back(void*vp,const double*big,const long*voff,const double*scal,double*r,const double*xc,const int*me,double*const*Y,double*const*Wq,double*const*Lq,const long*moff,double*gq){Prob&P=*(Prob*)vp;
  #pragma omp parallel num_threads(P.nth)
  {vector<double>t;
   #pragma omp for schedule(dynamic,1)
   for(int g=1;g<P.ng;g++){if(me[g]<0)continue;int W=P.w[g],p=P.p[g],v=W-p;if(!v)continue;const double*M=big+P.off[g];double*x=r+voff[g];const double*d=scal+voff[g];if(p){t.resize(p);for(int a=0;a<p;a++)t[a]=xc[P.ci[g][a]];dgemv_("T",&p,&v,&mone,M+(long)p*W,&W,t.data(),&i1,&one,x,&i1);}
     int m=me[g];if(m){double*q=gq+moff[g];dgemv_("T",&p,&m,&one,Wq[g],&p,t.data(),&i1,&mone,q,&i1);dtrsm_("L","L","T","N",&m,&i1,&one,Lq[g],&m,q,&m);dgemv_("T",&m,&v,&mone,Y[g],&m,q,&i1,&one,x,&i1);}
     dtrsm_("L","U","N","N",&v,&i1,&one,M+(long)p*W+p,&W,x,&v);for(int i=0;i<v;i++)x[i]*=d[i];}}}
}
