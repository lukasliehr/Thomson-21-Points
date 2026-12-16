// Integer-only verification of the ten-order comparison. Floating proposals are separate.
#include "graph.hpp"
#include <fstream>
#include <limits>
#include <string>
namespace broad {
using I=int64_t;
using Wide=__int128;
using namespace std;
constexpr I FQ=1LL<<26,PQ=1LL<<28,S=FQ*PQ;
constexpr I FAIL=INT64_MIN;
using K4=array<int32_t,4>;
struct Rad {int32_t val[16],pos[16],neg[16];};
struct Tab{
 int n,m,pi;
 vector<Rad> r[9];vector<K4> t,d;
 void load(int num){
  string id=to_string(num)+".bin";
  ifstream f("rad"+id,ios::binary);
  int32_t h[3];assert(f.read((char*)h,sizeof h));
  n=h[0];m=h[1];pi=h[2];
  assert(n==num&&n>=32&&n<=384&&n%8==0&&m==2048&&pi>=3*PQ&&pi<=4*PQ);
  static_assert(sizeof(Rad)==48*4&&sizeof(K4)==16);
  for(int i=0;i<9;i++){
   auto&a=r[i];a.resize((i==8?n:m)+1);
   assert(f.read((char*)a.data(),a.size()*sizeof(Rad)));
   for(auto&v:a)for(int k=0;k<16;k++){
      assert(abs(I(v.val[k]))<=4*PQ);
      assert(abs(I(v.pos[k]))<=4*PQ&&abs(I(v.neg[k]))<=4*PQ);
   }
  }
  assert(f.peek()==EOF);
  int N=n+1,K=n/8;t.resize(N*N*N);d.resize(K*K*K);
  ifstream g("phi"+id,ios::binary);assert(g.read((char*)t.data(),t.size()*16)&&g.peek()==EOF);
  ifstream e("err"+id,ios::binary);assert(e.read((char*)d.data(),d.size()*16)&&e.peek()==EOF);
  for(auto a:t)for(I x:a)assert(abs(x)<=4*PQ);
  for(auto a:d)for(I x:a)assert(x>=0&&x<(1<<18));
 }
};
static Tab tab;
static inline I dot4(const K4 &a,const K4&b){I v=0;for(int k=0;k<4;k++)v+=I(a[k])*b[k];return v;}
struct Curve {
 I v[385],loss[4][385];
 void prepare(int n) {
  for(int k=1;k<=3;k++)for(int j=0;j<n;j+=1<<k)
    loss[k][j]=max(loss[k-1][j],loss[k-1][j+(1<<(k-1))]);
 }
};
struct FaceBox{
 int n=tab.n+1;
 K4 q[3],absum={};
 Curve h[3];
 I best=INT64_MAX;
 inline I val(int i,int j,int k)const {
    return h[0].v[i]+h[1].v[j]+h[2].v[k]+dot4(q[0],tab.t[(i*n+j)*n+k])+dot4(q[1],tab.t[(j*n+k)*n+i])+dot4(q[2],tab.t[(k*n+i)*n+j]);
 }
 template<int B> void cell(int i,int j,int k,I loss) {
    constexpr int s=1<<B;
    I err=(loss+h[0].loss[B][i]+h[1].loss[B][j]+h[2].loss[B][k])*s*s;
    I v=INT64_MAX;
    for(int u:{i,i+s})for(int y:{j,j+s})for(int w:{k,k+s})v=min(v,val(u,y,w));
    if(v-err>=best)return;
    if constexpr(B==0)best=v-err;
    else for(int u:{i,i+s/2})for(int y:{j,j+s/2})for(int w:{k,k+s/2})cell<B-1>(u,y,w,loss);
 }
 I lower(){
    for(auto &z:h)z.prepare(n-1);
    // Coarse grid nodes materialized once per face.
    int n0=(n-1)/8;
    static thread_local vector<I> values;
    values.resize((n0+1)*(n0+1)*(n0+1));
    int a=0;
    for(int i=0;i<=n0;i++)for(int j=0;j<=n0;j++)for(int k=0;k<=n0;k++)values[a++]=val(8*i,8*j,8*k);
    int ix=min_element(values.begin(),values.end())-values.begin();
    int z=min(n0-1,ix%(n0+1)), y=min(n0-1,ix/(n0+1)%(n0+1)), x=min(n0-1,ix/(n0+1)/(n0+1));
    cell<3>(8*x,8*y,8*z,dot4(absum,tab.d[(x*n0+y)*n0+z]));
    for(int i=0;i<n0;i++)for(int j=0;j<n0;j++)for(int k=0;k<n0;k++){
        I loss=dot4(absum,tab.d[(i*n0+j)*n0+k]);
        I err=64*(loss+h[0].loss[3][8*i]+h[1].loss[3][8*j]+h[2].loss[3][8*k]);
        I v=INT64_MAX;
        for(int p:{i,i+1})for(int b:{j,j+1}){
            int id=(p*(n0+1)+b)*(n0+1)+k;
            v=min(v,min(values[id],values[id+1]));
        }
        if(v-err<best) for(int u:{i*8,i*8+4})for(int y:{j*8,j*8+4})for(int w:{k*8,k*8+4})cell<2>(u,y,w,loss);
    }
    return best;
 }
};
static I root(I h) {
    assert(h>=0 && h<=3*FQ*FQ);
    I a=0,b=2*FQ;while(b-a>1){I c=(a+b)/2;if(c*c<h)a=c;else b=c;}
    return b;
}
static I score(const Graph &g,const int32_t *x,const int32_t *boxes) {
    for(int j=0;j<NV;j++)if(abs(I(x[j]))>(j<DG?FQ:8*FQ))return FAIL;
    Wide total=-(Wide(1676416224)*S+9999999)/10000000;
    for(int j=0;j<L;j++)total-=I(x[j])*x[j]*(PQ/FQ);
    I sum=0;
    for(int i=0;i<N;i++)sum+=x[AL+i];
    total-=2*sum*(tab.pi+(sum>0?2:0));
    I c[P][16]={};
    for(int e=0;e<E;e++)for(int k=0;k<2;k++){
        int id=HG+6*e+3*k;
        I norm=0; for(int j=id;j<id+3;j++)norm+=I(x[j])*x[j];
        c[g.edge[e].opp][11+k]+=root(norm);
    }
    for(int p=0;p<P;p++) {
        const auto &ij=g.pair[p];
        auto &a=c[p];a[0]=FQ;
        for(int l=0;l<K;l++){
            I z=0;
            for(int r=R[l];r<R[l+1];r++)z+=I(x[N*r+ij.i])*x[N*r+ij.j];
            a[1+l]=(-2*z)>>26;
        }
        I size=0;for(I w:a)size+=abs(w);
        if(size>24*FQ)return FAIL;
        if(ij.edge>=0){assert(boxes[2*p]==0&&boxes[2*p+1]==tab.m);continue;}
        assert(ij.c<=7 && boxes[2*p]>=0&&boxes[2*p]<=boxes[2*p+1]&&boxes[2*p+1]<=tab.m);
        I best=INT64_MAX;
        auto&v=tab.r[ij.c];
        for(int l=boxes[2*p];l<=boxes[2*p+1];l++){
            I cost=0,err=0;
            for(int j=0;j<13;j++){
                cost+=a[j]*v[l].val[j];
                err+=a[j]>=0?a[j]*v[l].pos[j]:(-a[j])*v[l].neg[j];
            }
            best=min(best,cost-max(I(0),err));
        }
        total+=best-K*PQ-2*size;
    }
    for(const auto &face:g.face){
        FaceBox z;
        for(int a=0;a<3;a++){
            int e=face.e[a],s=face.sign[a],k=HG+6*e;
            auto& w=c[g.edge[e].p];
            w[13]=2*s*I(x[SH+e]);w[14]=2*s*I(x[DG+e]);w[15]=2*s*I(x[DG+E+e]);
            I size=0;for(I v:w)size+=abs(v);
            if(size>60*FQ)return FAIL;
            I prev=0;
            auto &axis=z.h[a];
            for(int l=0;l<=tab.n;l++){
                auto &r=tab.r[8][l];I u=0,err=0;
                for(int j=0;j<16;j++){
                    u+=w[j]*r.val[j];
                    err+=w[j]>=0?w[j]*r.pos[j]:(-w[j])*r.neg[j];
                }
                axis.v[l]=(u-K*PQ-2*size)>>1;
                if(abs(axis.v[l])>16*S)return FAIL;
                I cur=(max(I(0),err)+1)/2;
                if(cur>S/8)return FAIL;
                if(l)axis.loss[0][l-1]=max(cur,prev);
                prev=cur;
            }
            z.q[a]={x[AL+face.v[a]],s*x[k]+x[k+3],(a==1?-1:1)*(s*x[k+1]+x[k+4]),x[k+2]+s*x[k+5]};
            for(int j=0;j<4;j++){I b=abs(I(z.q[a][j]));z.absum[j]+=b;total-=2*b;}
        }
        total+=z.lower();
    }
    if(total<INT64_MIN || total>INT64_MAX)return FAIL;
    return (I)total;
}
}
extern "C" void init_checker(int n){broad::tab.load(n);}
extern "C" int64_t prove(const unsigned char *key,const int32_t *x,const int32_t *boxes){
    broad::Graph g(key);return broad::score(g,x,boxes);
}
