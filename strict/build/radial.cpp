#include "strict.hpp"
#include <fstream>
#include <limits>
#include <memory>
#include <cstring>
#if defined(__AVX512F__)
#include <immintrin.h>
#endif
namespace broad {
using I=int64_t;
using Wide=__int128;
constexpr I UQ=1LL<<24,QP=1LL<<28,Unit=UQ*QP;
constexpr int MAX_N=156,MAX_R=1024;
struct RNode {int32_t v[9],dpos[9],dneg[9],shift,tag;};
struct alignas(64) TNode {int32_t v[16];};
struct Table {
    int n,m;I pi;
    std::vector<RNode> rad[19];
    std::vector<TNode> nodes;
    void read(const char *path){
        std::ifstream f(path,std::ios::binary);
        int32_t h[3];assert(f.read((char*)h,sizeof h));
        n=h[0];m=h[1];pi=h[2];
        assert(n>=8 && n<=MAX_N && m>=32 && m<=MAX_R && pi>3*QP && pi<4*QP);
        static_assert(sizeof(RNode)==29*4 && sizeof(TNode)==16*4);
        for(int c=0;c<19;c++){
            rad[c].resize(c==18?n:m);
            for(auto &t:rad[c]){
                assert(f.read((char*)&t,sizeof t));
                for(int l=0;l<9;l++)assert(std::abs(I(t.v[l]))<=4*QP && std::abs(I(t.dpos[l]))<=4*QP && std::abs(I(t.dneg[l]))<=4*QP);
                assert(std::abs(I(t.shift))<=(c==18?QP:2*QP) && (t.tag==0 || t.tag==1));
            }
        }
        nodes.resize(n*n*n);
        for(auto &t:nodes) {
            assert(f.read((char*)&t,sizeof t));
            for(int j=0;j<16;j++)assert(std::abs(I(t.v[j]))<=4*QP);
        }
        assert(f.peek()==EOF);
    }
};
static Table tb;
struct Extra { int32_t val[6]; };
static std::vector<Extra> extra;
static void load_extra(const char *path) {
    std::ifstream f(path,std::ios::binary);
    size_t n=tb.n; assert(n>0 && n<=MAX_N);
    static_assert(sizeof(Extra)==6*4);
    extra.resize(n*n*n);
    assert(f.read((char*)extra.data(),extra.size()*sizeof(Extra)));
    assert(f.peek()==EOF);
    for(const auto &h:extra)for(int a=0;a<6;a++)assert(std::abs(I(h.val[a]))<=4*QP);
}
struct Crossing { int32_t i,j,t; };
static std::vector<Crossing> crosses;
static std::vector<int32_t> allowed;
static thread_local std::vector<I> values;
static void boundary(const char*path){
    std::ifstream f(path,std::ios::binary);
    int h[2];assert(f.read((char*)h,sizeof h));
    int n=tb.n;assert(h[0]==n && h[1]>=0 && h[1]<27*n*n*n);
    allowed.resize(n*n*n);crosses.resize(h[1]);
    assert(f.read((char*)allowed.data(),allowed.size()*4));
    assert(f.read((char*)crosses.data(),crosses.size()*12));
    assert(f.peek()==EOF);
}
static I ceil_sqrt(I x){
    assert(0<=x && x<=3*UQ*UQ);
    I k=(I)std::sqrt((double)x);
    while(k*k<x)k++;
    while(k>0 && (k-1)*(k-1)>=x)k--;
    return k;
}
static inline I dot_face(const int32_t *a,const int32_t *v){
#if defined(__AVX512F__) && !defined(SCALAR)
    auto u=_mm512_loadu_si512(a),w=_mm512_load_si512(v);
    auto h=_mm512_mul_epi32(u,w);
    h=_mm512_add_epi64(h,_mm512_mul_epi32(_mm512_srli_epi64(u,32),_mm512_srli_epi64(w,32)));
    return _mm512_reduce_add_epi64(h);
#else
    I sum=0;for(int j=0;j<16;j++)sum+=I(a[j])*v[j];
    return sum;
#endif
}
// At each face keep candidates within 6 * cap of its eventual minimum.
// No admissible change of prices can make a discarded candidate necessary.
// For a clipped edge the two nonnegative weights interpolate one interval.
constexpr int G=FACE_GRID;
static_assert(G==96 || G==156);
constexpr int W=G/3, weak_steps=W-1, strong_steps=G-W-1;
struct Node {
    I value;
    int a,b,w;
    Node(I y,int q,int p,int t):value(y),a(q),b(p),w(t){}
};
static std::vector<Node> active[F];
static I cap;
static void capture(int j,I x,int a,int b=-1,int w=0) {
    active[j].emplace_back(x,a,b,w);
}
static I balance(const Graph& g,int rounds) {
    I delta[E][G]={};
    I gain=0;
    for(int pass=0;pass<rounds;pass++) {
        I marginal[E][2][G];
        for(auto &e:marginal)for(auto &s:e)std::fill_n(s,G,2*cap);
        I total=0;
        for(int j=0;j<F;j++) {
            const Face &f=g.face[j];
            I best=INT64_MAX;
            auto shift=[&](int q){
                return f.sign[0]*delta[f.e[0]][q/(G*G)]+f.sign[1]*delta[f.e[1]][q/G%G]+f.sign[2]*delta[f.e[2]][q%G];
            };
            auto cost=[&](const Node &p){
                I s=shift(p.a);
                if(p.b<0)return p.value+s;
                I diff=shift(p.b)-s;
                return p.value+s+I((Wide(diff)*(p.w+(diff<0)))>>16);
            };
            for(auto &p:active[j])best=std::min<I>(best,cost(p));
            assert(-3*cap-10<=best && best<=3*cap);
            total+=best;
            for(auto &p:active[j]){
                I diff=cost(p)-best;
                if(diff>=2*cap)continue;
                int q=p.w<32768?p.a:p.b;
                int indices[3]={q/(G*G),q/G%G,q%G};
                for(int l=0;l<3;l++){
                    auto &v=marginal[f.e[l]][f.sign[l]<0][indices[l]];
                    v=std::min(v,diff);
                }
            }
        }
        gain=std::max(gain,total);
        for(int i=0;i<E;i++)for(int k=0;k<G;k++) {
            I step=(marginal[i][1][k]-marginal[i][0][k])/4;
            delta[i][k]=std::clamp(delta[i][k]+step,-cap,cap);
        }
    }
    return gain;
}
// Product intervals have already been enlarged to the enclosing table nodes.
static int32_t ranges[P][2];
static std::vector<std::array<int32_t,3>> taper;
static void shape() {
    // Replace R on strong edges by R max(0,(.59-t)/.15)^2.
    // Both sides of the contact threshold have their own endpoint.
    assert(tb.n==G && tb.m==(G==96?640:768));
    constexpr I D=1000*strong_steps, loss=(40*352*352*QP+8*D*D-1)/(8*D*D);
    taper.resize(G*G*G);
    for(int q=0;q<G*G*G;q++) {
        const int ijk[3]={q/(G*G),(q/G)%G,q%G};
        for(int a=0;a<3;a++) {
            int k=ijk[a];
            if(k<W) {
                // A product of two linear interpolants differs from the linear
                // interpolant of the product by -s(1-s) times both increments.
                I r=extra[q].val[a], adj=0;
                for(int sign:{-1,1})if(k+sign>=0 && k+sign<W)
                    adj=std::max(adj,std::abs(I(extra[q+sign*(a==0?G*G:a==1?G:1)].val[a])-r));
                I z=(r*(weak_steps-k)*4-adj)/(4*weak_steps)-1;
                assert(std::abs(z)<4*QP);
                taper[q][a]=int32_t(z);
                continue;
            }
            I z=std::max(I(0),150*strong_steps-352*I(k-W)),d=150*strong_steps;
            I v=I(extra[q].val[3+a])*z*z/(d*d)-1;
            if(440*strong_steps+352*(k-W-1)<590*strong_steps)v-=loss;
            assert(std::abs(v)<4*QP);
            extra[q].val[3+a]=int32_t(v);
        }
    }
}
static I minimum(const Graph &g,const Face &face,const int32_t *c,const I h[3][MAX_N]) {
    const auto *a=ranges[g.edge[face.e[0]].p];
    const auto *b=ranges[g.edge[face.e[1]].p];
    const auto *d=ranges[g.edge[face.e[2]].p];
    I best=INT64_MAX;
    int face_id=int(&face-g.face);
    auto &list=active[face_id];
    list.clear();
    const int n=tb.n;
    auto eval=[&](int q,int i,int j,int k)->I{
        const auto &v=tb.nodes[q];
        I y=h[0][i]+h[1][j]+h[2][k]+dot_face(c,v.v);
        for(int r=0;r<6;r++)y+=I(c[16+r])*extra[q].val[r];
        for(int r=0;r<3;r++)y+=I(c[22+r])*taper[q][r];
        return y;
    };
    for(int i=a[0];i<=a[1];i++)for(int j=b[0];j<=b[1];j++) {
        int weak=(i<W)+(j<W);
        if(weak==2)continue;
        int stop=weak?std::max(W,d[0]):d[0];
        for(int k=stop;k<=d[1];k++) {
            int q=(i*n+j)*n+k;
            if(tb.nodes[q].v[12]<0 || allowed[q]!=1)continue;
            I x=eval(q,i,j,k);
            best=std::min(best,x);
            if(cap && x<=best+6*cap+16)capture(face_id,x,q);
        }
    }
    auto inside=[&](int q) {
        const int i=q/(n*n),j=q/n%n,k=q%n;
        return a[0]<=i && i<=a[1] && b[0]<=j && j<=b[1] && d[0]<=k && k<=d[1]
            && (i<W)+(j<W)+(k<W)<=1 && tb.nodes[q].v[12]>=0;
    };
    auto val=[&](int q){return eval(q,q/(n*n),q/n%n,q%n);};
    for(auto k:crosses)if(inside(k.i) && inside(k.j)){
        I x=val(k.i);
        if(!cap && x>=best)continue;
        I y=val(k.j);
        // If y<x the minimum may move to this segment after the shift.
        I r=x+I((Wide(y-x)*(k.t+(y<x)))>>16);
        best=std::min(best,r);
        if(cap && r<=best+6*cap+16)capture(face_id,r,k.i,k.j,k.t);
    }
    if(cap && best<INT64_MAX) {
        size_t used=0;
        for(auto p:list)if(p.value<=best+6*cap+16) {
            p.value-=best;
            list[used++]=p;
        }
        list.erase(list.begin()+used,list.end());
        assert(!list.empty());
    }
    return best;
}
static int32_t add[2*P+1]={};
static I score(const Graph &g,const int32_t *x) {
    // All coefficients here are *integers*, scaled by 2^24, including
    // the three nonnegative budget multipliers (already squared outside).
    I numerator=x[WT+4]; if(numerator<=0)return INT64_MIN;
    Wide total=-(Wide(1676416224)*numerator*QP+9999999)/10000000;
    static_assert(NV==1220);
    assert(tb.n==G);
    for(int j=0;j<NV+3*E;j++)if(std::abs(I(x[j]))>UQ)return INT64_MIN;
    for(int j=0;j<L;j++)total-=I(x[j])*x[j]*(QP/UQ);
    I angles=0;
    for(int i=0;i<N;i++)angles+=x[AL+i];
    total-=2*angles*(tb.pi+(angles>0?2:0));
    I w0=x[WT],w1=x[WT+1],w2=x[WT+2];
    I quality=x[WT+3];
    if(w0<0 || w1<0 || w2<0 || quality<0)return INT64_MIN;
    total-=(10*w0+7*w1+5*w2+8*quality)*QP;
    for(int i=0;i<N;i++){
        I price=x[DG+i];
        total+=(price*(g.deg[i]-(price>=0?6:5))-std::max(I(0),std::abs(price)-quality))*QP;
    }
    I coeff[P][9]={};total+=Wide(add[2*P])*QP;
    for(int e=0;e<E;e++)for(int k=0;k<2;k++){
        int id=HG+6*e+3*k;
        I norm=0; for(int j=id;j<id+3;j++)norm+=I(x[j])*x[j];
        coeff[g.edge[e].opp][7+k]+=ceil_sqrt(norm);
    }
    I edgeval[E][MAX_N]={};
    for(int p=0;p<P;p++) {
        const auto &ij=g.pair[p];
        auto &c=coeff[p];
        c[0]=numerator;
        for(int l=0;l<K;l++){
            I z=0;
            for(int r=R[l];r<R[l+1];r++)z+=I(x[N*r+ij.i])*x[N*r+ij.j];
            c[1+l]=(-2*z)>>24;
        }
        c[1]+=add[p];c[2]+=add[P+p];I size=0;
        for(auto a:c)size+=std::abs(a);
        if(size>24*UQ)return INT64_MIN;
        I price=ij.edge>=0?w0+w1-x[DG+ij.i]-x[DG+ij.j]:2*w0+w1+w2+x[DG+ij.i]+x[DG+ij.j];
        I loss=K*QP+2*size;
        I best=INT64_MAX;
        auto &v=tb.rad[ij.typ];
        assert(0<=ranges[p][0] && ranges[p][0]<=ranges[p][1] && ranges[p][1]<int(v.size()));
        for(int l=ranges[p][0];l<=ranges[p][1];l++){
            I value=price*v[l].tag*QP-loss,err=0;
            for(int j=0;j<9;j++){
                value+=c[j]*v[l].v[j];
                err+=c[j]>=0?c[j]*v[l].dpos[j]:(-c[j])*v[l].dneg[j];
            }
            value-=std::max(I(0),err);
            if(ij.edge>=0){
                if(std::abs(value)>16*Unit)return INT64_MIN;
                edgeval[ij.edge][l]=value>>1;
            }else best=std::min(best,value);
        }
        if(ij.edge<0){assert(best<INT64_MAX);total+=best;}
    }
    for(const auto &face:g.face){
        I h[3][MAX_N];alignas(64) int32_t c[25]={};
        for(int a=0;a<3;a++){
            int e=face.e[a],s=face.sign[a],k=HG+6*e;
            I v=s*I(x[SH+e]);
            for(int i=ranges[g.edge[e].p][0];i<=ranges[g.edge[e].p][1];i++){
                auto &t=tb.rad[18][i];
                h[a][i]=edgeval[e][i]+v*t.shift-2*std::abs(v);
                // These numbers define signed nodal prices. No polynomial
                // interpretation between adjacent nodes is needed.

                I z2=(I(t.shift)*t.shift)>>28,z3=(z2*t.shift)>>28;
                h[a][i]+=s*(I(x[NV+e])*z2+I(x[NV+E+e])*z3);
                if(t.tag){
                    I a0=s*I(x[SW+e]),a1=s*I(x[ST+e]);
                    h[a][i]+=a0*QP+a1*(t.shift+21*QP/100)-3*std::abs(a1);
                }
            }
            assert(extra.size()==tb.nodes.size());
            if(x[DL+e]<0)return INT64_MIN;
            c[16+a]=x[DL+e];assert(x[NV+2*E+e]>=0);c[22+a]=x[NV+2*E+e];
            if(x[OR+e]<0 || (x[OR+e]!=0 && g.pair[g.edge[e].opp].nopp!=1))return INT64_MIN;
            c[19+a]=x[OR+e];
            c[4*a]=x[AL+face.v[a]];
            c[4*a+1]=s*x[k]+x[k+3];
            c[4*a+2]=(a==1?-1:1)*(s*x[k+1]+x[k+4]);
            c[4*a+3]=x[k+2]+s*x[k+5];
            for(int j=0;j<4;j++){
                I z=std::abs(c[4*a+j]);
                c[12+j]-=z;
                total-=2*z;
            }
        }
        // The common nonnegative angle term is separately concave.
        c[12]+=3*std::max(0,std::min({c[0],c[4],c[8]}));
        I s=minimum(g,face,c,h);
        if(s==INT64_MAX)return INT64_MAX; // empty set of admissible vertices
        total+=s;
    }
    if(total<INT64_MIN || total>INT64_MAX)return INT64_MIN;
    return (I)total;
}
}
extern "C" void read_table(const char* path){broad::tb.read(path);}
extern "C" int64_t proof(const unsigned char *key,const int32_t *x,const int32_t *bounds,int cost){
    assert(cost>=0 && cost<=4000);
    broad::cap=(broad::Unit/1000000)*cost;
    std::memcpy(broad::ranges,bounds,sizeof broad::ranges);
    broad::Graph g(key);
    auto base=broad::score(g,x);
    if(!cost || base>0 || base==INT64_MIN)return base;
    return base+broad::balance(g,40);
}
extern "C" void read_boundary(const char* path){broad::boundary(path);}
extern "C" void read_extra(const char* path){broad::load_extra(path);broad::shape();}

extern "C" void price(const int32_t *cost){
    for(int i=0;i<=2*broad::P;i++){
        assert(std::abs(broad::I(cost[i]))<=broad::UQ);
        broad::add[i]=cost[i];
    }
}
