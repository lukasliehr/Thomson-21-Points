#include "graph.hpp"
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
constexpr int MAX_N=128,MAX_R=1024;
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
static I costs[F][8];
static int nf;
static I face_min(int n,const TNode *p,const int32_t *c,const I h[3][MAX_N]) {
    auto &price=costs[nf++];
    for(auto &v:price)v=INT64_MAX;
    auto tag=[n](int q){
        return tb.rad[18][q/(n*n)].tag+2*tb.rad[18][(q/n)%n].tag+4*tb.rad[18][q%n].tag;
    };
    values.resize(n*n*n);int t=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        I partial=h[0][i]+h[1][j];
        for(int k=0;k<n;k++,p++){
            int q=t++;
            values[q]=INT64_MAX;
            if(p->v[12]<0 || !allowed[q])continue;
            values[q]=partial+h[2][k]+dot_face(c,p->v);
            for(int r=0;r<6;r++)values[q]+=I(c[16+r])*extra[q].val[r];
            if(allowed[q]==1){auto &best=price[tag(q)];best=std::min(best,values[q]);}
        }
    }
    for(auto k:crosses) {
        I a=values[k.i],b=values[k.j];assert(tag(k.i)==tag(k.j));auto &best=price[tag(k.i)];
        if(a>=best || b==INT64_MAX)continue;
        best=std::min(best,a+((b-a)>>16)*k.t);
    }
    assert(price[7]==INT64_MAX);
    for(int j=0;j<7;j++)assert(price[j]<INT64_MAX);
    return *std::min_element(price,price+8);
}
static I score(const Graph &g,const int32_t *x) {
    // All coefficients here are *integers*, scaled by 2^24, including
    // the three nonnegative budget multipliers (already squared outside).
    I numerator=x[WT+4]; if(numerator<=0)return INT64_MIN;
    Wide total=-(Wide(1676416224)*numerator*QP+9999999)/10000000;
    for(int j=0;j<NV;j++)if(std::abs(I(x[j]))>UQ)return INT64_MIN;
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
    I coeff[P][9]={};
    for(int e=0;e<E;e++)for(int k=0;k<2;k++){
        int id=HG+6*e+3*k;
        I norm=0; for(int j=id;j<id+3;j++)norm+=I(x[j])*x[j];
        coeff[g.edge[e].opp][7+k]+=ceil_sqrt(norm);
    }
    I edgeval[E][MAX_N];
    for(int p=0;p<P;p++) {
        const auto &ij=g.pair[p];
        auto &c=coeff[p];
        c[0]=numerator;
        for(int l=0;l<K;l++){
            I z=0;
            for(int r=R[l];r<R[l+1];r++)z+=I(x[N*r+ij.i])*x[N*r+ij.j];
            c[1+l]=(-2*z)>>24;
        }
        I size=0;
        for(auto a:c)size+=std::abs(a);
        if(size>24*UQ)return INT64_MIN;
        I price=ij.edge>=0?w0+w1-x[DG+ij.i]-x[DG+ij.j]:2*w0+w1+w2+x[DG+ij.i]+x[DG+ij.j];
        I loss=K*QP+2*size;
        I best=INT64_MAX;
        auto &v=tb.rad[ij.typ];
        for(int l=0;l<(int)v.size();l++){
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
        if(ij.edge<0)total+=best;
    }
    for(const auto &face:g.face){
        I h[3][MAX_N];alignas(64) int32_t c[22]={};
        for(int a=0;a<3;a++){
            int e=face.e[a],s=face.sign[a],k=HG+6*e;
            I v=s*I(x[SH+e]);
            for(int i=0;i<tb.n;i++){
                auto &t=tb.rad[18][i];
                h[a][i]=edgeval[e][i]+v*t.shift-2*std::abs(v);
                if(t.tag){
                    I a0=s*I(x[SW+e]),a1=s*I(x[ST+e]);
                    h[a][i]+=a0*QP+a1*(t.shift+21*QP/100)-3*std::abs(a1);
                }
            }
            assert(extra.size()==tb.nodes.size());
            if(x[DL+e]<0)return INT64_MIN;
            c[16+a]=x[DL+e];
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
        total+=face_min(tb.n,tb.nodes.data(),c,h);
    }
    if(total<INT64_MIN || total>INT64_MAX)return INT64_MIN;
    return (I)total;
}
}
extern "C" void read_table(const char* path){broad::tb.read(path);}
extern "C" int64_t proof(const unsigned char *key,const int32_t *x){
    broad::nf=0;broad::Graph g(key);return broad::score(g,x);
}

extern "C" void read_boundary(const char* path){broad::boundary(path);}

extern "C" void read_extra(const char* path){broad::load_extra(path);}

extern "C" void export_table(int64_t *v){assert(broad::nf==38);std::memcpy(v,broad::costs,sizeof(broad::costs));}
