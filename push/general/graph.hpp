#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <vector>
#include <cstdio>
#ifdef NDEBUG
#error Enable assertions
#endif
namespace broad {
constexpr int N=21, E=57, F=38, P=210, K=10;
constexpr int R[]={0,9,15,21,26,30,34,37,40,42,44};
constexpr int L=R[K]*N, AL=L, SH=AL+N, HG=SH+E, DG=HG+6*E, CW=DG+N, WT=CW+N, SW=WT+5, ST=SW+E, Q2=ST+E,Q3=Q2+E,NV=Q3+E;
constexpr int EDGE=18;
struct Pair {int i,j,c,typ,edge,nopp;};
struct Face {int v[3],e[3],sign[3];};
struct Edge {int p,opp,face[2],vertex[2];};
struct Graph {
    Pair pair[P];Face face[F];Edge edge[E];
    int deg[N],id[N][N];
    Graph(const unsigned char* raw) {
        assert(raw[0]==84 && raw[36]==10);
        uint32_t a[N]={};
        for(int i=1,z=0;i<N;i++)for(int j=0;j<i;j++,z++){
            int b=raw[1+z/6]-63;assert(0<=b && b<64);
            if((b>>(5-z%6))&1) {a[i]|=1u<<j;a[j]|=1u<<i;}
        }
        int en=0,pn=0,fn=0;
        for(int i=0;i<N;i++){
            deg[i]=__builtin_popcount(a[i]);assert(4<=deg[i] && deg[i]<=8);
            for(int j=i+1;j<N;j++){
                bool e=(a[i]>>j)&1;int c=__builtin_popcount(a[i]&a[j]); assert(c<=8);
                id[i][j]=id[j][i]=pn;
                pair[pn]={i,j,c,e?EDGE:c,e?en:-1,0};
                if(e){assert(en<E && c==2); edge[en++].p=pn;}
                pn++;
            }
        }
        assert(en==E && pn==P);int occ[E]={};
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if((a[i]>>j)&1)for(int k=j+1;k<N;k++)if((a[i]&a[j])>>k&1){
            assert(fn<F);
            auto &t=face[fn];t.v[0]=i;t.v[1]=j;t.v[2]=k;
            for(int l=0;l<3;l++) {
                int p=id[t.v[(l+1)%3]][t.v[(l+2)%3]];
                int h=t.e[l]=pair[p].edge;
                assert(h>=0 && occ[h]<2);
                edge[h].vertex[occ[h]]=t.v[l];
                edge[h].face[occ[h]]=fn;
                t.sign[l]=1-2*occ[h]++;
            }
            fn++;
        }
        assert(fn==F);
        for(int h=0;h<E;h++) {
            assert(occ[h]==2);
            auto &z=edge[h];assert(z.vertex[0]!=z.vertex[1]);
            auto &p=pair[z.opp=id[z.vertex[0]][z.vertex[1]]];
            assert(p.edge<0 && p.c>=2);
            ++p.nopp;p.typ=9+p.c;
        }
    }
};
}
