#include "graph.hpp"
#include <fstream>
#include <string>
#include <iostream>
#include <cstring>
#include <ctime>
using namespace broad;
using namespace std;
using Long=int64_t;
struct Cube {
    Long k,w,b,v[5];
    vector<int32_t> t;
    explicit Cube(const char*path){
        ifstream f(path,ios::binary);
        Long h[8];
        assert(f.read((char*)h,sizeof h));
        k=h[0];w=h[1];b=h[2];copy(h+3,h+8,v);
        assert(k>=4 && k<=32 && w>0 && w<k);
        for(int j=2;j<8;j++)assert(h[j]>=-1000000000000LL && h[j]<=1000000000000LL);
        t.resize(125*k*k*k);
        assert(f.read((char*)t.data(),t.size()*4) && f.peek()==EOF);
        for(int a:t)assert(a>=0 && a<=900000000);
    }
};
static bool bad(const Graph&g){
    unsigned adj[21]={};
    for(auto &p:g.pair)if(p.edge>=0){adj[p.i]|=1u<<p.j;adj[p.j]|=1u<<p.i;}
    for(auto &p:g.pair){
        if(p.c>=5)return true;
        if(p.c>=3){
            unsigned bits=adj[p.i]&adj[p.j];
            int i=0;
            for(unsigned a=bits;a;a&=a-1)i+=!(adj[__builtin_ctz(a)]&bits);
            if(i>=3)return true;
        }
    }
    return false;
}
template<int M> static inline int profile(const int32_t *p,const int *a,const int *b,const int*c,int *u,int *v,int *w){
    constexpr int high=1500000000;
    for(int i=0;i<M;i++)w[i]=v[i]=high;
    int total=high;
    for(int i=0;i<M;i++){
        int r=high;
        for(int j=0;j<M;j++){
            int h=a[i]+b[j],s=high;
            for(int k=0;k<M;k++){
                int z=p[k]+h+c[k];
                w[k]=min(w[k],z);
                s=min(s,z);
            }
            p+=M;
            v[j]=min(v[j],s);
            r=min(r,s);
        }
        total=min(total,r);u[i]=r;
    }
    return total;
}
template<int M> int solve(const Graph &g,const Cube&cube,int steps,int damping,Long *stats){
    assert(cube.k==M);
    const int32_t *prices[F];
    Long base=cube.b;
    for(int i=0;i<N;i++)base+=cube.v[g.deg[i]-4];
    for(int j=0;j<F;j++){
        int d=0;
        for(int i:g.face[j].v)d=5*d+g.deg[i]-4;
        prices[j]=cube.t.data()+M*M*M*d;
    }
    alignas(64) int add[2][E][M]={},marg[2][E][M];
    Long best=INT64_MIN;
    for(int s=0;s<=steps;s++){
        Long b=base;
        for(int j=0;j<F;j++){
            const auto &h=g.face[j];
            int x=h.e[0],y=h.e[1],z=h.e[2],i=h.sign[0]<0,r=h.sign[1]<0,l=h.sign[2]<0;
            b+=profile<M>(prices[j],add[i][x],add[r][y],add[l][z],marg[i][x],marg[r][y],marg[l][z]);
        }
        best=max(best,b);
        stats[s]=best;
        if(best>0)return s;
        if(s==steps)break;
        for(int i=0;i<E;i++){
            int mn[2];
            for(int j=0;j<2;j++)mn[j]=*min_element(marg[j][i],marg[j][i]+M);
            for(int k=0;k<M;k++){
                Long diff=Long(marg[1][i][k])-mn[1]-marg[0][i][k]+mn[0];
                Long q=add[0][i][k]+diff*damping/100;
                add[0][i][k]=clamp<Long>(q,-100000000,100000000);
                add[1][i][k]=-add[0][i][k];
            }
        }
    }
    return steps+1;
}
int main(int argc,char **argv){
    assert(argc>=6);
    Cube c(argv[1]);int steps=stoi(argv[4]),damp=stoi(argv[5]);assert(steps>=0 && steps<=40 && damp>=0 && damp<=100);
    ifstream f(argv[2],ios::binary);assert(f.good());
    ofstream out(argv[3],ios::binary);assert(out.good());int m=0,ct[50]={},back=0;
    Long h[50];
    unsigned char buf[37];
    clock_t t=clock();
    while(f.read((char*)buf,37)){
        ++m;
        Graph g(buf);
        if(bad(g)){back++;continue;}
        int ans=-1;
        #define CASE(size) if(c.k==size)ans=solve<size>(g,c,steps,damp,h)
        CASE(8);CASE(12);CASE(16);CASE(20);CASE(24);
        assert(ans>=0);
        ++ct[ans];
        if(ans==steps+1)out.write((char*)buf,37);
    }
    assert(f.eof() && f.gcount()==0);out.close();assert(out.good());
    cout<<argv[2]<<" dimension "<<c.k<<" steps "<<steps<<" damp "<<damp<<" n "<<m<<" common "<<back<<" passed";
    for(int k=0;k<=steps;k++)cout<<" "<<ct[k];
    cout<<" open "<<ct[steps+1]<<" CPU "<<(clock()-t)*1./CLOCKS_PER_SEC<<" s"<<endl;
}
