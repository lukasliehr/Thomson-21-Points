// Count a superset of possible decorations. A bit represents the edge shared by two faces.
#include <bit>
#include <cstdint>
#include <array>
#include <iostream>
#include <cassert>
#include <iomanip>
#include <fstream>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using B=uint64_t;
struct Graph{
    B exclude[57],same[57],around[21]{},W,M;
    int x[57],y[57],index[21][21]{},a[57],b[57],d[21]{};
    B take(int j)const{return 1ULL<<j;}
    void read(istream&f,int expect){
        string s;int id;
        assert(f>>id>>s>>W>>M);
        assert(id==expect && s.size()==36 && s[0]=='T' && ((W|M)>>57)==0);
        unsigned g[21]={};
        for(int j=0,k=0;j<21;j++)for(int i=0;i<j;i++,k++){
            int h=s[1+k/6]-63;assert(h>=0 && h<64);
            if((h>>(5-k%6))&1){g[i]|=1u<<j;g[j]|=1u<<i;}
        }
        int e=0;
        for(int i=0;i<21;i++){
            d[i]=popcount(g[i]);
            assert(d[i]>=4&&d[i]<=7);
            for(int j=i+1;j<21;j++)if((g[i]>>j)&1){
                assert(e<57);a[e]=i;b[e]=j;index[i][j]=index[j][i]=e;
                around[i]|=take(e);around[j]|=take(e);
                unsigned z=g[i]&g[j];assert(popcount(z)==2);
                x[e]=countr_zero(z);y[e]=countr_zero(z&(z-1));
                assert(!(g[x[e]]>>y[e]&1));e++;
            }
        }
        assert(e==57);
        for(int i=0;i<57;i++){
            // Exclude the selected edge and all edges that precede it in the recursion.
            exclude[i]=(1ULL<<(i+1))-1;
            for(int u:{a[i],b[i]})for(int v:{x[i],y[i]})exclude[i]|=take(index[u][v]);
            same[i]=0;for(int j=i+1;j<57;j++)if(x[i]==x[j]&&y[i]==y[j])same[i]|=take(j);
        }
    }
    template<bool degrees> void count(B w,B m,int k,int marks,int *slack,B &tot){
        // k-1 links have already been selected.
        ++tot;
        if(k>7)return;
        if(k+marks>10)w=0;
        if(k+marks+1>10||marks==5)m=0;
        if(k==7){tot+=popcount(w)+popcount(m);return;}
        for(B mask=w|m;mask;mask&=mask-1){
            int i=countr_zero(mask);
            B clear=exclude[i];
            if constexpr(degrees){
                if(!--slack[a[i]])clear|=around[a[i]];
                if(!--slack[b[i]])clear|=around[b[i]];
            }
            if((w>>i)&1)count<degrees>(w&~clear,m&~clear,k+1,marks,slack,tot);
            if((m>>i)&1)count<degrees>(w&~clear,m&~(clear|same[i]),k+1,marks+1,slack,tot);
            if constexpr(degrees){++slack[a[i]];++slack[b[i]];}
        }
    }
    B score(B w,B m,bool degrees){
        B tot=0;int slack[21];for(int j=0;j<21;j++)slack[j]=d[j]-3;
        if(degrees)count<true>(w,m,1,0,slack,tot);
        else count<false>(w,m,1,0,slack,tot);
        return tot;
    }
};
int main(){
    B T=0,R=0,S=0,all=(1ULL<<57)-1;
    for(int j=0;j<25;j++){
        Graph g;g.read(cin,j);
        B p=g.score(all,all,true),q=g.score(g.W,g.M,true),z=g.score(g.W,g.M,false);
        assert(q<=z&&q<=p);
        cout<<j<<" "<<popcount(g.W)<<" "<<popcount(g.M)<<" "<<p<<" "<<z<<" "<<q<<endl;
        T+=p;R+=q;S+=z;
    }
    cout<<"Total "<<T<<" "<<S<<" "<<R<<endl;
    return 0;
}
