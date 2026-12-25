// Optional larger common subgraph search from the smallest surviving plane map.
#include <iostream>
#include <vector>
#include <algorithm>
#include <array>
using namespace std;
using Graph=array<int,21>;
const int all=(1<<21)-1;
int ord[21],cans[21],prevs[21];
using Perm=array<int,21>;
inline int dc(int i){return __builtin_popcount(i);}
void plan(const Graph& H) {
    for(int k=0,used=0;k<21;k++) {
        int best=-1,x=-1;
        for(int i=0;i<21;i++)if(!(used>>i&1)){
            int q=dc(H[i]&used)*1000+dc(H[i])*20;
            for(int j=H[i];j;j&=j-1)q+=dc(H[__builtin_ctz(j)]);
            if(q>best)x=i,best=q;
        }
        ord[k]=x;prevs[k]=used&H[x];used|=1<<x;
    }
}
bool dfs(const Graph& R,Perm& p,int k,int available){
    if(k==21)return true;
    int x=ord[k],opts=available&cans[x];
    for(int adj=prevs[k];adj;adj&=adj-1)opts&=R[p[__builtin_ctz(adj)]];
    for(;opts;opts&=opts-1){
        int y=__builtin_ctz(opts);
        p[x]=y;
        if(dfs(R,p,k+1,available^(1<<y)))return true;
    }
    return false;
}
bool fit(const Graph& H,const Graph& R,Perm& p) {
    int valid[7]={};
    for(int i=0;i<21;i++){
        int deg=dc(R[i]);
        for(int d=0;d<=deg;d++)valid[d]|=1<<i;
    }
    for(int i=0;i<21;i++){
        int z=valid[dc(H[i])];
        for(int d=5;d<=6;d++){
            int need=0;
            for(int j=H[i];j;j&=j-1)need+=dc(H[__builtin_ctz(j)])>=d;
            for(int k=z;k;k&=k-1){
                int y=__builtin_ctz(k);
                if(dc(R[y]&valid[d])<need)z^=1<<y;
            }
        }
        if(!z)return false;
        cans[i]=z;
    }
    return dfs(R,p,0,all);
}
int main(){
    vector<Graph> A;vector<int> keys;
    int k,n;
    vector<pair<int,int>> del;
    while(cin>>k>>n){
        Graph R={};
        for(int i=0;i<n;i++){
            int a,b;cin>>a>>b;R[a]|=1<<b;R[b]|=1<<a;
            if(A.empty())del.emplace_back(a,b);
        }
        A.push_back(R);keys.push_back(k);
    }
    vector<int> stats(A.size());
    for(int l=0;l<int(del.size());l++)for(int h=l+1;h<int(del.size());h++) {
        auto H=A.front();
        for(int t:{l,h}){
            auto [u,v]=del[t];H[u]^=1<<v;H[v]^=1<<u;
        }
        plan(H);
        vector<Perm> perms(A.size());
        bool ok=true;
        for(int i=0;i<int(A.size());i++){
            if(!fit(H,A[i],perms[i])){ok=false;break;}
            ++stats[i];
        }
        if(ok){
            cout<<l<<" "<<h;
            for(auto &p:perms)for(int v:p)cout<<" "<<v;
            cout<<"\n";
        }
    }
    for(int i=0;i<int(A.size());i++)cerr<<keys[i]<<" "<<stats[i]<<"\n";
}
