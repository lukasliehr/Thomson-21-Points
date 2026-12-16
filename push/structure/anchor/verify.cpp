/* Integer box proof of a symmetric polynomial on valid Gram triples.
   The input is created by polynomial.py. x,y,z in [-1,1] map to chord
   lengths (529+271*x)/400. All arithmetic affecting a decision is integer. */
#include <cassert>
#include <cstdlib>
#include <algorithm>
#include <cstdio>
#include <string>
#include <vector>
#include <iostream>
#include <array>
using namespace std;
using Z=__int128_t;
Z absolute(Z a){return a<0?-a:a;}
constexpr int n=60; constexpr Z Q=Z(1)<<35;
constexpr int cells=n*n*n;
using Key=unsigned;
struct Term{int key;Z c;};
using Poly=vector<Term>;
Z C[n][n],tmp[2][cells];
bool used[cells];
unsigned long long nt=0,nn=0,np=0,ng=0;
int maxdepth=0;
int idx(int key,int dim){return dim==0?key%n:dim==1?key/n%n:key/(n*n);}
int inc[3]={1,n,n*n};
struct Box {
    int a[3]={},d[3]={};
    void print()const{
        for(int i=0;i<3;i++)cerr<<a[i]<<"/"<<d[i]<<" ";
        cerr<<endl;
    }
    bool outside()const{
        // Ordered chord lengths r <= s <= t, hence u >= v >= w.
        for(int i=0;i<2;i++)if((static_cast<long long>(a[i])<<d[i+1])>(static_cast<long long>(a[i+1]+1)<<d[i]))return true;
        Z lo[3],hi[3];
        for(int i=0;i<3;i++){
            int u=1<<d[i];
            Z l=258*Z(u)+542*Z(a[i]),h=l+542,den=320000*Z(u)*u;
            if(h*h*2000<417*den)return true;
            hi[i]=Q-l*l*Q/den;
            lo[i]=Q-(h*h*Q+den-1)/den;
        }
        // Tighten by the imposed ordering.
        lo[1]=max(lo[1],lo[2]);lo[0]=max(lo[0],lo[1]);
        hi[1]=min(hi[1],hi[0]);hi[2]=min(hi[2],hi[1]);
        Z best=-Z(2)*Q*Q*Q,b=Z(Q)*Q*Q;
        for(int i=0;i<3;i++){
            if(lo[i]>hi[i])return true;
            Z y=max(max(lo[i],-hi[i]),Z(0));b-=y*y*Q;
        }
        for(Z a:{lo[0],hi[0]})for(Z e:{lo[1],hi[1]})for(Z f:{lo[2],hi[2]})best=max(best,a*e*f);
        return b+2*best<0;
    }
};
bool even(int key){return !((key|key/n|key/(n*n))&1);}
void prove(const Poly&P,const Box&B,int depth){
    ++nn;
    if((nn%1000000)==0)cerr<<"nodes "<<nn<<" products "<<nt<<" depth "<<maxdepth<<"\n";
    if(B.outside()){ng++;return;}
    Z m=0,r=0;
    for(auto [key,c]:P) {
        if(!key)m+=c;
        else if(c<0||!even(key))r+=absolute(c);
    }
    if(m>r){np++;return;}
    if(depth>70){
        cerr<<"FAIL at depth "<<depth<<" terms "<<P.size()<<" m "<<double(m)<<" r "<<double(r)<<" "; B.print();exit(1);
    }
    maxdepth=max(maxdepth,depth);
    int h=depth%3;
    vector<int>keys;keys.reserve(2*P.size());
    for(auto [key,c]:P){
        int i=idx(key,h);
        nt+=i+1;
        for(int j=0;j<=i;j++){
            int u=key-(i-j)*inc[h];
            if(!used[u]){used[u]=true;keys.push_back(u);}
            auto mul=[&](Z value){
                if(absolute(value)<(Z(1)<<65))return (value*C[i][j])>>i;
                Z hi=value>>i;
                Z lo=value-hi*(Z(1)<<i);
                return hi*C[i][j]+((lo*C[i][j])>>i);
            };
            tmp[0][u]+=mul((i-j)%2?-c:c);
            tmp[1][u]+=mul(c);
        }
    }
    Poly H[2];Z lost[2]={};
    H[0].reserve(P.size());H[1].reserve(P.size());
    for(int key:keys){
        used[key]=false;
        for(int s=0;s<2;s++){
            Z c=tmp[s][key];tmp[s][key]=0;
            if(absolute(c)<=32&&key)lost[s]+=absolute(c);
            else H[s].push_back({key,c});
        }
    }
    for(int s=0;s<2;s++){
        // Each rounded term loses at most one unit times a monomial of magnitude <=1.
        Z err=lost[s];
        for(auto t:P)err+=idx(t.key,h)+1;
        bool found=false;
        for(auto &t:H[s])if(!t.key){t.c-=err;found=true;break;}
        if(!found)H[s].push_back({0,-err});
        Box A=B;A.a[h]=2*A.a[h]+s;A.d[h]++;
        prove(H[s],A,depth+1);
    }
}
int main(){
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)C[i][j]=j==0||j==i?1:C[i-1][j]+C[i-1][j-1];
    Poly p;
    int m;cin>>m;assert(m>0&&m<cells);
    Z total=0;
    for(int a=0;a<m;a++){
        int i,j,k;string t;cin>>i>>j>>k>>t;
        assert(0<=i&&i<n&&0<=j&&j<n&&0<=k&&k<n);
        Z c=0;
        for(char b:t)if(b!='-'){assert(b>='0'&&b<='9'&&c<(Z(1)<<100));c=c*10+b-'0';}
        if(t[0]=='-')c=-c;
        p.push_back({i+n*j+n*n*k,c});total+=absolute(c);
    }
    assert(cin&&total<(Z(1)<<100));
    // Duplicating the constant here is harmless. Merge it before splitting.
    p.push_back({0,-m});
    prove(p,Box(),0);
    cout<<"SUCCESS. Nodes "<<nn<<" certified "<<np<<" outside "<<ng<<" max_depth "<<maxdepth<<" products "<<nt<<endl;
}
