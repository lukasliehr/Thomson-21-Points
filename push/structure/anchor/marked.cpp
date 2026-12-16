// Exact lower bound for P + Q sqrt(D) where D>=0. Input consists of tensor
// Bernstein lower coefficients P,Q and upper/lower coefficients of D.
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <iostream>
#include <algorithm>
#include <memory>
#include <vector>
#include <stdexcept>
using I=int64_t;
using W=__int128;
using T=std::vector<I>;
int n; constexpr int L=5;
I unit=I(1)<<30;
I nodes=0;
constexpr int depthlim=44;
struct Box { T p,q,lo,hi; Box():p(L*n*n),q(L*n*n),lo(L*n*n),hi(L*n*n){} };
std::vector<std::unique_ptr<Box>> work;
I root(I d) {
    if(d<=0) return 0;
    W r=W(d)*unit;
    I t=std::sqrt((double)r);
    while(W(t)*t>r)--t;
    while(W(t+1)*(t+1)<=r)++t;
    return t;
}
bool positive(const Box& b) {
    I hi=*std::max_element(b.hi.begin(),b.hi.end());
    if(hi<0)return true;
    I lo=*std::min_element(b.lo.begin(),b.lo.end());
    I l=root(lo), u=root(hi)+1;
    auto test=[&](I lambda)->bool {
        // For lambda>0 use the secant lower bound on sqrt(D).
        // For lambda<0 use the tangent upper bound at (l+u)/2.
        // G,Q carry a common dyadic scale. D,l,u carry unit=2^30.
        for(int i=0;i<L*n*n;i++){
            W v=W(b.p[i])*unit+W(b.q[i]-lambda)*(b.q[i]>=lambda?l:u);
            W w=lambda>=0 ? W(b.lo[i])*unit+W(l)*u : W(b.hi[i])*unit+(W(l+u)*(l+u)+3)/4;
            if(v*(l+u)+W(lambda)*w<0)return false;
        }
        return true;
    };
    if(test(0))return true;
    return test(b.q[(L*n*n)/2]);
}
template<int up> void split(const T &x,T &l,T &r,int stride) {
    I t[128];
    if(!stride){
        for(int i=0;i<n*n;i++){
            for(int j=0;j<L;j++)t[j]=x[i+j*n*n];
            for(int k=0;k<L;k++){
                l[i+k*n*n]=t[0];r[i+(L-1-k)*n*n]=t[L-1-k];
                for(int j=0;j<L-1-k;j++)t[j]=(t[j]+t[j+1]+up)>>1;
            }
        }
        return;
    }
    for(int layer=0;layer<L;layer++)for(int j=0;j<n;j++){
        int start=layer*n*n+(stride==1?n*j:j);
        for(int i=0;i<n;i++)t[i]=x[start+i*stride];
        for(int k=0;k<n;k++){
            l[start+k*stride]=t[0];
            r[start+(n-1-k)*stride]=t[n-1-k];
            for(int i=0;i<n-1-k;i++)t[i]=(t[i]+t[i+1]+up)>>1;
        }
    }
}
bool check(const Box& b,int depth) {
    ++nodes;
    if(positive(b))return true;
    if(depth==depthlim)return false;
    auto &l=*work[2*depth],&r=*work[2*depth+1];
    int s=depth>=8 && depth%5==3 ? 0 : (depth%2)?n:1;
    split<0>(b.p,l.p,r.p,s);split<0>(b.q,l.q,r.q,s);
    split<0>(b.lo,l.lo,r.lo,s);split<1>(b.hi,l.hi,r.hi,s);
    return check(l,depth+1)&&check(r,depth+1);
}
int main(){
    std::ios::sync_with_stdio(false);
    if(!(std::cin>>n)||n<2||n>128)return 2;
    Box b;
    for(T* p:{&b.p,&b.q,&b.lo,&b.hi})for(auto &u:*p) {
        I lim=(p==&b.p||p==&b.q)?(I(1)<<57):(I(1)<<34);
        if(!(std::cin>>u)||u< -lim||u>lim)return 3;
    }
    for(int i=0;i<2*depthlim;i++)work.emplace_back(new Box);
    bool ok=check(b,0);
    std::cout<<(ok?"PASS ":"UNPROVED ")<<nodes<<'\n';
    return ok?0:1;
}
