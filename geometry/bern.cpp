// Directed midpoint de Casteljau checks for two rational polynomials.
// P rounded down, D rounded up. Sufficient: P >= c D for c>=0 in each box.
// C++20 with 64-bit int64_t and compiler support for __int128.
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
#include <algorithm>
#include <stdexcept>
using I=int64_t;
using W=__int128;
using T=std::vector<I>;
struct Node {T p,d;explicit Node(int n):p(n),d(n){}};
static long long nodes=0;
static int n[3],N,deep=0;
static std::vector<Node> stack;
static bool done(const Node& b) {
 I u=0,v=1;
 for(int i=0;i<N;i++) if(b.p[i]<0) {
   if(b.d[i]>=0)return false;
   if(W(-b.p[i])*v>W(-b.d[i])*u){u=-b.p[i];v=-b.d[i];}
 }
 if(u)for(int i=0;i<N;i++)
   if(b.d[i]>0 && W(b.p[i])*v<W(b.d[i])*u)return false;
 return true;
}
static void split(const T &a,T &l,T &r,int axis,I dir){
 int k=n[axis],s=axis==2?1:(axis==1?n[2]:n[1]*n[2]);
 I tmp[56];
 for(int start=0;start<N;start+=k*s)
  for(int j=start;j<start+s;j++){
    for(int i=0;i<k;i++)tmp[i]=a[j+i*s];
    l[j]=tmp[0];r[j+(k-1)*s]=tmp[k-1];
    for(int d=1;d<k;d++){
     for(int i=0;i<k-d;i++)tmp[i]=(tmp[i]+tmp[i+1]+dir)>>1;
     l[j+d*s]=tmp[0];r[j+(k-1-d)*s]=tmp[k-1-d];
    }
  }
}
static void visit(const Node &b,int depth){
 ++nodes;
 deep=std::max(deep,depth);
 if(done(b))return;
 if(depth==54)throw std::runtime_error("unproved box");
 Node &l=stack[2*depth],&r=stack[2*depth+1];
 int a=depth%3;
 split(b.p,l.p,r.p,a,0);split(b.d,l.d,r.d,a,1);
 visit(l,depth+1);visit(r,depth+1);
}
int main(){
 std::ios::sync_with_stdio(false);
 N=1;
 for(int &k:n){if(!(std::cin>>k)||k<2||k>55)return 2;N*=k;}
 Node root(N);
 for(T* t:{&root.p,&root.d})for(I &v:*t)
    if(!(std::cin>>v)||v<-(I(1)<<60)||v>(I(1)<<60))return 3;
 for(int k=0;k<108;k++)stack.emplace_back(N);
 visit(root,0);
 std::cout<<"PASS "<<nodes<<" "<<deep<<"\n";
}
