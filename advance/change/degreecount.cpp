#define main count_original
#include "matching.cpp"
#undef main
#include <omp.h>
using H=__uint128_t;
// 21 four-bit digits. The leading bit of each digit is free during the range calculation.
constexpr H units=((H(1)<<84)-1)/15;
struct Bound : Graph {
    H loss[57],gain[57];
    uint64_t sizes[8][6]={},total=0,pure=0;
    H mask(int i){return H(1)<<(4*i);}
    bool valid(H y){
        if(y&(8*units))return false;
        if(((y+4*units)&(8*units))!=8*units)return false;
        // Now each digit is between 4 and 7. Its low bits agree at 4 and 7 only.
        H D=(~(y^(y>>1)))&units;
        return popcount(B(D))+popcount(B(D>>64))<=8;
    }
    void visit(B w,B m,int k,int marks,int *slack,H deg){
        if(valid(deg)){++total;++sizes[k-1-marks][marks];}
        if(k==8)return;
        if(k+marks>10)w=0;
        if(k+marks+1>10||marks==5)m=0;
        for(B z=w|m;z;z&=z-1){
            auto i=countr_zero(z);auto clear=exclude[i];
            if(!--slack[a[i]])clear|=around[a[i]];
            if(!--slack[b[i]])clear|=around[b[i]];
            if((w>>i)&1)visit(w&~clear,m&~clear,k+1,marks,slack,deg-loss[i]);
            if((m>>i)&1)visit(w&~clear,m&~(clear|same[i]),k+1,marks+1,slack,deg+gain[i]);
            ++slack[a[i]];++slack[b[i]];
        }
    }
    void run(){
        int slack[21];H deg=0;
        for(int i=0;i<21;i++){slack[i]=d[i]-3;deg+=mask(i)*d[i];}
        for(int i=0;i<57;i++){loss[i]=mask(a[i])+mask(b[i]);gain[i]=mask(x[i])+mask(y[i]);}
        visit(W,M,1,0,slack,deg);
    }
};
int main(){
    Bound g[25];
    for(int i=0;i<25;i++)g[i].read(cin,i);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<25;i++)g[i].run();
    B s=0,sizes[8][6]={};
    for(int i=0;i<25;i++){
        for(int j=0;j<=7;j++)for(int k=0;k<=5;k++)sizes[j][k]+=g[i].sizes[j][k];
        cout<<i<<" "<<g[i].total<<endl;s+=g[i].total;
    }
    cout<<"Total "<<s<<endl;
    for(int i=0;i<8;i++){
        cout<<"W "<<i;
        for(int j=0;j<6;j++)cout<<" "<<sizes[i][j];
        cout<<endl;
    }
}
