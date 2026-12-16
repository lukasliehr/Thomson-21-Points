#include <cstdint>
#include <algorithm>
using I=std::int64_t;
// The finest interval spanning the threshold is included on both sides.
extern "C" void grid_regions(int n,int j0,const int32_t *a,const I *h,const int32_t *m,I *out){
    for(int q=0;q<8;q++)out[q]=INT64_MAX;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j) {
        I part=h[i]+h[n+j];
        I low=INT64_MAX,high=INT64_MAX;
        for(int k=0;k<n;++k,a+=12){
            I x=part+h[2*n+k];
            for(int q=0;q<12;q++)x+=I(m[q])*a[q];
            if(k<=j0+1)low=std::min(low,x);
            if(k>=j0)high=std::min(high,x);
        }
        for(int t=0;t<4;t++){
            if((t&1)?i>j0+1:i<j0)continue;
            if((t&2)?j>j0+1:j<j0)continue;
            out[t]=std::min(out[t],high);
            out[t+4]=std::min(out[t+4],low);
        }
    }
}
