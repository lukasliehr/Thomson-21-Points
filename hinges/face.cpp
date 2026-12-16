// Each grid block has twelve signed integers representing
// angle, axial coordinate, transverse coordinate, height in three frames.
// |a|<=4*2^28, |m|<=2*2^24, |h|<=16*2^52.
// All partial sums are at most (12*8 + 3*16) * 2^52.
#include <cstdint>
#include <algorithm>
using I=std::int64_t;
extern "C" I grid(int n,const int32_t *a,const I *h,const int32_t *m) {
    I best=INT64_MAX;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j) {
        I part=h[i]+h[n+j];
        for(int k=0;k<n;++k,a+=12) {
            I x=part+h[2*n+k];
            for(int q=0;q<12;q++)x+=I(m[q])*a[q];
            best=std::min(best,x);
        }
    }
    return best;
}
