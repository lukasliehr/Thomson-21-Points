// Minimum of a sampled angular face residual in units 2^-54.
// Three edge values have magnitude <= 16 each, three multipliers <= 1,
// and angles <= 4. Thus the sum has magnitude <= 60 < 2^9.
#include <cstdint>
#include <algorithm>
using I = std::int64_t;
extern "C" I face_min(int n,const I *a,const I *h,const I *v) {
    I best=INT64_MAX;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j) {
        I part=h[i]+h[n+j];
        for(int k=0;k<n;++k) {
            I x=part+h[2*n+k]+v[0]*a[(i*n+j)*n+k]+v[1]*a[(j*n+k)*n+i]+v[2]*a[(k*n+i)*n+j];
            best=std::min(best,x);
        }
    }
    return best;
}
