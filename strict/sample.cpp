// Expose the intervals actually used in the scalar comparison to a rational test.
#include "build/strict.cpp"
extern "C" void sample(int k, double x, double *out) {
    assert(k>=1 && k<=K);
    ac::Radial r{};
    r.c[k]=1;
    auto val=r.val(D(x));
    auto dd=r.deriv2(D(x));
    out[0]=val.l;
    out[1]=val.h;
    out[2]=dd.l;
    out[3]=dd.h;
}
