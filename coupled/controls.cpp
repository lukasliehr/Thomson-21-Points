// Sample the production expressions on point inputs for independent checks.
#include "adapt.cpp"
extern "C" void sample(const double *x, const double *c, int weak, int lifted, double *out) {
    using namespace ac;
    Radial fun[3];
    Triangle T;
    T.lift = lifted;
    D p[3];
    for (int i = 0; i < 3; i++) {
        auto &r = fun[i];
        p[i] = r.H = r.L = x[i];
        for (auto &v : r.c)
            v = *c++;
        for (auto &v : r.transfer)
            v = *c++;
        T.r[i] = &r;
        T.sign[i] = i == 1 ? -1 : 1;
        T.ang[i] = *c++;
        for (auto &v : T.c[i])
            v = *c++;
        T.weakside[i] = i == weak;
        for (auto &v : T.weak[i])
            v = *c++;
        T.strong[i] = *c++;
    }
    for (auto &v : T.ref)
        v = *c++;
    for (int i = 0; i < 6; i++)
        for (int j = i; j < 6; j++)
            T.mat[j][i] = T.mat[i][j] = *c++;
    cache[0] = Vertex{};
    out[0] = T.vertex(0, 0, 0).val;
    for (int i = 0; i < 3; i++) {
        D width[3];
        width[i] = 1;
        out[i + 1] = 8 * T.curvature(p, width, determinant(p)).h;
    }
    auto &r = fun[0];
    r.curved = true;
    r.sign1 = c[0];
    r.sign2 = c[1];
    out[4] = r.val(p[0]).l;
    out[5] = r.deriv2(p[0]).h;
}
