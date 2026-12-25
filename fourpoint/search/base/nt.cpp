#include <algorithm>
#include <vector>
#include <cmath>
#include <cstdint>
using namespace std;
// rows of B represent the svec of the constraints derivative. Scatter B^T(D kron D) B.
extern "C" int accumulate(int nb, const int *dim, const int *order, const int *offs, const int *id,
                          const int *indptr, const int *col, const double *value,
                          const double *scale, double *dest) {
    vector<double> X, tmp, row, fac;
    vector<int> prev;
    for (int blk = 0; blk < nb; blk++) {
        int n = dim[blk], p = n * (n + 1) / 2, w = order[blk], pos = offs[blk];
        int first = id[blk];
        const double *D = scale;
        scale += n * n;
        int sta = indptr[first], last = indptr[first + p];
        if (!w || sta == last)
            continue;
        int nloc = 0;
        prev.resize(w);
        fill(prev.begin(), prev.end(), -1);
        vector<int> hit;
        for (int q = sta; q < last; q++) {
            int j = col[q];
            if (j < 0 || j >= w)
                return 1;
            if (prev[j] == -1) {
                prev[j] = nloc++;
                hit.push_back(j);
            }
        }
        const int stride = (p + 7) & ~7;
        X.resize(nloc * stride);
        fill(X.begin(), X.end(), 0.0);
        row.resize(stride);
        fac.resize(p);
        for (int j = 0; j < n; j++)
            for (int i = 0; i <= j; i++)
                fac[j * (j + 1) / 2 + i] = (i == j) ? 1.0 : sqrt(2.);
        for (int j = 0, s = 0; j < n; j++)
            for (int i = 0; i <= j; i++, s++) {
                if (indptr[first + s] == indptr[first + s + 1])
                    continue;
                const double *a = D + i * n;
                const double *b = D + j * n;
                for (int k = 0; k < n; k++) {
                    int t = k * (k + 1) / 2;
                    double u = a[k], v = b[k];
                    for (int l = 0; l <= k; l++)
                        row[t + l] = v * a[l] + u * b[l];
                }
                for (int t = 0; t < p; t++)
                    row[t] *= .5 * fac[t] * fac[s];
                for (int q = indptr[first + s]; q < indptr[first + s + 1]; q++) {
                    double c = value[q];
                    double *ar = X.data() + prev[col[q]] * stride;
                    for (int t = 0; t < p; t++)
                        ar[t] += row[t] * c;
                }
            }
        tmp.resize(nloc);
        for (int r = 0; r < nloc; r++) {
            fill(tmp.begin(), tmp.end(), 0.0);
            const double *xr = X.data() + r * stride;
            for (int s = 0; s < p; s++) {
                double z = xr[s];
                for (int q = indptr[first + s]; q < indptr[first + s + 1]; q++)
                    tmp[prev[col[q]]] += z * value[q];
            }
            double *base = dest + pos + hit[r] * w;
            for (int j = 0; j < nloc; j++)
                base[hit[j]] += tmp[j];
        }
    }
    return 0;
}
