/* A lower bound for a polynomial P on the part of the cube [0,1]^3 where D >= 0.

   Input:  the numbers of coefficients in the three variables, then the Bernstein coefficients of P, rounded down to
           integers, and those of D, rounded up.
   Output: an integer l >= 0 with P >= -l where D >= 0, and the number of boxes.

   A box is accepted if P + l - c D has only nonnegative coefficients for some rational number c >= 0. Otherwise it is
   halved, with the midpoints rounded in the same directions. At the last depth l is increased. C++20: >> rounds down. */
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using I = int64_t;
using Wide = __int128;
using Tensor = std::vector<I>;
struct Box { Tensor p, d; explicit Box(int size) : p(size), d(size) {} };
constexpr int maxdepth = 45;
int n[3], N;
I loss = 0, boxes = 0;
std::vector<Box> work;

bool accepted(const Box &b) {
    I u = 0, v = 1;  // c = u/v
    for (int i = 0; i < N; i++) {
        I a = b.p[i] + loss, d = b.d[i];
        if (a >= 0) continue;
        if (d >= 0) return false;
        if (Wide(a) * v < Wide(d) * u) { u = -a; v = -d; }
    }
    if (u) for (int i = 0; i < N; i++)
        if (b.d[i] > 0 && Wide(b.p[i] + loss) * v < Wide(u) * b.d[i]) return false;
    return true;
}

template <int up> void halve(const Tensor &x, Tensor &l, Tensor &r, int axis) {
    const int k = n[axis], s = axis == 0 ? n[1] * n[2] : axis == 1 ? n[2] : 1;
    I t[64];
    for (int base = 0; base < N; base += k * s) for (int b = base; b < base + s; b++) {
        for (int j = 0; j < k; j++) t[j] = x[b + j * s];
        for (int m = 0; m < k; m++) {
            l[b + m * s] = t[0];
            r[b + (k - 1 - m) * s] = t[k - 1 - m];
            for (int j = 0; j < k - 1 - m; j++) t[j] = (t[j] + t[j + 1] + up) >> 1;
        }
    }
}

void check(const Box &b, int depth) {
    ++boxes;
    if (accepted(b)) return;
    if (depth == maxdepth) {  // the upper end always gives a proof
        I lo = loss, hi = std::max(loss, -*std::min_element(b.p.begin(), b.p.end()));
        while (hi - lo > 16384) {
            loss = lo + (hi - lo) / 2;
            (accepted(b) ? hi : lo) = loss;
        }
        loss = hi;
        return;
    }
    Box &left = work[2 * depth], &right = work[2 * depth + 1];
    halve<0>(b.p, left.p, right.p, depth % 3);
    halve<1>(b.d, left.d, right.d, depth % 3);
    check(left, depth + 1);
    check(right, depth + 1);
}

int main() {
    std::ios::sync_with_stdio(false);
    N = 1;
    for (int &k : n) {
        if (!(std::cin >> k) || k < 1 || k > 64) return 2;
        N *= k;
    }
    Box start(N);
    for (Tensor *t : {&start.p, &start.d}) for (I &v : *t)
        if (!(std::cin >> v) || v < -(I(1) << 61) || v > (I(1) << 61)) return 3;
    for (int i = 0; i < 2 * maxdepth; i++) work.emplace_back(N);
    check(start, 0);
    std::cout << loss << " " << boxes << "\n";
}
