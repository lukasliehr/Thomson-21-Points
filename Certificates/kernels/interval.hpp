// Interval arithmetic with IEEE double precision numbers in rounding to nearest. The result of every
// operation is widened by (1+|x|) 2^-50, which is more than the rounding error of the operation.
#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <limits>
#include <cfenv>
#ifdef __FAST_MATH__
#error Fast math is for proposals only.
#endif
#ifdef NDEBUG
#error Enable assertions.
#endif
namespace iq {
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double) == 8);
inline double err(double x) { return (1 + std::abs(x)) * 0x1p-50; }
inline double down(double x) { return x - err(x); }
inline double up(double x) { return x + err(x); }
struct D {
    double l, h;
    D() : l(0), h(0) {}
    D(double x) : l(x), h(x) {}
    D(double x, double y) : l(x), h(y) {}
    D operator-() const { return {-h, -l}; }
    D &operator+=(D b);
    D &operator-=(D b);
    double mag() const { return std::max(-l, h); }
};
inline D operator+(D a, D b) { return {down(a.l + b.l), up(a.h + b.h)}; }
inline D operator-(D a, D b) { return a + -b; }
inline D &D::operator+=(D b) { return *this = *this + b; }
inline D &D::operator-=(D b) { return *this = *this - b; }
inline D operator*(D a, D b) {
    double p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, s = a.h * b.h;
    return {down(std::min(std::min(p, q), std::min(r, s))),
            up(std::max(std::max(p, q), std::max(r, s)))};
}
inline D operator*(double a, D b) {
    return a >= 0 ? D(down(a * b.l), up(a * b.h)) : D(down(a * b.h), up(a * b.l));
}
inline D operator*(D a, double b) { return b * a; }
inline D inv(D a) {
    assert(a.l > 0);
    return {down(1 / a.h), up(1 / a.l)};
}
inline D operator/(D a, D b) { return a * inv(b); }
inline D operator/(D a, double b) {
    assert(b > 0);
    return {down(a.l / b), up(a.h / b)};
}
inline D sq(D a) {
    return {a.l > 0 ? down(a.l * a.l) : a.h < 0 ? down(a.h * a.h) : 0., up(a.mag() * a.mag())};
}
inline D root(D a) {
    assert(a.l > 0);
    return {down(std::sqrt(a.l)), up(std::sqrt(a.h))};
}
inline D pos(D a) { return {std::max(0., a.l), std::max(0., a.h)}; }
inline D widen(D a, double e) { return {down(a.l - e), up(a.h + e)}; }
inline D pi() { return {0x1.921fb54442d17p+1, 0x1.921fb54442d19p+1}; }
inline D angle(D z, D det) {
    D q = z / (det + root(sq(det) + sq(z)));
    q = q / (1 + root(1 + sq(q)));
    q = q / (1 + root(1 + sq(q)));
    assert(q.mag() < .2);
    D x = sq(q), v(0);
    for (int k = 11; k >= 0; k--)
        v = D(1) / (2 * k + 1.) - x * v;
    return widen(.5 * pi() - 8 * q * v, 1e-16);
}
} // namespace iq
