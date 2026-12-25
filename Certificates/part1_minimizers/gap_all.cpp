/* A symmetric polynomial p(x,y,z) with integer coefficients is nonnegative for all triples of products.

   Input:  the number of terms, then the exponents and the coefficient of each term. The coefficients were rounded down.
           The chords (529 + 271 x)/400 with x in [-1,1] belong to the products 1 - chord^2/2.
   Output: the number of boxes.

   On a box p is written in coordinates in [-1,1]. It is positive if the constant term is larger than the sum of the
   absolute values of the other terms, where terms with a positive coefficient and even exponents may be omitted. Boxes
   without ordered chords r <= s <= t or without a possible triple are skipped. */
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using Z = __int128_t;
constexpr int n = 60, cells = n * n * n, stride[3] = {1, n, n * n};
constexpr Z UNIT = Z(1) << 35;
struct Term { int key; Z c; };  // key = i + n j + n^2 k for the exponents i, j, k
using Poly = std::vector<Term>;
Z choose[n][n], sums[2][cells];
bool used[cells];
long long boxes = 0;

Z absolute(Z a) { return a < 0 ? -a : a; }
int exponent(int key, int axis) { return key / stride[axis] % n; }
bool even(int key) { return !((key | key / n | key / (n * n)) & 1); }

struct Box {  // the coordinate i lies in [-1,1] 2^-d[i], shifted by a[i] steps
    int a[3] = {}, d[3] = {};
    bool impossible() const {
        for (int i = 0; i < 2; i++)
            if ((static_cast<long long>(a[i]) << d[i + 1]) > (static_cast<long long>(a[i + 1] + 1) << d[i])) return true;
        Z lo[3], hi[3];  // bounds for the products
        for (int i = 0; i < 3; i++) {
            const Z u = Z(1) << d[i], l = 258 * u + 542 * Z(a[i]), h = l + 542, den = 320000 * u * u;  // chord = l/(400 u)
            if (h * h * 2000 < 417 * den) return true;  // the product is above .7915
            hi[i] = UNIT - l * l * UNIT / den;
            lo[i] = UNIT - (h * h * UNIT + den - 1) / den;
        }
        lo[1] = std::max(lo[1], lo[2]); lo[0] = std::max(lo[0], lo[1]);
        hi[1] = std::min(hi[1], hi[0]); hi[2] = std::min(hi[2], hi[1]);
        Z best = -2 * UNIT * UNIT * UNIT, b = UNIT * UNIT * UNIT;
        for (int i = 0; i < 3; i++) {
            if (lo[i] > hi[i]) return true;
            const Z y = std::max(std::max(lo[i], -hi[i]), Z(0));
            b -= y * y * UNIT;
        }
        for (Z x : {lo[0], hi[0]}) for (Z y : {lo[1], hi[1]}) for (Z z : {lo[2], hi[2]}) best = std::max(best, x * y * z);
        return b + 2 * best < 0;  // the Gram determinant is negative
    }
};

Z times(Z value, Z factor, int shift) {  // a lower bound for value * factor / 2^shift, less than 1 below it
    if (absolute(value) < (Z(1) << 65)) return (value * factor) >> shift;
    const Z high = value >> shift, low = value - high * (Z(1) << shift);
    return high * factor + ((low * factor) >> shift);
}

void prove(const Poly &p, const Box &box, int depth) {
    ++boxes;
    if (box.impossible()) return;
    Z constant = 0, rest = 0;
    for (auto [key, c] : p) {
        if (!key) constant += c;
        else if (c < 0 || !even(key)) rest += absolute(c);
    }
    if (constant > rest) return;
    if (depth > 70) { std::cerr << "not positive\n"; std::exit(1); }
    const int axis = depth % 3;
    std::vector<int> keys;
    for (auto [key, c] : p) {  // substitute x = (x' - 1)/2 and x = (x' + 1)/2
        const int i = exponent(key, axis);
        for (int j = 0; j <= i; j++) {
            const int k = key - (i - j) * stride[axis];
            if (!used[k]) { used[k] = true; keys.push_back(k); }
            sums[0][k] += times((i - j) % 2 ? -c : c, choose[i][j], i);
            sums[1][k] += times(c, choose[i][j], i);
        }
    }
    Poly half[2];
    Z error[2] = {};
    for (int key : keys) {
        used[key] = false;
        for (int s : {0, 1}) {
            const Z c = sums[s][key];
            sums[s][key] = 0;
            if (absolute(c) <= 32 && key) error[s] += absolute(c);  // small terms are moved to the constant
            else half[s].push_back({key, c});
        }
    }
    for (int s : {0, 1}) {
        for (auto [key, c] : p) error[s] += exponent(key, axis) + 1;  // one unit for each rounded summand
        half[s].push_back({0, -error[s]});
        Box child = box;
        child.a[axis] = 2 * child.a[axis] + s;
        child.d[axis]++;
        prove(half[s], child, depth + 1);
    }
}

int main() {
    for (int i = 0; i < n; i++) for (int j = 0; j <= i; j++) choose[i][j] = j == 0 || j == i ? 1 : choose[i - 1][j] + choose[i - 1][j - 1];
    int terms;
    std::cin >> terms;
    assert(terms > 0 && terms < cells);
    Poly p;
    Z total = 0;
    for (int a = 0; a < terms; a++) {
        int e[3];
        std::string text;
        std::cin >> e[0] >> e[1] >> e[2] >> text;
        for (int x : e) assert(0 <= x && x < n);
        Z c = 0;
        for (char d : text) if (d != '-') { assert(d >= '0' && d <= '9' && c < (Z(1) << 100)); c = c * 10 + (d - '0'); }
        if (text[0] == '-') c = -c;
        p.push_back({e[0] + n * e[1] + n * n * e[2], c});
        total += absolute(c);
    }
    assert(std::cin && total < (Z(1) << 100));
    p.push_back({0, -terms});  // the coefficients were rounded down, which changes the value by less than one for each term
    prove(p, Box(), 0);
    std::cout << boxes << "\n";
}
