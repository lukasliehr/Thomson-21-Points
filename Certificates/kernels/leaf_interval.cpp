// Leaves of the kinds Q, P and T: the inequality of the leaves in double precision intervals, with an
// adaptive subdivision instead of tables. AnalyticArguments/part3_contact_graphs.md, "Leaf inequalities".
//     kind Q    -DDEGREE=6           Legendre degrees up to 6, optionally a quadratic form in the three
//                                    products and three angles of every face
//     kind P    -DDEGREE=11          the same with degrees up to 11
//     kind T    -DDEGREE=11 -DFORCE  and in addition multiples of the tangential forces (force.hpp)
// Compile without -ffast-math and with -ffp-contract=off.
//
// check returns a lower bound for E - U on the box. The coefficients z are integers with 34 fractional
// bits, in the order of graph.hpp, followed by three numbers per edge as for the kinds L and H.
// With lift = 1 there follow 27 numbers per face: three angles and three products as centers, and the
// upper triangle of a symmetric 6 x 6 matrix. leaves.py checks that this form is positive.
#include "interval.hpp"
#include "graph.hpp"
#ifdef FORCE
#include "force.hpp"
#endif
#include <cstdio>
#include <queue>
#include <vector>
using namespace iq;
using namespace broad;
namespace ac {
constexpr int LEN = NV + 3 * E;
static_assert(LEN == (K == 6 ? 1391 : 2294));
constexpr int NLEV = 10, M = 1 << NLEV;
// The part of the inequality that depends on one product.
struct Radial {
#ifdef FORCE
    Law term;
#endif
    D c[K + 1], sign1, sign2, transfer[3];
    D L, H;
    bool curved = false;
    D val(D t) const {
        D p0 = 1, p = t;
#ifdef FORCE
        D v = term.val(t) + c[0] * inv(root(2 - 2 * t)) + c[1] * t;
#else
        D v = c[0] * inv(root(2 - 2 * t)) + c[1] * t;
#endif
        for (int i = 1; i < K; i++) {
            D u = ((2 * i + 1) * t * p - i * p0) / (i + 1.);
            v += c[i + 1] * u;
            p0 = p;
            p = u;
        }
        if (curved)
            v -= sign1 * root(2 - 2 * t) + sign2 * root(2 + 2 * t);
        return v;
    }
    D deriv2(D t) const {
        D a = inv(root(2 - 2 * t)), u = sq(t);
#ifdef FORCE
        D v = term.deriv2(t) + 3 * c[0] * sq(sq(a)) * a + 3 * c[2] + 15 * c[3] * t + 1.5 * c[4] * (35 * u - 5) +
              .5 * c[5] * t * (315 * u - 105) + c[6] * ((6930 * u - 3780) * u + 210) / 16.;
#else
        D v = 3 * c[0] * sq(sq(a)) * a + 3 * c[2] + 15 * c[3] * t + 1.5 * c[4] * (35 * u - 5) +
              .5 * c[5] * t * (315 * u - 105) + c[6] * ((6930 * u - 3780) * u + 210) / 16.;
#endif
#if DEGREE == 11  // P_7'' to P_11'', all coefficients are exact in double precision
        v += c[7] * (D(118.125) + u * (D(-866.25) + u * (D(1126.125) + u * D(0)))) * t;
        v += c[8] * (D(-19.6875) + u * (D(649.6875) + u * (D(-2815.3125) + u * (D(2815.3125) + u * D(0)))));
        v += c[9] * (D(-216.5625) + u * (D(2815.3125) + u * (D(-8445.9375) + u * (D(6837.1875) + u * D(0))))) * t;
        v += c[10] * (D(27.0703125) + u * (D(-1407.65625) + u * (D(10557.421875) + u * (D(-23930.15625) + u * (D(16238.3203125) + u * D(0))))));
        v += c[11] * (D(351.9140625) + u * (D(-7038.28125) + u * (D(35895.234375) + u * (D(-64953.28125) + u * (D(37889.4140625) + u * D(0)))))) * t;
#endif
        if (curved) {
            D b = inv(root(2 + 2 * t));
            v += sign1 * a * sq(a) + sign2 * b * sq(b);
        }
        return v;
    }
    D x(int k, int m) const { return ((m - k) * L + k * H) / double(m); }
    D transfer1(D t) const {
        D u = t - D(65) / 100.;
        return (transfer[0] + u * (transfer[1] + u * transfer[2])) * u;
    }
    D transfer2(D t) const { return 2 * transfer[1] + 6 * (t - D(65) / 100.) * transfer[2]; }
    double nonedge() const {
        // Adaptive univariate lower support. Midpoints are shared.
        double best = 1.e6;
        auto visit = [&](auto &recur, D a, D b, double v, double w, int n) -> void {
            double lo = std::min(v, w), k = deriv2(D(a.l, b.h)).h;
            double val = k <= 0 ? lo : down(lo - up(k * sq(b - a).h * .125));
            if (val >= best)
                return;
            if (n && lo - val > 2.e-8) {
                D mid = .5 * (a + b);
                double mv = this->val(mid).l;
                if (v < w) {
                    recur(recur, a, mid, v, mv, n - 1);
                    recur(recur, mid, b, mv, w, n - 1);
                } else {
                    recur(recur, mid, b, mv, w, n - 1);
                    recur(recur, a, mid, v, mv, n - 1);
                }
            } else
                best = val;
        };
        visit(visit, L, H, val(L).l, val(H).l, 12);
        assert(std::abs(best) < 100);
        return best;
    }
};
static D h2() { return D(806 * 806) / 1000000.; }
inline D determinant(const D *v) {
    return 1 + 2 * v[0] * v[1] * v[2] - sq(v[0]) - sq(v[1]) - sq(v[2]);
}
struct Point {
    D x, f;
    bool ready = false;
};
struct Vertex {
    int key = -1;
    double val, filter;
};
constexpr int CACHE = 1 << 16;
static Vertex cache[CACHE];
static long long cells, points;
struct Block {
    int i, j, k, q;
    double floor;
    bool operator<(const Block &b) const { return floor > b.floor; }
};
struct Triangle {
    Radial const *r[3];
    int sign[3];
    D ang[3], c[3][3], weak[3][2], strong[3];
    D ref[6], mat[6][6];
    bool lift, weakside[3];
    D step[3];
    Point axis[3][M + 1];
    Point &get(int k, int i) {
        Point &p = axis[k][i];
        if (!p.ready) {
            p.x = r[k]->x(i, M);
            p.f = .5 * r[k]->val(p.x) + sign[k] * r[k]->transfer1(p.x);
            p.ready = true;
        }
        return p;
    }
    Vertex vertex(int i, int j, int k) {
        int key = (i * (M + 1) + j) * (M + 1) + k;
        unsigned hash = (uint32_t(key) * 0x9e3779b9u) >> (32 - 16);
        auto &v = cache[hash];
        if (v.key == key)
            return v;
        points++;
        v.key = key;
        auto &p = get(0, i), &q = get(1, j), &s = get(2, k);
        D x[3] = {p.x, q.x, s.x};
        D delta = determinant(x), z = root(delta);
        D val = p.f + q.f + s.f;
        D h[6];
        for (int a = 0; a < 3; a++) {
            D t = x[a], u = x[(a + 1) % 3], w = x[(a + 2) % 3];
            D alpha = angle(t - u * w, z);
            D A = (u + w) / root(2 + 2 * t), B = (w - u) / root(2 - 2 * t), C = z / root(1 - sq(t));
            val += ang[a] * alpha + c[a][0] * A + c[a][1] * B + c[a][2] * C;
            D R = u + w - 1 - t;
            if (weakside[a])
                val += R * (weak[a][0] + weak[a][1] * (D(440) / 1000. - t) / (D(141) / 1000.)) / z;
            else
                val += strong[a] * R * sq(pos((D(590) / 1000. - t) / (D(150) / 1000.)));
            h[a] = t - ref[a];
            h[a + 3] = alpha - ref[a + 3];
        }
        if (lift)
            for (int a = 0; a < 6; a++) {
                D f;
                for (int b = 0; b < 6; b++)
                    f += mat[a][b] * h[b];
                val -= h[a] * f;
            }
        D t0 = x[0] - h2(), t1 = x[1] - h2(), t2 = x[2] - h2(), rho = 1 - h2();
        v.filter = (rho * sq(rho) + 2 * t0 * t1 * t2 - rho * (sq(t0) + sq(t1) + sq(t2))).h;
        v.val = val.l;
        assert(std::abs(v.val) < 1000);
        return v;
    }
    // A coordinatewise upper bound on the second derivative of the WHOLE expression.
    D curvature(const D *x, const D *width, D dd) const {
        D d = root(dd), h = inv(d), h3 = h * sq(h), z = 0, w[3];
        D e[3], S[3], g[3], l[3], da[3][3];
        D nh;
        for (int i = 0; i < 3; i++) {
            D t = x[i], u = x[(i + 1) % 3], v = x[(i + 2) % 3];
            e[i] = u * v - t;
            S[i] = inv(1 - sq(t));
            g[i] = root(S[i]);
            l[i] = u + v - 1 - t;
            nh += c[i][2] * g[i];
            if (weakside[i]) {
                D b = weak[i][1] / (D(141) / 1000.);
                w[i] = weak[i][0] + b * (D(440) / 1000. - t);
                z += l[i] * w[i];
            } else
                w[i] = 0;
            da[i][i] = -h;
            da[(i + 1) % 3][i] = (v - t * u) * S[i] * h;
            da[(i + 2) % 3][i] = (u - t * v) * S[i] * h;
        }
        D diff[6] = {}, q[3];
        if (lift) {
            for (int i = 0; i < 3; i++) {
                diff[i] = x[i] - ref[i];
                D t = x[i], u = x[(i + 1) % 3], v = x[(i + 2) % 3];
                // atan2(z,a) is increasing in z for a>0, decreasing if a<0.
                D arg = t - u * v;
                D ylo = angle(D(arg.h), D(arg.h < 0 ? d.h : d.l));
                D yhi = angle(D(arg.l), D(arg.l < 0 ? d.l : d.h));
                diff[3 + i] = D(ylo.l, yhi.h) - ref[3 + i];
            }
        }
        for (int i = 0; i < 3; i++) {
            q[i] = ang[i];
            if (lift)
                for (int j = 0; j < 6; j++)
                    q[i] -= 2 * mat[3 + i][j] * diff[j];
        }
        D loss = 0;
        for (int i = 0; i < 3; i++) {
            int j = (i + 1) % 3, k = (i + 2) % 3;
            D a = x[i], b = x[j], f = x[k];
            D F = .5 * r[i]->deriv2(a) + sign[i] * r[i]->transfer2(a);
            D J = 1 + sq(a);
            D A = q[i] * e[i] * h3;
            for (int m : {j, k}) {
                D u = x[m], v = x[3 - i - m];
                A += q[m] * ((2 * a * v - u * J) * sq(S[i]) * h - da[m][i] * e[i] * sq(h));
            }
            F += A + 3 * c[i][0] * (b + f) * inv(sq(2 + 2 * a) * root(2 + 2 * a)) +
                 3 * c[i][1] * (f - b) * inv(sq(2 - 2 * a) * root(2 - 2 * a));
            F -= nh * (1 - sq(b)) * (1 - sq(f)) * h3;
            F += c[i][2] * g[i] * S[i] * (2 * a * e[i] * h + (1 + 2 * sq(a)) * S[i] * d);
            D m1 = weakside[i] ? weak[i][1] / (D(141) / 1000.) : D(0);
            D zp = w[j] + w[k] - w[i] - m1 * l[i];
            F += 2 * m1 * h + (z - 2 * zp * e[i]) * h3 + 3 * z * sq(e[i]) * h3 * sq(h);
            if (!weakside[i] && a.l < .59 + 1.e-10) {
                D y = strong[i] * (2 * l[i] + 4 * (D(59) / 100. - a)) / (D(225) / 10000.);
                if (a.h > .59 - 1.e-10)
                    y = pos(y);
                F += y;
            }
            if (lift) {
                D z = mat[i][i];
                for (int m = 0; m < 3; m++) {
                    D row = 2 * mat[i][3 + m];
                    for (int n = 0; n < 3; n++)
                        row += mat[m + 3][n + 3] * da[n][i];
                    z += da[m][i] * row;
                }
                F -= 2 * z;
            }
            loss += pos(F) * sq(width[i]) * .125;
        }
        return loss;
    }
    double bound(int i, int j, int k, int q) {
        cells++;
        D x[3], width[3], error;
        int idx[3] = {i, j, k};
        for (int u = 0; u < 3; u++) {
            D lo = get(u, idx[u]).x, hi = get(u, idx[u] + q).x;
            x[u] = D(lo.l, hi.h);
            width[u] = hi - lo;
            error += sq(width[u]);
        }
        double bonus = (.25 * (1 - h2()) * error).h;
        Vertex v[8];
        double dmin = 2., dmax = 0.;
        double best = 1.e6;
        for (int m = 0; m < 8; m++) {
            int a = i + (m & 1) * q, b = j + ((m >> 1) & 1) * q, c = k + ((m >> 2) & 1) * q;
            v[m] = vertex(a, b, c);
            double f = up(v[m].filter + bonus);
            v[m].filter = f;
            if (f >= 0)
                best = std::min(best, v[m].val);
            D y[3] = {get(0, a).x, get(1, b).x, get(2, c).x};
            D h = determinant(y);
            dmin = std::min(dmin, h.l);
            dmax = std::max(dmax, h.h);
        }
        if (best == 1.e6)
            return best;
        for (auto p : v)
            if (p.filter < 0 && p.val < best)
                for (auto r : v)
                    if (r.filter > 0 && r.val > p.val) {
                        if ((D(r.filter) - p.filter).l <= 0) {
                            best = p.val;
                            continue;
                        }
                        D f = D(-p.filter) / (D(r.filter) - p.filter);
                        best = std::min(best, (D(p.val) + f * (D(r.val) - p.val)).l);
                    }
        D dd(dmin, std::min(1., up(dmax + .25 * error.h)));
        return down(best - curvature(x, width, dd).h);
    }
    double low(int lev, double tol) {
        std::fill_n(cache, CACHE, Vertex{});
        std::priority_queue<Block> heap;
        double done = 1.e6;
        auto add = [&](int i, int j, int k, int q) {
            double v = bound(i, j, k, q);
            if (v < done) {
                if (q <= (M >> lev))
                    done = v;
                else
                    heap.push({i, j, k, q, v});
            }
        };
        add(0, 0, 0, M);
        while (!heap.empty() && heap.top().floor < done - tol) {
            Block x = heap.top();
            heap.pop();
            int z = x.q / 2;
            for (int m = 0; m < 8; m++)
                add(x.i + (m & 1) * z, x.j + ((m >> 1) & 1) * z, x.k + ((m >> 2) & 1) * z, z);
        }
        return heap.empty() ? done : std::min(done, heap.top().floor);
    }
};
constexpr double unit = 0x1p-34;
struct Verify {
    Graph graph;
    double x[LEN];
    Radial R[P];
    Verify(const unsigned char *key) : graph(key) {}
    double run(const int32_t *bounds, const int64_t *z, int lift, int depth, double tol,
               double *scores) {
        assert(fegetround() == FE_TONEAREST && depth >= 3 && depth <= NLEV);
        for (int i = 0; i < LEN; i++) {
            assert(std::abs(double(z[i])) <= 0x1p42);
            x[i] = unit * double(z[i]);
        }
        assert(x[WT + 4] == 1);
        D total = -D(1676416224) / 10000000.;
        for (int i = 0; i < N; i++)
            total -= 2 * x[AL + i] * pi();
        for (int i = 0; i < L; i++)
            total -= sq(D(x[i]));
        for (int i = 0; i < E; i++) {
            auto &o = R[graph.edge[i].opp];
            for (int j = 0; j < 2; j++) {
                double *u = x + HG + 6 * i + 3 * j;
                D s = 0;
                for (int k = 0; k < 3; k++)
                    s += sq(D(u[k]));
                if (s.h > 0 && (u[0] != 0 || u[1] != 0 || u[2] != 0)) {
                    D y = s.l > 0 ? root(s) : D(0, up(std::sqrt(s.h)));
                    (j == 0 ? o.sign1 : o.sign2) += y;
                    o.curved = true;
                }
            }
        }
        for (int p = 0; p < P; p++) {
            auto &t = graph.pair[p];
            auto &r = R[p];
            r.c[0] = 1;
#ifdef FORCE
            r.term = terms[p];
#endif
            for (int k = 0; k < K; k++)
                for (int i = broad::R[k]; i < broad::R[k + 1]; i++)
                    r.c[k + 1] -= D(2 * x[i * N + t.i]) * x[i * N + t.j];
            int a = bounds[2 * p], b = bounds[2 * p + 1];
            assert(-1000000 <= a && a < b && b <= 791500);
            r.L = a == -1000000 ? D(-1) : D(a) / 1.e6;
            r.H = D(b) / 1.e6;
            if (t.edge >= 0) {
                int e = t.edge;
                assert(a >= 299272 && (b <= 440000 || a >= 440000));
                r.transfer[0] = D(x[SH + e]) + (b <= 440000 ? x[ST + e] : 0);
                r.transfer[1] = x[NV + e];
                r.transfer[2] = x[NV + E + e];
            } else {
                if (r.curved)
                    assert(a >= -821000);
                scores[p] = r.nonedge();
                total += scores[p];
            }
        }
        scores[P + F] = total.l;
        D adjust[N] = {};
        if (lift) {
            for (int i = 0; i < N; i++)
                adjust[i] = 2 * pi();
            for (int f = 0; f < F; f++)
                for (int i = 0; i < 3; i++)
                    adjust[graph.face[f].v[i]] -= double(z[LEN + 27 * f + i]) * unit;
        }
        for (int f = 0; f < F; f++) {
            Triangle t;
            const auto &face = graph.face[f];
            t.lift = lift;
            if (lift) {
                const auto *off = z + LEN + 27 * f;
                int q = 6;
                for (int i = 0; i < 3; i++)
                    t.ref[3 + i] =
                        double(off[i]) * unit + adjust[face.v[i]] / double(graph.deg[face.v[i]]);
                for (int i = 0; i < 3; i++)
                    t.ref[i] = double(off[3 + i]) * unit;
                for (int i = 0; i < 6; i++)
                    for (int j = i; j < 6; j++)
                        t.mat[j][i] = t.mat[i][j] = double(off[q++]) * unit;
            }
            for (int i = 0; i < 3; i++) {
                int e = face.e[i], s = t.sign[i] = face.sign[i], k = HG + 6 * e,
                    p = graph.edge[e].p;
                t.r[i] = &R[p];
                t.weakside[i] = bounds[2 * p + 1] <= 440000;
                t.weak[i][0] = x[DL + e];
                t.weak[i][1] = x[NV + 2 * E + e];
                t.strong[i] = x[OR + e];
                assert(x[DL + e] >= 0 && x[NV + 2 * E + e] >= 0 && x[OR + e] >= 0);
                if (graph.pair[graph.edge[e].opp].nopp != 1)
                    assert(x[OR + e] == 0);
                t.ang[i] = x[AL + face.v[i]];
                t.c[i][0] = s * x[k] + x[k + 3];
                t.c[i][1] = (i == 1 ? -1 : 1) * (s * x[k + 1] + x[k + 4]);
                t.c[i][2] = x[k + 2] + s * x[k + 5];
            }
            scores[P + f] = t.low(depth, tol);
            total += scores[P + f];
        }
        assert(std::isfinite(total.l));
        return total.l;
    }
};
} // namespace ac
extern "C" double check(const unsigned char *key, const int32_t *b, const int64_t *z, int lift,
                        int depth, double tol, double *scores) {
    ac::cells = ac::points = 0;
    ac::Verify v(key);
    auto val = v.run(b, z, lift, depth, tol, scores);
    scores[P + F + 1] = double(ac::cells);
    scores[P + F + 2] = double(ac::points);
    return val;
}
