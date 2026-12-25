// Leaves of the kinds L and H: the family inequality on a box of intervals for the 210 products
// (AnalyticArguments/part3_contact_graphs.md, "Leaf inequalities"). Compile with FACE_GRID=96 (L) or 156 (H).
//
//     proof(record, x, bounds, cap, price)
// record  graph6 record of the triangulation
// x       1391 integers: the 1220 numbers of graph.hpp, then for every edge the coefficients of
//         (t-.65)^2 and (t-.65)^3 in the transfer, and of the second multiplier at a weak edge
// bounds  for each pair the first and the last node of its table that the interval needs
// cap     if positive, the program may move up to cap/10^6 between the two faces of an edge at every node
// price   null, or 421 integers: coefficients of P_1(t) and of P_2(t) for each pair, and a constant
// A positive value shows: no configuration with products in the box has E <= U, or with prices, none
// satisfies E + (the priced function) <= U.
#include "family.hpp"
#include <array>
namespace broad {
constexpr int G = FACE_GRID;
static_assert(G == 96 || G == 156);
constexpr int W = G / 3, weak_steps = W - 1, strong_steps = G - W - 1;  // nodes below and above .44

// ---- redistribution of costs between the two faces of an edge --------------------------------
// At each face keep the candidates within 6 cap of its minimum. No admissible change of the prices
// can make a discarded candidate necessary. A candidate with b >= 0 is a point of the segment from a
// to b, with the weight w / 65536 at b.
struct Node {
    I value;
    int a, b, w;
    Node(I y, int q, int p, int t) : value(y), a(q), b(p), w(t) {}
};
static std::vector<Node> active[F];
static I cap;
static void capture(int j, I x, int a, int b = -1, int w = 0) { active[j].emplace_back(x, a, b, w); }

static I balance(const Graph &g, int rounds) {
    I delta[E][G] = {};
    I gain = 0;
    for (int pass = 0; pass < rounds; pass++) {
        I marginal[E][2][G];
        for (auto &e : marginal)
            for (auto &s : e) std::fill_n(s, G, 2 * cap);
        I total = 0;
        for (int j = 0; j < F; j++) {
            const Face &f = g.face[j];
            I best = INT64_MAX;
            auto shift = [&](int q) {
                return f.sign[0] * delta[f.e[0]][q / (G * G)] + f.sign[1] * delta[f.e[1]][q / G % G] + f.sign[2] * delta[f.e[2]][q % G];
            };
            auto cost = [&](const Node &p) {
                I s = shift(p.a);
                if (p.b < 0) return p.value + s;
                I diff = shift(p.b) - s;
                return p.value + s + I((Wide(diff) * (p.w + (diff < 0))) >> 16);
            };
            for (auto &p : active[j]) best = std::min<I>(best, cost(p));
            assert(-3 * cap - 10 <= best && best <= 3 * cap);
            total += best;
            for (auto &p : active[j]) {
                I diff = cost(p) - best;
                if (diff >= 2 * cap) continue;
                int q = p.w < 32768 ? p.a : p.b;
                int indices[3] = {q / (G * G), q / G % G, q % G};
                for (int l = 0; l < 3; l++) {
                    auto &v = marginal[f.e[l]][f.sign[l] < 0][indices[l]];
                    v = std::min(v, diff);
                }
            }
        }
        gain = std::max(gain, total);  // every round gives a valid bound, keep the best one
        for (int i = 0; i < E; i++)
            for (int k = 0; k < G; k++) {
                I step = (marginal[i][1][k] - marginal[i][0][k]) / 4;
                delta[i][k] = std::clamp(delta[i][k] + step, -cap, cap);
            }
    }
    return gain;
}

// ---- multipliers at the edges ----------------------------------------------------------------
static std::vector<std::array<int32_t, 3>> taper;  // R/sqrt(D) (.44-t)/.141 at the weak edges
static void shape() {
    // On contacts replace R by R max(0,(.59-t)/.15)^2. Both sides of .44 have their own end point.
    assert(tb.n == G && tb.m == (G == 96 ? 640 : 768));
    constexpr I D = 1000 * strong_steps, loss = (40 * 352 * 352 * QP + 8 * D * D - 1) / (8 * D * D);
    taper.resize(G * G * G);
    for (int q = 0; q < G * G * G; q++) {
        const int ijk[3] = {q / (G * G), (q / G) % G, q % G};
        for (int a = 0; a < 3; a++) {
            int k = ijk[a];
            if (k < W) {
                // A product of two linear interpolants differs from the linear interpolant of the
                // product by -s(1-s) times both increments.
                I r = extra[q].val[a], adj = 0;
                for (int sign : {-1, 1})
                    if (k + sign >= 0 && k + sign < W)
                        adj = std::max(adj, std::abs(I(extra[q + sign * (a == 0 ? G * G : a == 1 ? G : 1)].val[a]) - r));
                I z = (r * (weak_steps - k) * 4 - adj) / (4 * weak_steps) - 1;
                assert(std::abs(z) < 4 * QP);
                taper[q][a] = int32_t(z);
                continue;
            }
            I z = std::max(I(0), 150 * strong_steps - 352 * I(k - W)), d = 150 * strong_steps;
            I v = I(extra[q].val[3 + a]) * z * z / (d * d) - 1;
            if (440 * strong_steps + 352 * (k - W - 1) < 590 * strong_steps) v -= loss;
            assert(std::abs(v) < 4 * QP);
            extra[q].val[3 + a] = int32_t(v);
        }
    }
}

struct Box : Everything {
    static constexpr int size = NV + 3 * E;
    const int32_t *bounds, *price;
    void constant(Wide &total) const { if (price) total += Wide(price[2 * P]) * QP; }
    void radial(int p, I *c) const {
        if (!price) return;
        c[1] += price[p];
        c[2] += price[P + p];
    }
    int first(int p) const { return bounds[2 * p]; }
    int last(int p, int) const { return bounds[2 * p + 1]; }
    I nodal(const int32_t *x, int e, int s, const RNode &t, int) const {
        I z2 = (I(t.shift) * t.shift) >> 28, z3 = (z2 * t.shift) >> 28;
        return s * (I(x[NV + e]) * z2 + I(x[NV + E + e]) * z3);
    }
    I minimum(const Graph &g, const Face &face, const FaceCost &f) const {
        const auto *a = bounds + 2 * g.edge[face.e[0]].p, *b = bounds + 2 * g.edge[face.e[1]].p, *d = bounds + 2 * g.edge[face.e[2]].p;
        I best = INT64_MAX;
        int face_id = int(&face - g.face);
        auto &list = active[face_id];
        list.clear();
        const int n = tb.n;
        auto eval = [&](int q, int i, int j, int k) -> I {
            I y = f.h[0][i] + f.h[1][j] + f.h[2][k] + dot_face(f.c, tb.nodes[q].v);
            for (int r = 0; r < 6; r++) y += I(f.c[16 + r]) * extra[q].val[r];
            for (int r = 0; r < 3; r++) y += I(f.c[22 + r]) * taper[q][r];
            return y;
        };
        for (int i = a[0]; i <= a[1]; i++)
            for (int j = b[0]; j <= b[1]; j++) {
                int weak = (i < W) + (j < W);
                if (weak == 2) continue;  // a face has at most one weak edge
                int stop = weak ? std::max(W, d[0]) : d[0];
                for (int k = stop; k <= d[1]; k++) {
                    int q = (i * n + j) * n + k;
                    if (tb.nodes[q].v[12] < 0 || allowed[q] != 1) continue;
                    I x = eval(q, i, j, k);
                    best = std::min(best, x);
                    if (cap && x <= best + 6 * cap + 16) capture(face_id, x, q);
                }
            }
        auto inside = [&](int q) {
            const int i = q / (n * n), j = q / n % n, k = q % n;
            return a[0] <= i && i <= a[1] && b[0] <= j && j <= b[1] && d[0] <= k && k <= d[1] &&
                   (i < W) + (j < W) + (k < W) <= 1 && tb.nodes[q].v[12] >= 0;
        };
        auto val = [&](int q) { return eval(q, q / (n * n), q / n % n, q % n); };
        for (auto k : crosses)
            if (inside(k.i) && inside(k.j)) {
                I x = val(k.i);
                if (!cap && x >= best) continue;
                I y = val(k.j);
                // If y < x the minimum may move to this segment after the redistribution.
                I r = x + I((Wide(y - x) * (k.t + (y < x))) >> 16);
                best = std::min(best, r);
                if (cap && r <= best + 6 * cap + 16) capture(face_id, r, k.i, k.j, k.t);
            }
        if (cap && best < INT64_MAX) {
            size_t used = 0;
            for (auto p : list)
                if (p.value <= best + 6 * cap + 16) {
                    p.value -= best;
                    list[used++] = p;
                }
            list.erase(list.begin() + used, list.end());
            assert(!list.empty());
        }
        return best;
    }
};
}  // namespace broad

extern "C" void read_extra(const char *path) {
    broad::load_extra(path);
    broad::shape();
}
extern "C" int64_t proof(const unsigned char *key, const int32_t *x, const int32_t *bounds, int cost, const int32_t *price) {
    assert(cost >= 0 && cost <= 4000 && broad::tb.n == broad::G);
    if (price)
        for (int i = 0; i <= 2 * broad::P; i++) assert(std::abs(broad::I(price[i])) <= broad::UQ);
    broad::cap = (broad::Unit / 1000000) * cost;
    broad::Graph g(key);
    broad::Box rule;
    rule.bounds = bounds;
    rule.price = price;
    auto base = broad::score(g, x, rule);
    if (!cost || base > 0 || base == INT64_MIN) return base;
    return base + broad::balance(g, 40);
}
