// The family inequality in integers.
//
// For a triangulation T and an integer vector x the function score returns a number S with
//     2^52 (kappa E - kappa U) >= S      for every configuration with completion T.
// The statement with its proof is in AnalyticArguments/part2_enumeration.md, "The family inequality".
// All coefficients are integers with 24 fractional bits, all values in the tables have 28.
//
// Three programs use this file. They differ in the class Rule, which restricts the intervals of
// the products, adds prices and takes the minimum over a face:
//     family.cpp         one vector excludes a triangulation (step 2.4)
//     family_faces.cpp   the minimum of every face for each choice of its weak edge (steps 2.5, 2.6)
//     leaf.cpp           a leaf of a subdivision: an interval for each product (Parts 3 and 4)
#pragma once
#include "graph.hpp"
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <vector>
#if defined(__AVX512F__) && !defined(SCALAR)
#include <immintrin.h>
#endif
namespace broad {
using I = int64_t;
using Wide = __int128;
constexpr I UQ = 1LL << 24, QP = 1LL << 28, Unit = UQ * QP;
constexpr int MAX_N = 156, MAX_R = 1024;
static_assert(NV == 1220);

// ---- tables written by tables.py ------------------------------------------------------------
// Row of a pair table at a node t: f(t), P_1(t), ..., P_6(t), -sqrt(2-2t), -sqrt(2+2t), then the
// interpolation losses for a positive and for a negative coefficient, t - .65, and the tag.
// The tag is 1 for a contact in a pair table and for a weak edge in the edge table.
struct RNode { int32_t v[9], dpos[9], dneg[9], shift, tag; };
// Row of the face table at a node (t_0, t_1, t_2): for each corner a the angle, A_a, B_a, C_a;
// v[12..15] are the four interpolation losses, v[12] < 0 marks a node outside the domain.
struct alignas(64) TNode { int32_t v[16]; };
struct Table {
    int n, m;
    I pi;
    std::vector<RNode> rad[19];  // by type of the pair, 18 = edge
    std::vector<TNode> nodes;
    void read(const char *path) {
        std::ifstream f(path, std::ios::binary);
        int32_t h[3];
        assert(f.read((char *)h, sizeof h));
        n = h[0]; m = h[1]; pi = h[2];
        assert(n >= 8 && n <= MAX_N && m >= 32 && m <= MAX_R && pi > 3 * QP && pi < 4 * QP);
        static_assert(sizeof(RNode) == 29 * 4 && sizeof(TNode) == 16 * 4);
        for (int c = 0; c < 19; c++) {
            rad[c].resize(c == EDGE ? n : m);
            for (auto &t : rad[c]) {
                assert(f.read((char *)&t, sizeof t));
                for (int l = 0; l < 9; l++)
                    assert(std::abs(I(t.v[l])) <= 4 * QP && std::abs(I(t.dpos[l])) <= 4 * QP && std::abs(I(t.dneg[l])) <= 4 * QP);
                assert(std::abs(I(t.shift)) <= (c == EDGE ? QP : 2 * QP) && (t.tag == 0 || t.tag == 1));
            }
        }
        nodes.resize(n * n * n);
        for (auto &t : nodes) {
            assert(f.read((char *)&t, sizeof t));
            for (int j = 0; j < 16; j++) assert(std::abs(I(t.v[j])) <= 4 * QP);
        }
        assert(f.peek() == EOF);
    }
};
static Table tb;

// Lower nodal values of R/sqrt(D) at the weak edges (0 to 2) and of R at the contacts (3 to 5).
struct Extra { int32_t val[6]; };
static std::vector<Extra> extra;
static void load_extra(const char *path) {
    std::ifstream f(path, std::ios::binary);
    size_t n = tb.n;
    assert(n > 0 && n <= MAX_N);
    static_assert(sizeof(Extra) == 6 * 4);
    extra.resize(n * n * n);
    assert(f.read((char *)extra.data(), extra.size() * sizeof(Extra)));
    assert(f.peek() == EOF);
    for (const auto &h : extra)
        for (int a = 0; a < 6; a++) assert(std::abs(I(h.val[a])) <= 4 * QP);
}

// allowed[q]: 0 the node q is not needed, 1 it can carry a minimum, 2 only together with a
// neighbour j: then the segment from i = q to j counts from the fraction t / 65536 on.
struct Crossing { int32_t i, j, t; };
static std::vector<Crossing> crosses;
static std::vector<int32_t> allowed;
static void load_boundary(const char *path) {
    std::ifstream f(path, std::ios::binary);
    int h[2];
    assert(f.read((char *)h, sizeof h));
    int n = tb.n;
    assert(h[0] == n && h[1] >= 0 && h[1] < 27 * n * n * n);
    allowed.resize(n * n * n);
    crosses.resize(h[1]);
    assert(f.read((char *)allowed.data(), allowed.size() * 4));
    assert(f.read((char *)crosses.data(), crosses.size() * 12));
    assert(f.peek() == EOF);
}

// ---- arithmetic -----------------------------------------------------------------------------
static I ceil_sqrt(I x) {
    assert(0 <= x && x <= 3 * UQ * UQ);
    I k = (I)std::sqrt((double)x);  // a first guess, corrected in integers
    while (k * k < x) k++;
    while (k > 0 && (k - 1) * (k - 1) >= x) k--;
    return k;
}
static inline I dot_face(const int32_t *a, const int32_t *v) {
#if defined(__AVX512F__) && !defined(SCALAR)
    auto u = _mm512_loadu_si512(a), w = _mm512_load_si512(v);
    auto h = _mm512_mul_epi32(u, w);
    h = _mm512_add_epi64(h, _mm512_mul_epi32(_mm512_srli_epi64(u, 32), _mm512_srli_epi64(w, 32)));
    return _mm512_reduce_add_epi64(h);
#else
    I sum = 0;
    for (int j = 0; j < 16; j++) sum += I(a[j]) * v[j];
    return sum;
#endif
}

// ---- the inequality --------------------------------------------------------------------------
// Coefficients of a face for its rows in the tables: c[0..11] for the angle and A, B, C at the three
// corners, c[12..15] minus the weights of the losses, c[16..18] for R/sqrt(D), c[19..21] for R,
// c[22..24] for R/sqrt(D) with the factor (.44-t)/.141 (leaves only).
struct FaceCost {
    alignas(64) int32_t c[25] = {};
    I h[3][MAX_N];  // values that depend on one product only
};

struct Everything {  // the Rule without any restriction
    static constexpr int size = NV;
    void constant(Wide &) const {}
    void radial(int, I *) const {}
    int first(int) const { return 0; }
    int last(int, int n) const { return n - 1; }
    bool skip(const Graph &, int, const RNode &) const { return false; }
    I nodal(const int32_t *, int, int, const RNode &, int) const { return 0; }
};

template <class Rule> static I score(const Graph &g, const int32_t *x, Rule &rule) {
    I kappa = x[WT + 4];
    if (kappa <= 0) return INT64_MIN;
    Wide total = -(Wide(1676416224) * kappa * QP + 9999999) / 10000000;  // -kappa U, U = 167.6416224
    for (int j = 0; j < Rule::size; j++)
        if (std::abs(I(x[j])) > UQ) return INT64_MIN;
    // Diagonal terms of the positive forms: -|F_l|^2.
    for (int j = 0; j < L; j++) total -= I(x[j]) * x[j] * (QP / UQ);
    // The angles at a vertex have the sum 2 pi.
    I angles = 0;
    for (int i = 0; i < N; i++) angles += x[AL + i];
    total -= 2 * angles * (tb.pi + (angles > 0 ? 2 : 0));
    // Budgets W + 2M <= 10, W + M <= 7, M <= 5 and n_4 + n_7 <= 8.
    I w0 = x[WT], w1 = x[WT + 1], w2 = x[WT + 2], quality = x[WT + 3];
    if (w0 < 0 || w1 < 0 || w2 < 0 || quality < 0) return INT64_MIN;
    total -= (10 * w0 + 7 * w1 + 5 * w2 + 8 * quality) * QP;
    for (int i = 0; i < N; i++) {
        I price = x[DG + i];
        total += (price * (g.deg[i] - (price >= 0 ? 6 : 5)) - std::max(I(0), std::abs(price) - quality)) * QP;
    }
    rule.constant(total);
    // Coefficients of the function of one product: f, P_1, ..., P_6, sqrt(2-2t), sqrt(2+2t).
    I coeff[P][9] = {};
    for (int e = 0; e < E; e++)
        for (int k = 0; k < 2; k++) {
            int id = HG + 6 * e + 3 * k;
            I norm = 0;
            for (int j = id; j < id + 3; j++) norm += I(x[j]) * x[j];
            coeff[g.edge[e].opp][7 + k] += ceil_sqrt(norm);
        }
    I edgeval[E][MAX_N] = {};
    for (int p = 0; p < P; p++) {
        const auto &ij = g.pair[p];
        auto &c = coeff[p];
        c[0] = kappa;
        for (int l = 0; l < K; l++) {
            I z = 0;
            for (int r = R[l]; r < R[l + 1]; r++) z += I(x[N * r + ij.i]) * x[N * r + ij.j];
            c[1 + l] = (-2 * z) >> 24;
        }
        rule.radial(p, c);
        I size = 0;
        for (auto a : c) size += std::abs(a);
        if (size > 24 * UQ) return INT64_MIN;
        // Price of a weak edge, or of a contact that is not an edge (a crossing).
        I price = ij.edge >= 0 ? w0 + w1 - x[DG + ij.i] - x[DG + ij.j]
                               : 2 * w0 + w1 + w2 + x[DG + ij.i] + x[DG + ij.j];
        I loss = K * QP + 2 * size, best = INT64_MAX;
        const auto &v = tb.rad[ij.typ];
        const int from = rule.first(p), to = rule.last(p, int(v.size()));
        assert(0 <= from && from <= to && to < int(v.size()));
        for (int l = from; l <= to; l++) {
            if (rule.skip(g, p, v[l])) continue;
            I value = price * v[l].tag * QP - loss, err = 0;
            for (int j = 0; j < 9; j++) {
                value += c[j] * v[l].v[j];
                err += c[j] >= 0 ? c[j] * v[l].dpos[j] : (-c[j]) * v[l].dneg[j];
            }
            value -= std::max(I(0), err);
            if (ij.edge >= 0) {
                if (std::abs(value) > 16 * Unit) return INT64_MIN;
                edgeval[ij.edge][l] = value >> 1;  // one half for each of the two faces
            } else
                best = std::min(best, value);
        }
        if (ij.edge < 0) {
            assert(best < INT64_MAX);
            total += best;
        }
    }
    assert(extra.size() == tb.nodes.size());
    for (const auto &face : g.face) {
        FaceCost f;
        auto &c = f.c;
        for (int a = 0; a < 3; a++) {
            int e = face.e[a], s = face.sign[a], k = HG + 6 * e, p = g.edge[e].p;
            I v = s * I(x[SH + e]);
            const auto &nodes = tb.rad[EDGE];
            for (int i = rule.first(p); i <= rule.last(p, tb.n); i++) {
                const auto &t = nodes[i];
                I y = edgeval[e][i] + v * t.shift - 2 * std::abs(v) + rule.nodal(x, e, s, t, i);
                if (t.tag) {
                    I a0 = s * I(x[SW + e]), a1 = s * I(x[ST + e]);
                    y += a0 * QP + a1 * (t.shift + 21 * QP / 100) - 3 * std::abs(a1);
                }
                f.h[a][i] = y;
            }
            if (x[DL + e] < 0) return INT64_MIN;
            c[16 + a] = x[DL + e];
            if (x[OR + e] < 0 || (x[OR + e] != 0 && g.pair[g.edge[e].opp].nopp != 1)) return INT64_MIN;
            c[19 + a] = x[OR + e];
            if constexpr (Rule::size > NV + 2 * E) {
                assert(x[NV + 2 * E + e] >= 0);
                c[22 + a] = x[NV + 2 * E + e];
            }
            c[4 * a] = x[AL + face.v[a]];
            c[4 * a + 1] = s * x[k] + x[k + 3];
            c[4 * a + 2] = (a == 1 ? -1 : 1) * (s * x[k + 1] + x[k + 4]);
            c[4 * a + 3] = x[k + 2] + s * x[k + 5];
            for (int j = 0; j < 4; j++) {
                I z = std::abs(c[4 * a + j]);
                c[12 + j] -= z;
                total -= 2 * z;
            }
        }
        // The sum of the three angles is concave in each product, so its common part has no loss.
        c[12] += 3 * std::max(0, std::min({c[0], c[4], c[8]}));
        I s = rule.minimum(g, face, f);
        if (s == INT64_MAX) return INT64_MAX;  // no admissible triple of products: the box is empty
        total += s;
    }
    if (total < INT64_MIN || total > INT64_MAX) return INT64_MIN;
    return (I)total;
}
}  // namespace broad

extern "C" void read_table(const char *path) { broad::tb.read(path); }
extern "C" void read_boundary(const char *path) { broad::load_boundary(path); }
