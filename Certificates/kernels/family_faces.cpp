// The family inequality with the minimum of every face for each choice of its weak edge
// (steps 2.5 and 2.6). price.py combines these numbers, also of several vectors, over all
// consistent choices of weak edges. Three options change the inequality:
//     assign_shifts   an arbitrary function of the product t_e at the 96 nodes, added on one face of
//                     the edge e and subtracted on the other
//     setmark         the pair opposite to this edge is a contact (a retained diagonal of a crossing)
//     setforbid       pairs that are no edges and cannot be contacts
#include "family.hpp"
namespace broad {
constexpr int NODES = 96;
static thread_local std::vector<I> values;
static I costs[F][8];  // by face and by the set of its weak edges, bit a for the edge e[a]
static int faces;
static int marked = -1;
static int32_t forbid[P];
static int32_t shift[E][NODES];

struct Faces : Everything {
    static constexpr int size = NV + 2 * E;
    bool skip(const Graph &g, int p, const RNode &t) const {
        if (marked >= 0 && p == g.edge[marked].opp && !t.tag) return true;
        return g.pair[p].edge < 0 && forbid[p] && t.tag;
    }
    I nodal(const int32_t *x, int e, int s, const RNode &t, int i) const {
        // Quadratic and cubic part of the transfer between the two faces, and the free nodal values.
        I z2 = (I(t.shift) * t.shift) >> 28, z3 = (z2 * t.shift) >> 28;
        return s * (I(x[NV + e]) * z2 + I(x[NV + E + e]) * z3 + I(shift[e][i]) * UQ);
    }
    I minimum(const Graph &, const Face &, const FaceCost &f) const {
        const int n = tb.n;
        const TNode *p = tb.nodes.data();
        auto &price = costs[faces++];
        for (auto &v : price) v = INT64_MAX;
        auto tag = [n](int q) {
            const auto &t = tb.rad[EDGE];
            return t[q / (n * n)].tag + 2 * t[(q / n) % n].tag + 4 * t[q % n].tag;
        };
        values.resize(n * n * n);
        int t = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                I partial = f.h[0][i] + f.h[1][j];
                for (int k = 0; k < n; k++, p++) {
                    int q = t++;
                    values[q] = INT64_MAX;
                    if (p->v[12] < 0 || !allowed[q]) continue;
                    values[q] = partial + f.h[2][k] + dot_face(f.c, p->v);
                    for (int r = 0; r < 6; r++) values[q] += I(f.c[16 + r]) * extra[q].val[r];
                    if (allowed[q] == 1) {
                        auto &best = price[tag(q)];
                        best = std::min(best, values[q]);
                    }
                }
            }
        for (auto k : crosses) {
            I a = values[k.i], b = values[k.j];
            assert(tag(k.i) == tag(k.j));
            auto &best = price[tag(k.i)];
            if (a >= best || b == INT64_MAX) continue;
            best = std::min(best, a + ((b - a) >> 16) * k.t);
        }
        assert(price[7] == INT64_MAX);  // three weak edges are impossible
        for (int j = 0; j < 7; j++) assert(price[j] < INT64_MAX);
        return *std::min_element(price, price + 8);
    }
};
}  // namespace broad

extern "C" void read_extra(const char *path) { broad::load_extra(path); }
extern "C" int64_t proof(const unsigned char *key, const int32_t *x) {
    assert(broad::tb.n == broad::NODES);
    broad::faces = 0;
    broad::Graph g(key);
    broad::Faces rule;
    return broad::score(g, x, rule);
}
extern "C" void export_table(int64_t *v) {
    assert(broad::faces == broad::F);
    std::memcpy(v, broad::costs, sizeof broad::costs);
}
extern "C" void assign_shifts(const int32_t *p) {
    std::memcpy(broad::shift, p, sizeof broad::shift);
    for (const auto &row : broad::shift)
        for (auto v : row) assert(std::abs(broad::I(v)) <= broad::QP);
}
extern "C" void setmark(int e) {
    assert(e >= -1 && e < broad::E);
    broad::marked = e;
}
extern "C" void setforbid(const int32_t *p) { std::memcpy(broad::forbid, p, sizeof broad::forbid); }
