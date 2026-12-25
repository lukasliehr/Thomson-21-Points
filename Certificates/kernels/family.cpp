// The family inequality for one integer vector (step 2.4). A positive value of proof excludes the
// triangulation: no configuration of energy at most U has it as a completion.
#include "family.hpp"
namespace broad {
static thread_local std::vector<I> values;

struct Whole : Everything {
    // Minimum over the nodes of the table and over the segments that the shifted determinant cuts.
    I minimum(const Graph &, const Face &, const FaceCost &f) const {
        const int n = tb.n;
        const TNode *p = tb.nodes.data();
        I best = INT64_MAX;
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
                    if (allowed[q] == 1) best = std::min(best, values[q]);
                }
            }
        for (auto k : crosses) {
            I a = values[k.i], b = values[k.j];
            if (a >= best || b == INT64_MAX) continue;
            best = std::min(best, a + ((b - a) >> 16) * k.t);
        }
        assert(best < INT64_MAX);
        return best;
    }
};
}  // namespace broad

extern "C" void read_extra(const char *path) { broad::load_extra(path); }
extern "C" int64_t proof(const unsigned char *key, const int32_t *x) {
    broad::Graph g(key);
    broad::Whole rule;
    return broad::score(g, x, rule);
}
