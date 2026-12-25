// A triangulation of the sphere with 21 vertices, read from a graph6 record, and the
// positions of the coefficients in a certificate vector.
#pragma once
#include <algorithm>
#include <cassert>
#include <cstdint>
#ifdef NDEBUG
#error Enable assertions
#endif
#ifndef DEGREE
#define DEGREE 6  // largest Legendre degree, 6 or 11
#endif
namespace broad {
constexpr int N = 21, E = 57, F = 38, P = 210;  // vertices, edges, faces, pairs
constexpr int K = DEGREE;
static_assert(K == 6 || K == 11);
// The factor of the Legendre degree l has the rows R[l-1] to R[l]-1.
#if DEGREE == 6
constexpr int R[] = {0, 9, 12, 16, 19, 21, 25};
#else
constexpr int R[] = {0, 12, 22, 31, 40, 47, 53, 58, 62, 65, 67, 68};
#endif
// Positions in the vector. The names on the right are those of the theorem in
// AnalyticArguments/part2_enumeration.md.
constexpr int L = R[K] * N;    // factors F_l, row by row
constexpr int AL = L;          // one per vertex: Lambda_i, price of the angles
constexpr int SH = AL + N;     // one per edge:   V_e, slope of the transfer between the two faces
constexpr int HG = SH + E;     // six per edge:   u_e and v_e
constexpr int DG = HG + 6 * E; // one per vertex: p_i, price of the degree
constexpr int CW = DG + N;     // one per vertex: not used
constexpr int WT = CW + N;     // beta_1, ..., beta_4, kappa
constexpr int SW = WT + 5;     // one per edge:   g_e
constexpr int ST = SW + E;     // one per edge:   h_e
constexpr int DL = ST + E;     // one per edge:   delta_e >= 0, weak edges
constexpr int OR = DL + E;     // one per edge:   omega_e >= 0, contacts
constexpr int NV = OR + E;     // 1220 for K = 6. Leaves have three further numbers per edge

constexpr int EDGE = 18;       // type of a pair that is an edge
struct Pair { int i, j, c, typ, edge, nopp; };       // c common neighbours, nopp: opposite to so many edges
struct Face { int v[3], e[3], sign[3]; };            // e[a] is opposite to v[a]
struct Edge { int p, opp, face[2], vertex[2]; };     // p: its pair, opp: the pair of its two opposite vertices

struct Graph {
    Pair pair[P];
    Face face[F];
    Edge edge[E];
    int deg[N], id[N][N];

    explicit Graph(const unsigned char *raw) {
        assert(raw[0] == 84 && raw[36] == 10);
        uint32_t a[N] = {};
        for (int i = 1, z = 0; i < N; i++)
            for (int j = 0; j < i; j++, z++) {
                int b = raw[1 + z / 6] - 63;
                assert(0 <= b && b < 64);
                if ((b >> (5 - z % 6)) & 1) {
                    a[i] |= 1u << j;
                    a[j] |= 1u << i;
                }
            }
        int en = 0, pn = 0, fn = 0;
        for (int i = 0; i < N; i++) {
            deg[i] = __builtin_popcount(a[i]);
            assert(4 <= deg[i] && deg[i] <= 8);
            for (int j = i + 1; j < N; j++) {
                bool e = (a[i] >> j) & 1;
                int c = __builtin_popcount(a[i] & a[j]);
                assert(c <= 8);
                id[i][j] = id[j][i] = pn;
                pair[pn] = {i, j, c, e ? EDGE : c, e ? en : -1, 0};
                if (e) {
                    assert(en < E && c == 2);
                    edge[en++].p = pn;
                }
                pn++;
            }
        }
        assert(en == E && pn == P);
        int occ[E] = {};
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                if ((a[i] >> j) & 1)
                    for (int k = j + 1; k < N; k++)
                        if ((a[i] & a[j]) >> k & 1) {
                            assert(fn < F);
                            auto &t = face[fn];
                            t.v[0] = i;
                            t.v[1] = j;
                            t.v[2] = k;
                            for (int l = 0; l < 3; l++) {
                                int p = id[t.v[(l + 1) % 3]][t.v[(l + 2) % 3]];
                                int h = t.e[l] = pair[p].edge;
                                assert(h >= 0 && occ[h] < 2);
                                edge[h].vertex[occ[h]] = t.v[l];
                                edge[h].face[occ[h]] = fn;
                                t.sign[l] = 1 - 2 * occ[h]++;  // +1 in the first face of the edge, -1 in the second
                            }
                            fn++;
                        }
        assert(fn == F);
        for (int h = 0; h < E; h++) {
            assert(occ[h] == 2);
            auto &z = edge[h];
            assert(z.vertex[0] != z.vertex[1]);
            auto &p = pair[z.opp = id[z.vertex[0]][z.vertex[1]]];
            assert(p.edge < 0 && p.c >= 2);
            ++p.nopp;
            p.typ = 9 + p.c;
        }
        // A pair with an isolated common neighbour is below .398. Using only one common
        // neighbour for its lower bound is safe.
        for (auto &p : pair)
            if (p.nopp && p.c >= 3) {
                unsigned bits = a[p.i] & a[p.j];
                for (unsigned k = bits; k; k &= k - 1)
                    if (!(bits & a[__builtin_ctz(k)])) {
                        p.typ = 1;
                        break;
                    }
            }
    }
};
}  // namespace broad
