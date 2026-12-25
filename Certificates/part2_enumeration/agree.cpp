// Step 2.3. The product of an edge is the same number in both of its faces.
//
//     agree shared_table.bin INPUT OUTPUT
//
// The products are divided into 20 intervals. For every edge and every interval a price is added to one of the two faces
// and subtracted from the other. If the sum of the minima over all faces, plus the constant terms, is positive, the
// triangulation is no completion of a minimizer. The prices come from three rounds of a fixed rule. OUTPUT contains the
// records that are left. Triangulations with a pair of vertices with five common neighbours, or with three isolated ones,
// are excluded by step 1.10.
#include "graph.hpp"
#include <climits>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <vector>
using namespace broad;
using I = int64_t;
constexpr int M = 20, ROUNDS = 3, DAMPING = 35, HIGH = 1500000000;
static I base, vertex[5];
static std::vector<int32_t> table;

static bool impossible_pair(const Graph &g) {
    unsigned adj[N] = {};
    for (auto &p : g.pair)
        if (p.edge >= 0) {
            adj[p.i] |= 1u << p.j;
            adj[p.j] |= 1u << p.i;
        }
    for (auto &p : g.pair) {
        if (p.c >= 5) return true;
        if (p.c >= 3) {
            unsigned bits = adj[p.i] & adj[p.j];
            int isolated = 0;
            for (unsigned a = bits; a; a &= a - 1) isolated += !(adj[__builtin_ctz(a)] & bits);
            if (isolated >= 3) return true;
        }
    }
    return false;
}

// Minimum of p[i][j][k] + a[i] + b[j] + c[k], and the minima u, v, w with one index fixed.
static int minima(const int32_t *p, const int *a, const int *b, const int *c, int *u, int *v, int *w) {
    std::fill_n(v, M, HIGH);
    std::fill_n(w, M, HIGH);
    int total = HIGH;
    for (int i = 0; i < M; i++) {
        int r = HIGH;
        for (int j = 0; j < M; j++, p += M) {
            int h = a[i] + b[j], s = HIGH;
            for (int k = 0; k < M; k++) {
                int z = p[k] + h + c[k];
                w[k] = std::min(w[k], z);
                s = std::min(s, z);
            }
            v[j] = std::min(v[j], s);
            r = std::min(r, s);
        }
        u[i] = r;
        total = std::min(total, r);
    }
    return total;
}

static bool excluded(const Graph &g) {
    const int32_t *prices[F];
    I start = base;
    for (int i = 0; i < N; i++) start += vertex[g.deg[i] - 4];
    for (int j = 0; j < F; j++) {
        int d = 0;
        for (int i : g.face[j].v) d = 5 * d + g.deg[i] - 4;
        prices[j] = table.data() + M * M * M * d;
    }
    int add[2][E][M] = {}, low[2][E][M];
    for (int round = 0; round <= ROUNDS; round++) {
        I sum = start;
        for (int j = 0; j < F; j++) {
            const auto &h = g.face[j];
            const int x = h.e[0], y = h.e[1], z = h.e[2], i = h.sign[0] < 0, r = h.sign[1] < 0, l = h.sign[2] < 0;
            sum += minima(prices[j], add[i][x], add[r][y], add[l][z], low[i][x], low[r][y], low[l][z]);
        }
        if (sum > 0) return true;
        for (int i = 0; i < E; i++) {
            int least[2];
            for (int j = 0; j < 2; j++) least[j] = *std::min_element(low[j][i], low[j][i] + M);
            for (int k = 0; k < M; k++) {
                I diff = I(low[1][i][k]) - least[1] - low[0][i][k] + least[0];
                add[0][i][k] = int(std::clamp<I>(add[0][i][k] + diff * DAMPING / 100, -100000000, 100000000));
                add[1][i][k] = -add[0][i][k];
            }
        }
    }
    return false;
}

int main(int argc, char **argv) {
    assert(argc == 4);
    std::ifstream f(argv[1], std::ios::binary);
    I head[7];
    assert(f.read((char *)head, sizeof head) && head[0] == M);
    base = head[1];
    std::copy(head + 2, head + 7, vertex);
    for (int j = 1; j < 7; j++) assert(std::abs(head[j]) <= 1000000000000LL);
    table.resize(125 * M * M * M);
    assert(f.read((char *)table.data(), table.size() * 4) && f.peek() == EOF);
    for (int a : table) assert(a >= 0 && a <= 900000000);
    std::ifstream in(argv[2], std::ios::binary);
    std::ofstream out(argv[3], std::ios::binary);
    assert(in.good() && out.good());
    unsigned char record[37];
    long all = 0, pairs = 0, left = 0;
    while (in.read((char *)record, 37)) {
        ++all;
        Graph g(record);
        if (impossible_pair(g)) {
            ++pairs;
            continue;
        }
        if (!excluded(g)) {
            ++left;
            out.write((char *)record, 37);
        }
    }
    assert(in.eof() && in.gcount() == 0);
    out.close();
    assert(out.good());
    std::cout << all << " " << pairs << " " << left << std::endl;
}
