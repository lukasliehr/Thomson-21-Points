// Optional discovery of large common plane subgraphs. The output is rechecked in Python.
#include <bit>
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <cassert>
using namespace std;
constexpr int N = 21, all = (1 << N) - 1;
int t[N], a[N], either[N], place[N], ord[N], miss[N], edges[N][N], limit;
array<int, N> image;
multimap<uint64_t, array<int, N>> reps;
int degree(int set) { return __builtin_popcount(set); }
void visit(int depth, int done, int used, uint64_t cut) {
    if (depth == N) {
        reps.emplace(cut, image);
        return;
    }
    int x = ord[depth];
    int links = t[x] & done;
    int opt = all ^ used;
    for (int bits = links; bits; bits &= bits - 1) {
        int u = __builtin_ctz(bits), v = image[u];
        bool can = degree(t[x]) > 4 && degree(t[u]) - degree(miss[u]) > 4 && !(t[x] & miss[u]) &&
                   __builtin_popcountll(cut) < limit;
        opt &= can ? either[v] : a[v];
    }
    for (int bs = opt; bs; bs &= bs - 1) {
        int y = __builtin_ctz(bs), lost = 0;
        uint64_t extra = 0;
        bool ok = true;
        for (int bits = links; bits; bits &= bits - 1) {
            int u = __builtin_ctz(bits), v = image[u];
            if (!(a[y] >> v & 1)) {
                if (lost & t[u]) {
                    ok = false;
                    break;
                }
                lost |= 1 << u;
                extra |= uint64_t(1) << edges[x][u];
            }
        }
        if (!ok || degree(t[x]) - degree(lost) < 4 || __builtin_popcountll(cut | extra) > limit)
            continue;
        int need = degree(t[x]) - degree(a[y]);
        if (degree(lost | ((t[x] & ~done))) < need)
            continue;
        image[x] = y;
        miss[x] = lost;
        for (int bits = lost; bits; bits &= bits - 1)
            miss[__builtin_ctz(bits)] |= 1 << x;
        visit(depth + 1, done | (1 << x), used | (1 << y), cut | extra);
        for (int bits = lost; bits; bits &= bits - 1)
            miss[__builtin_ctz(bits)] ^= 1 << x;
        miss[x] = 0;
    }
}
int main() {
    cin >> limit;
    for (int i = 0; i < 57; i++) {
        int x, y;
        cin >> x >> y;
        t[x] |= 1 << y;
        t[y] |= 1 << x;
        edges[x][y] = edges[y][x] = i;
    }
    for (int done = 0, i = 0; i < N; i++) {
        int best = -100, x = -1;
        for (int j = 0; j < N; j++)
            if (!(done >> j & 1)) {
                int q = degree(t[j] & done) * 10 + 6 - degree(t[j]);
                if (q > best)
                    x = j, best = q;
            }
        done |= 1 << x;
        ord[i] = x;
    }
    int k, m;
    while (cin >> k >> m) {
        fill_n(a, N, 0);
        for (int j = 0; j < m; j++) {
            int u, v;
            cin >> u >> v;
            a[u] |= 1 << v;
            a[v] |= 1 << u;
        }
        for (int i = 0; i < N; i++) {
            either[i] = a[i];
            for (int j = 0; j < N; j++)
                if (j != i && degree(a[i] & a[j]) >= 2)
                    either[i] |= 1 << j;
        }
        reps.clear();
        visit(0, 0, 0, 0);
        cout << k << " " << reps.size() << "\n";
        for (auto &[key, perm] : reps) {
            cout << key;
            for (int v : perm)
                cout << " " << v;
            cout << "\n";
        }
        cout << flush;
    }
}
