// Proposal engine only. The angular Schur complement and its derivative
// use the ideas of the 23 point angular metric search.
extern "C" void dposv_(const char *, int *, int *, double *, int *, double *, int *, int *);
extern "C" void dsyevd_(const char *, const char *, int *, double *, int *, double *, double *,
                        int *, int *, int *, int *);
static constexpr int rank_slot[6][2] = {{0, 0}, {1, 1}, {2, 2}, {0, 1}, {0, 2}, {1, 2}};
static double ctau[E], a0[F][3], jac[F][3][3], strength[4] = {1., 1., 1., 1.};
static int lpass = 0;
struct Metric {
    double W[F][3][3], Wi[F][3][3], Gm[F][3][3], Bm[F][3][3];
    double K[E][N], Q[E][E], weights[E], beta;
    void form(const Graph &graph, const double *z, double temp) {
        double C[E][N] = {}, D[N][N] = {};
        memset(Q, 0, sizeof Q);
        for (int f = 0; f < F; f++) {
            const double *l = z + 24 * f;
            auto &w = W[f], &r = Wi[f], &g = Gm[f], &b = Bm[f];
            const auto &face = graph.face[f];
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) {
                    w[i][j] = (i == j ? .0001 : 0) +
                              inner_product(l + i * 3, l + 3 * i + 3, l + 3 * j, 0.);
                    g[i][j] = jac[f][i][j] + l[15 + 3 * i + j];
                    C[face.e[j]][face.v[i]] += g[i][j];
                }
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++)
                    r[i][j] = w[(i + 1) % 3][(j + 1) % 3] * w[(i + 2) % 3][(j + 2) % 3] -
                              w[(i + 1) % 3][(j + 2) % 3] * w[(i + 2) % 3][(j + 1) % 3];
            double d = inner_product(w[0], w[0] + 3, r[0], 0.);
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) {
                    r[i][j] /= d;
                    D[face.v[i]][face.v[j]] += r[i][j];
                }
            for (int a = 0; a < 6; a++) {
                auto [i, j] = rank_slot[a];
                double v = b[i][j] = b[j][i] = l[9 + a];
                Q[face.e[i]][face.e[j]] += v;
                if (i != j)
                    Q[face.e[j]][face.e[i]] += v;
            }
        }
        int n = N, m = E, info;
        memcpy(K, C, sizeof K);
        dposv_("L", &n, &m, *D, &n, *K, &n, &info);
        assert(!info);
        for (int i = 0; i < E; i++)
            for (int j = i; j < E; j++)
                Q[j][i] = Q[i][j] += 2 * inner_product(C[i], C[i] + N, K[j], 0.);
        double work[12000], eig[E];
        int iw[1024], lw = 12000, li = 1024;
        dsyevd_("V", "L", &m, *Q, &m, eig, work, &lw, iw, &li, &info);
        assert(!info);
        double total = 0;
        for (int k = 0; k < E; k++)
            total += weights[k] = exp((eig[0] - eig[k]) / temp);
        beta = eig[0] - temp * log(total);
        for (double &v : weights)
            v /= total;
        for (auto &b : Bm)
            for (int i = 0; i < 3; i++)
                b[i][i] -= .5 * beta;
    }
    void price(int f, const Face &face, double *c, double rad[3][MAXG], const Grid &grid) const;
    double add(int f, const Tpoints &t, const Grid &grid, double *grad, double w) const;
    void backward(const Graph &graph, const double *z, double *grad, double a) const;
};
static double center[F][3];
static void setcenters(const Graph &graph, const double *c) {
    memcpy(ctau, c, sizeof ctau);
    double sum[N] = {};
    for (int f = 0; f < F; f++) {
        auto &t = center[f];
        for (int i = 0; i < 3; i++)
            t[i] = c[graph.face[f].e[i]];
        double d = sqrt(1 + 2 * t[0] * t[1] * t[2] - t[0] * t[0] - t[1] * t[1] - t[2] * t[2]);
        for (int i = 0; i < 3; i++) {
            int j = (i + 1) % 3, k = (i + 2) % 3;
            sum[graph.face[f].v[i]] += a0[f][i] = atan2(d, t[i] - t[j] * t[k]);
            jac[f][i][i] = -1 / d;
            jac[f][i][j] = (t[k] - t[i] * t[j]) / ((1 - t[j] * t[j]) * d);
            jac[f][i][k] = (t[j] - t[i] * t[k]) / ((1 - t[k] * t[k]) * d);
        }
    }
    for (int f = 0; f < F; f++)
        for (int i = 0; i < 3; i++) {
            int v = graph.face[f].v[i];
            a0[f][i] += (2 * pi - sum[v]) / graph.deg[v];
        }
}
inline void Metric::price(int f, const Face &face, double *c, double rad[3][MAXG],
                          const Grid &grid) const {
    // Apply the general form on (t-.65, alpha-1.15), using 6 linear,
    // 21 quadratic entries. Diagonal product terms are radial.
    double D[6], H[6][6] = {}, A[3][6];
    for (int i = 0; i < 3; i++) {
        D[i] = .65 - center[f][i];
        D[i + 3] = 1.15 - a0[f][i];
        for (int j = 0; j < 3; j++) {
            A[i][j] = -Gm[f][i][j];
            A[i][3 + j] = double(i == j);
            H[i][j] = -.5 * Bm[f][i][j];
        }
    }
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++)
            for (int k = 0; k < 3; k++)
                for (int m = 0; m < 3; m++)
                    H[i][j] -= A[k][i] * W[f][k][m] * A[m][j];
    double con = 0;
    for (int i = 0; i < 6; i++) {
        double v = inner_product(H[i], H[i] + 6, D, 0.);
        con += D[i] * v;
        c[21 + i] = 2 * v;
    }
    int z = 27;
    for (int i = 0; i < 6; i++)
        for (int j = i; j < 6; j++)
            c[z++] = (i == j ? 1. : 2.) * H[i][j];
    for (int i = 0; i < grid.G; i++)
        rad[0][i] += con;
}
inline double Metric::add(int f, const Tpoints &t, const Grid &grid, double *grad, double w) const {
    double d[3], r[3], s[3];
    for (int i = 0; i < 3; i++)
        d[i] = grid.axial[t.idx[i]].t - center[f][i];
    for (int i = 0; i < 3; i++)
        r[i] = t.y[4 * i] - a0[f][i] - inner_product(Gm[f][i], Gm[f][i] + 3, d, 0.);
    for (int i = 0; i < 3; i++) {
        s[i] = 2 * w * inner_product(W[f][i], W[f][i] + 3, r, 0.);
        for (int j = 0; j < 3; j++) {
            grad[3 * i + j] -= 2 * w * r[i] * r[j];
            grad[15 + 3 * i + j] += s[i] * d[j];
        }
    }
    for (int k = 0; k < 6; k++) {
        auto [i, j] = rank_slot[k];
        grad[9 + k] -= (i == j ? .5 : 1.) * w * d[i] * d[j];
    }
    return .25 * w * inner_product(d, d + 3, d, 0.);
}
inline void Metric::backward(const Graph &graph, const double *z, double *grad, double a) const {
    double p[E][E] = {}, r[N][N] = {}, s[E][N] = {};
    for (int k = 0; k < E && weights[k] > 1.e-16; k++) {
        double w = a * weights[k], v[N] = {};
        for (int i = 0; i < E; i++)
            for (int j = 0; j < N; j++)
                v[j] += K[i][j] * Q[k][i];
        for (int i = 0; i < E; i++) {
            double t = w * Q[k][i];
            for (int j = 0; j < E; j++)
                p[i][j] += t * Q[k][j];
            for (int j = 0; j < N; j++)
                s[i][j] += 4 * t * v[j];
        }
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                r[i][j] += 4 * w * v[i] * v[j];
    }
    for (int f = 0; f < F; f++) {
        double *g = grad + 24 * f;
        const auto &face = graph.face[f];
        auto &u = Wi[f];
        for (int k = 0; k < 6; k++) {
            auto [i, j] = rank_slot[k];
            g[9 + k] += (i == j ? 1. : 2.) * p[face.e[i]][face.e[j]];
        }
        double dl[3][3] = {};
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                g[15 + 3 * i + j] += s[face.e[j]][face.v[i]];
                double v = g[3 * i + j];
                for (int k = 0; k < 3; k++)
                    for (int m = 0; m < 3; m++)
                        v += u[i][k] * r[face.v[k]][face.v[m]] * u[j][m];
                for (int k = 0; k < 3; k++)
                    dl[i][k] += v * z[f * 24 + 3 * j + k];
            }
        memcpy(g, dl, sizeof dl);
    }
}
