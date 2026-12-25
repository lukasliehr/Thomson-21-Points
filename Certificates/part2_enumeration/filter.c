/* Filter for plantri 5.8, called for every 4-connected triangulation with 21 vertices.
   Triangulations with a degree above 8 are discarded. The others are counted by their degrees: no vertex of degree 7
   or 8, one of degree 7, two, three or more, at least one of degree 8. In the last three classes the inequality of the
   degrees (step 2.1) excludes a triangulation if its value is positive. All others are written. */
#define FILTER degree_test
#define SUMMARY degree_summary
#include "build/degree_table.h"
#include <assert.h>
#ifdef NDEBUG
#error Assertions required
#endif
static long long census[5], left[5];
static int degree_test(int aut, int proper, int mirror) {
    assert(nv == 21 && ne == 114);
    int h = 0;
    for (int i = 0; i < 21; i++) {
        int d = degree[i];
        if (d > 8) return FALSE;
        assert(d >= 4);
        if (d == 8) h = 4;
        if (d == 7 && h < 3) ++h;
    }
    ++census[h];
    if (h >= 2) {
        long long b = deg_base;
        int count = 0;
        for (int i = 0; i < 21; i++) {
            int j = degree[i] - 4;
            b += deg_vertex[j];
            EDGE *start = firstedge[i], *e = start;
            do {
                int u = e->end, v = e->next->end;
                if (u > i && v > i) {
                    b += deg_face[25 * j + 5 * (degree[u] - 4) + (degree[v] - 4)];
                    ++count;
                }
                e = e->next;
            } while (e != start);
        }
        assert(count == 38);
        if (b > 0) return FALSE;
    }
    ++left[h];
    return TRUE;
}
static void degree_summary(void) {
    for (int i = 0; i < 5; i++) fprintf(stderr, "class %d %lld %lld\n", i, census[i], left[i]);
}
