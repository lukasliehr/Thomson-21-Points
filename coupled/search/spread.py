"""Build the numerical fit on the actual endpoints, returning active ranges."""

from pathlib import Path

src = Path("build/refined.cpp").read_text()
q = Path("../prune/plain.cpp").read_text()


def after(s, left, right):
    return s[s.index(left) : s.index(right, s.index(left))]


for a, b in [
    ("Node axial", "    alignas(64) double values"),
    ("    void select(", "    void init("),
    ("    void faces()", "};\n"),
]:
    start, end = q.index(a), q.index(b, q.index(a))
    text = after(src, a, b)
    if a.startswith("    void select"):
        text = text[: text.index("double X[6];")] + text[text.index("reg.push_back(t);") :]
    if "faces()" in a:
        text = after(src, a, "};\n#include")
    q = q[:start] + text + q[end:]
i = q.index("                int p=g.edge[e].p;\n                auto in")
j = q.index("            for(int j=0;j<F;j++)", i)
q = (
    q[:i]
    + after(
        src,
        "                int p=g.edge[e].p;\n                for(int i=0;i<grid->G",
        "            for(int j=0;j<F;j++)",
    )
    + q[j:]
)
q = q.replace("grid->axial[i]", "grid->edge[e][i]").replace(
    "grid->axial[pt.idx[l]]", "grid->edge[e][pt.idx[l]]"
)
q = q.replace(
    "static Grid grids[5];",
    "static double envelope[E][MAXG];static double span[E][3];static Grid grids[5];",
)
q = q.replace(
    "double he[E][MAXG];", "double he[E][MAXG]; if(assessment) memset(envelope,0,sizeof envelope);"
)
q = q.replace(
    "total+=small;",
    """total+=small;
                    double z[3][MAXG];
                    for(auto &row:z)fill_n(row,MAXG,1.e6);
                    for(auto &a:grid->region[j]){
                        double v=cost(a,c,rad)-small;
                        for(int l=0;l<3;l++)z[l][a.idx[l]]=min(z[l][a.idx[l]],v);
                    }
                    for(int l=0;l<3;l++)for(int k=0;k<grid->G;k++)
                        envelope[face.e[l]][k]+=z[l][k];""",
)
q += """
extern "C" void getspread(double *out,int stage){
    using namespace broad;
    auto &g=grids[stage];
    for(int e=0;e<E;e++)for(int k=0;k<g.G;k++){
        *out++=g.edge[e][k].t;
        *out++=envelope[e][k];
    }
}
"""
Path("build/spread.cpp").write_text(
    q.replace('"graph.hpp"', "<graph.hpp>").replace(
        "using Vec =", "static_assert(NV==1391);using Vec ="
    )
)
