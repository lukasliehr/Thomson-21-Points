"""Generate proposal variants with cut endpoints and a denser pricing pass."""

from pathlib import Path

src = Path("model.cpp").read_text()


def repl(a, b):
    global src
    assert src.count(a) == 1, a
    src = src.replace(a, b)


repl("H=22, NS=24, MAXG=48, MAXM=384;", "H=23, NS=24, MAXG=72, MAXM=448;")
repl("Node axial[MAXG], side[P][MAXM];", "Node axial[MAXG], side[P][MAXM], edge[E][MAXG];")
i = src.index("    void select(")
j = src.index("    void init(", i)
start = src.index("            Tpoints t={};")
end = src.index("            nodes.push_back(t);", start)
x = (
    src[start:end]
    .replace("axial[i]", "edge[face.e[0]][i]")
    .replace("axial[j]", "edge[face.e[1]][j]")
    .replace("axial[k]", "edge[face.e[2]][k]")
    .replace("axial[t.idx[r]]", "edge[face.e[r]][t.idx[r]]")
)
src = (
    src[:i]
    + """    void select(const Graph &graph){
        for(int e=0;e<E;e++){
            int p=graph.edge[e].p;
            double lo=domain[p][0],hi=domain[p][1];
            if(hi<=.44000000001)hi=std::min(.43999999999999,hi);
            if(lo>=.43999999999)lo=std::max(.44000000000001,lo);
            for(int i=0;i<G;i++)edge[e][i].init(std::min(std::max(axial[i].t,lo),hi));
        }
        for(int f=0;f<F;f++){
            const auto &face=graph.face[f];
            auto &reg=region[f];reg.clear();
            int lim[3][2];
            for(int u=0;u<3;u++){
                Node *n=edge[face.e[u]];
                int &l=lim[u][0],&r=lim[u][1];l=0;r=G;
                while(l<r-1 && n[l].t==n[l+1].t)l++;
                while(r>l+1 && n[r-1].t==n[r-2].t)r--;
            }
            for(int i=lim[0][0];i<lim[0][1];i++)for(int j=lim[1][0];j<lim[1][1];j++)for(int k=lim[2][0];k<lim[2][1];k++){
"""
    + x
    + """            reg.push_back(t);
          }
          if(reg.empty())reg.push_back({});
        }
    }
"""
    + src[j:]
)
i = src.index("        for(int i=0;i<g;i++)for(int j=0;j<g;j++)for(int k=0;k<g;k++) {")
j = src.index('};\n#include "../search/lift.hpp"', i)
src = (
    src[:i]
    + """    }
"""
    + src[j:]
)
i = src.index("                int p=g.edge[e].p;\n                auto in")
j = src.index("            for(int j=0;j<F;j++)", i)
src = (
    src[:i]
    + """                int p=g.edge[e].p;
                for(int i=0;i<grid->G;i++)he[e][i]=.5*z[p].eval(grid->edge[e][i]);
            }
"""
    + src[j:]
)
src = src.replace("grid->axial[i]", "grid->edge[e][i]").replace(
    "grid->axial[pt.idx[l]]", "grid->edge[e][pt.idx[l]]"
)
repl(
    "double u=(i<sep?.3007+.1392999*i/(sep-1):.44+.352*(i-sep)/(g-sep-1));",
    "double u=(i<sep?.299+.14099999*i/(sep-1):.44+.352*(i-sep)/(g-sep-1));",
)
repl(
    "grids[0].init(15,96);grids[1].init(19,104);grids[2].init(25,160);grids[3].init(31,200);grids[4].init(41,280);",
    """grids[0].init(14,80);grids[1].init(18,96);grids[2].init(25,152);grids[3].init(36,256);grids[4].init(61,400);""",
)
repl(".00031,.000062,.000019,.000005,.0000018", ".00015,.000050,.000013,.0000035,.00000055")
repl("j>=LT?.0005:j>=OR && j<Q2?.00015:1.e-9", "1.e-10")
repl("score<anchor-.005", "score<anchor-.002")
repl('#include "../search/lift.hpp"', '#include "refined.hpp"')
s = (
    Path("../search/lift.hpp")
    .read_text()
    .replace("grid.axial[t.idx[i]]", "grid.edge[metric_id[f][i]][t.idx[i]]")
)
Path("refined.hpp").write_text(
    "static int metric_id[38][3];\n"
    + s.replace("t[i] = c[graph.face[f].e[i]]", "t[i]=c[metric_id[f][i]=graph.face[f].e[i]]")
)
Path("refined.cpp").write_text(src)
