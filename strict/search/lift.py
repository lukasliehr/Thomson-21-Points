from higher import *

d = tree / "coupled/build"
(p / "lifted.hpp").write_text(graph((d / "graph.hpp").read_text()))
(p / "movelens.hpp").write_text((d / "refined.hpp").read_text())
s = extend((d / "refined.cpp").read_text())
s = s.replace('#include "graph.hpp"', '#include "lifted.hpp"').replace(
    '#include "refined.hpp"', '#include "movelens.hpp"'
)
s = s.replace(
    "static double domain[P][2];",
    """static double domain[P][2],mesh[E][MAXG];
extern "C" void pickaxes(const double *v,int n){
    for(auto &e:mesh)for(int k=0;k<n;k++)e[k]=*v++;
}""",
)
s = s.replace("std::min(std::max(axial[i].t,lo),hi)", "std::min(std::max(mesh[e][i],lo),hi)")
s = s.replace(
    "grids[0].init(14,80);grids[1].init(18,96);grids[2].init(25,152);grids[3].init(36,256);grids[4].init(61,400);",
    "grids[0].init(14,112);grids[1].init(18,152);grids[2].init(21,224);grids[3].init(25,296);grids[4].init(32,384);",
)
s = s.replace(
    ".00015,.000050,.000013,.0000035,.00000055", ".000030,.000009,.000003,.000001,.00000033"
)
s = s.replace("score<anchor-.002", "score<anchor-.0007")
s = s.replace("static Grid grids[5];", "static double envelope[E][MAXG];static Grid grids[5];")
s = s.replace(
    "double he[E][MAXG];", "double he[E][MAXG]; if(assessment) memset(envelope,0,sizeof envelope);"
)
s = s.replace(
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
s += """
extern "C" void getspread(double *out,int stage){
    using namespace broad;
    auto &g=grids[stage];
    for(int e=0;e<E;e++)for(int k=0;k<g.G;k++){
        *out++=g.edge[e][k].t;
        *out++=envelope[e][k];
    }
}
"""
(p / "lifted.cpp").write_text(s)
