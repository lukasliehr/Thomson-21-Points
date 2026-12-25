"""Restrict each numerical scan to the selected face intervals before optimization."""

from pathlib import Path

src = Path("fit.cpp").read_text()


def repl(a, b):
    global src
    assert src.count(a) == 1, a
    src = src.replace(a, b)


repl(
    "int G,M;vector<Tpoints> nodes;",
    """int G,M;vector<Tpoints> nodes;
    vector<Tpoints> region[F];
    void select(const Graph &graph){
        for(int j=0;j<F;j++){
            auto &face=graph.face[j];
            bool ok[3][MAXG];
            for(int l=0;l<3;l++){
                int p=graph.edge[face.e[l]].p;
                for(int i=0;i<G;i++) {
                    double t=axial[i].t;
                    bool allowed=(t<.44?domain[p][0]<.44:domain[p][1]>.44);
                    double a=domain[p][0],b=domain[p][1];
                    ok[l][i]=allowed && (t>=a || i==G-1 || axial[i+1].t>a)
                        && (t<=b || i==0 || axial[i-1].t<b);
                }
            }
            auto &v=region[j];v.clear();
            for(auto &t:nodes) if(ok[0][t.idx[0]] && ok[1][t.idx[1]] && ok[2][t.idx[2]])v.push_back(t);
            if(v.empty())v.push_back(nodes[0]);
        }
    }""",
)
repl("void allocate(Support& op", "void allocate(int faceId,Support& op")
repl("for(auto &t:grid->nodes)", "for(auto &t:grid->region[faceId])")
repl("for(auto &a:grid->nodes)", "for(auto &a:grid->region[j])")
repl("allocate(op,c,rad)", "allocate(j,op,c,rad)")
repl("for(auto &grid:grids)grid.radial(G);", "")
repl("m.grid=&grids[stage];", "m.grid=&grids[stage];m.grid->radial(G);m.grid->select(G);")
repl("H=18, NS=20", "H=13, NS=18")
repl("score<anchor-.015", "score<anchor-.005")
repl("if(objective(x,h,false,true)<anchor)x=save;", "x=save;")
repl(
    "grids[1].init(22,144);grids[2].init(29,208);grids[3].init(36,256);grids[4].init(44,352);",
    "grids[1].init(19,104);grids[2].init(25,160);grids[3].init(31,200);grids[4].init(41,280);",
)
repl(".00031,.00008,.000021,.000006,.000002", ".00031,.000062,.000019,.000005,.0000018")
Path("speed.cpp").write_text(src)
