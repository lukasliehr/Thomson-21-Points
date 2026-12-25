from pathlib import Path

src = Path(__file__).resolve().parents[1]
base = src.parent
p = src / "build"
p.mkdir(exist_ok=True)
s = (base / "coupled/build/spread.cpp").read_text()


def repl(a, b):
    global s
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a, b)


repl("int G,M;vector<Tpoints> nodes;", "int G,M;vector<Tpoints> nodes;")
repl(
    "static double domain[P][2];",
    """static double domain[P][2],mesh[E][MAXG];
extern "C" void pickaxes(const double *v,int n){
    for(auto &e:mesh)for(int k=0;k<n;k++)e[k]=*v++;
}""",
)
repl("std::min(std::max(axial[i].t,lo),hi)", "std::min(std::max(mesh[e][i],lo),hi)")
repl(
    "grids[0].init(15,96);grids[1].init(19,104);grids[2].init(25,160);grids[3].init(31,200);grids[4].init(41,280);",
    """grids[0].init(14,112);grids[1].init(18,152);grids[2].init(21,224);grids[3].init(25,296);grids[4].init(32,384);""",
)
repl(".00031,.000062,.000019,.000005,.0000018", ".000030,.000009,.000003,.000001,.00000033")
repl("score<anchor-.002", "score<anchor-.0007")
repl("H=29, NS=24", "H=29, NS=16")
(p / "mesh.cpp").write_text(s)
