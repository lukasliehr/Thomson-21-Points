from pathlib import Path

s = Path("../coupled/build/spread.cpp").read_text()


def repl(a, b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a, b)


repl("static double domain[P][2];", "static double domain[P][2];static double add[2*P+1];")
repl(
    "double raw=total;", "total+=add[2*P]*f[DG]*f[DG];grad[DG]+=2*add[2*P]*f[DG]; double raw=total;"
)
repl(
    "if(budget && t.edge>=0)z[p].weak",
    "z[p].p[1]-=.5*add[P+p]*f[DG]*f[DG];z[p].p[0]-=.5*add[p]*f[DG]*f[DG]; if(budget && t.edge>=0)z[p].weak",
)
repl(
    "if(budget && a.edge>=0){",
    "grad[DG]-=dz[p].p[1]*add[P+p]*f[DG];grad[DG]-=dz[p].p[0]*add[p]*f[DG];if(budget && a.edge>=0){",
)
repl(
    "m.start(x);m.enter(x,1,0);",
    "m.start(x);m.enter(x,1,0);m.scale[DG]=.38;out[DG]=sqrt(max(1.e-7,out[DG]));",
)
repl("out[WT+4]=1;", "out[DG]*=out[DG];out[WT+4]=1;")
s += """
extern "C" void condition(const double *cost){memcpy(broad::add,cost,sizeof broad::add);}
"""
Path("build/psearch.cpp").write_text(s)
