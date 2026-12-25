"""Generate the optional numerical proposal from the earlier model."""

from pathlib import Path

src = Path("../../continuum/build")
s = (src / "graph.hpp").read_text().replace("NV=LT+E", "LIFT=LT+E,NV=LIFT+24*F")
Path("graph.hpp").write_text(s)
s = (src / "speed.cpp").read_text()


def repl(a, b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a, b)


repl("double y[21];", "double y[48];")
repl(
    "nodes.push_back(t);",
    """double X[6];
            for(int r=0;r<3;r++){X[r]=axial[t.idx[r]].t-.65;X[3+r]=t.y[4*r]-1.15;}
            int off=21;
            for(double v:X)t.y[off++]=v;
            for(int r=0;r<6;r++)for(int s=r;s<6;s++)t.y[off++]=X[r]*X[s];
            nodes.push_back(t);""",
)
repl("static Grid grids[5];", '#include "../search/lift.hpp"\nstatic Grid grids[5];')
repl("double c[21],rad", "double c[48]={},rad")
repl("inner_product(c,c+21,t.y,y)", "inner_product(c,c+48,t.y,y)")
repl(
    "        double total=-U;",
    """        Metric metric;double alpha=0;
        if(lpass)metric.form(g,&f[LIFT],max(1.e-7,mu*strength[3]));
        double total=-U;""",
)
repl(
    "                if(assessment){\n                    double small",
    """                if(lpass)metric.price(j,face,c,rad,*grid);
                if(assessment){
                    double small""",
)
repl(
    "auto &pt=*op.active[p];",
    "auto &pt=*op.active[p];if(lpass)alpha+=metric.add(j,pt,*grid,&grad[LIFT+24*j],w);",
)
repl(
    "        if(assessment)return total;",
    "        if(assessment)return total;\n        if(lpass)metric.backward(g,&f[LIFT],&grad[LIFT],alpha);",
)
s = s.replace("|| j>=LT)", "|| (j>=LT && j<LIFT))")
repl(
    "m.start(x);m.enter(x,1,1);",
    """m.start(x);m.enter(x,1,0);
    for(int f=0;f<F;f++)for(int i=0;i<24;i++)m.scale[LIFT+24*f+i]=lpass?strength[i<9?0:i<15?1:2]:0;
    """,
)
repl("j>=LT?.003:j>=OR && j<Q2?.0008:1.e-6", "j>=LT?.0005:j>=OR && j<Q2?.00015:1.e-9")
repl("H=13, NS=18", "H=22, NS=24")
repl("double a=domain[p][0],b=domain[p][1];", "double a=domain[p][0],b=domain[p][1];")
repl("hi>.44 ?", "hi>.44 ?")
s += """\nextern "C" void lift_setup(const unsigned char*raw, const double*cent, const double*params,int active){
    using namespace broad;Graph g(raw);lpass=active;setcenters(g,cent);memcpy(strength,params,sizeof strength);
}
extern "C" double metric_beta(const unsigned char*raw, const double*x){
    using namespace broad;Graph g(raw);Metric u;u.form(g,x+LIFT,1.e-9);return u.beta;
}
"""
Path("model.cpp").write_text(s)
