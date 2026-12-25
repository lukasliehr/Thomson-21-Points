"""Generate the optional bounded numerical fit. Never used by the verifier."""

from pathlib import Path

src = Path("model.cpp").read_text()


def repl(a, b):
    global src
    if src.count(a) != 1:
        raise RuntimeError(a)
    src = src.replace(a, b)


repl("struct Grid {", "static double domain[P][2];\nstruct Grid {")
repl("side[19][MAXM]", "side[P][MAXM]")
repl("values[19][11][MAXM]", "values[P][11][MAXM]")
i = src.index("        for(int c=0;c<19;c++)")
j = src.index("        for(int i=0;i<g;i++){", i)
src = (
    src[:i]
    + """    }
    void radial(const Graph &graph){
        const int m=M;
        for(int c=0;c<P;c++) {
            if(graph.pair[c].edge>=0)continue;
            double lo=domain[c][0],hi=domain[c][1];
            for(int i=0;i<m;i++){
            auto &z=side[c][i]; int t=m*3/4;
            z.init(lo<.44 && hi>.44 ? (i<t?lo+(.44-lo-1e-12)*i/(t-1):.440000001+(hi-.440000001)*(i-t)/(m-1-t)):lo+(hi-lo)*i/(m-1));
            values[c][0][i]=z.f;
            for(int j=0;j<K;j++)values[c][1+j][i]=-z.p[j];
            values[c][7][i]=-z.r[0];values[c][8][i]=-z.r[1];
            values[c][9][i]=(z.t>.44000000001);values[c][10][i]=std::max(0.,z.t-.44);
            }
        }
    }
    void faces(){
        const int g=G;
"""
    + src[j:]
)
repl("if(t.weak>2)", "if(t.weak>1)")
repl(
    "t.y[15+l]=a>=.44?b+c-1-a:0.;",
    """double z=max(0.,(.59-a)/.15);
                t.y[15+l]=a>=.44?(b+c-1-a)*z*z:0.;""",
)
repl("if(typ==1 || (typ>=11 && typ<18))", "if(g.pair[typ].nopp)")
repl("direct(t.typ,z[p]", "direct(p,z[p]")
repl("grid->side[t.typ]", "grid->side[p]")
repl(
    "m.start(x);m.enter(x,1,1);",
    """m.start(x);m.enter(x,1,1);
    for(auto &grid:grids)grid.radial(G);""",
)
repl("grids[4].init(44,352);", "grids[4].init(44,352);for(auto &g:grids)g.faces();")
repl("static int status[E];", "static int status[E];")
repl("std::memcpy(status,fixed,sizeof status);", "std::memcpy(domain,fixed,sizeof domain);")
i = src.index("            double he[E][MAXG];")
j = src.index("            for(int j=0;j<F;j++)", i)
src = (
    src[:i]
    + """            double he[E][MAXG];
            for(int e=0;e<E;e++){
                int p=g.edge[e].p;
                auto in=[&](int i){
                    double x=grid->axial[i].t;
                    if(x<.44 && domain[p][0]>=.44)return false;
                    if(x>=.44 && domain[p][1]<.44)return false;
                    return true;
                };
                for(int i=0;i<grid->G;i++) {
                    double x=grid->axial[i].t;
                    bool legal=in(i) && (x>=domain[p][0] || i+1==grid->G || grid->axial[i+1].t>domain[p][0])
                          && (x<=domain[p][1] || !i || grid->axial[i-1].t<domain[p][1]);
                    he[e][i]=.5*z[p].eval(grid->axial[i])+(legal?0:4.);
                }
            }
"""
    + src[j:]
)
repl("m.grid=&grids[4];report[0]=m.objective(x,y,false,true);", "report[0]=0;")
repl("m.grid=&grids[stage];", "if(!schedule[stage])continue;m.grid=&grids[stage];")
repl(
    "report[stage+1]=m.objective(x,y,false,true);",
    "report[stage+1]=m.objective(x,y,false,true);report[0]=report[stage+1];",
)
# Reset nonnegative multipliers which the original fit set to zero.
repl("out[j]=sqrt(max(1.e-6,out[j]));", "out[j]=sqrt(max(j>=OR && j<Q2?.0008:1.e-6,out[j]));")
Path("fit.cpp").write_text(src)
# The additional 57 slots multiply a taper on the weak support inequality.
s = src
repl("double y[18];", "double y[21];")
repl("double c[18],rad", "double c[21],rad")
repl("c,c+18,t.y", "c,c+21,t.y")
repl("scale[LT+i]=g.pair[g.edge[i].opp].nopp==1?1.1:0.;", "scale[LT+i]=.55;")
repl("t.y[4*l]=acos", "t.y[18+l]=t.y[12+l]*(.44-a)/.141; t.y[4*l]=acos")
repl("c[12+l]=f[DL+e]*f[DL+e];", "c[12+l]=f[DL+e]*f[DL+e];c[18+l]=f[LT+e]*f[LT+e];")
repl(
    "grad[DL+e]+=w*pt.y[12+l]*2*f[DL+e];",
    "grad[DL+e]+=w*pt.y[12+l]*2*f[DL+e];grad[LT+e]+=w*pt.y[18+l]*2*f[LT+e];",
)
repl(
    "for(int e=0;e<E;e++){double a=f[LT+e]*f[LT+e];z[g.edge[e].p].crowd-=a;z[g.edge[e].opp].crowd+=a;}",
    "",
)
repl(
    "for(int e=0;e<E;e++)grad[LT+e]=2*f[LT+e]*(dz[g.edge[e].opp].crowd-dz[g.edge[e].p].crowd);", ""
)
repl("if(t.weak){", "{")
repl("j>=OR && j<Q2?.0008:1.e-6", "j>=LT?.003:j>=OR && j<Q2?.0008:1.e-6")
Path("fit.cpp").write_text(src)
