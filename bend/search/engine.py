from pathlib import Path

src = Path(__file__).resolve().parents[2]
d = src / "bend/build"
s = (d / "tangent.cpp").read_text()
a = (src / "crown59/search/adaptive.py").read_text()


def repl(x, y):
    global s
    assert s.count(x) == 1, x
    s = s.replace(x, y)


def change(x, y, p):
    global s
    i = s.index(x)
    s = s[:i] + p + s[s.index(y, i) :]


def extract(tag):
    k = a.index("'''", a.index(tag)) + 3
    return a[k : a.index("'''", k)]


repl("H=23, NS=24, MAXG=72, MAXM=448;", "H=23, NS=24, MAXG=97, MAXM=448;")
repl(
    "edge[e][i].init(std::min(std::max(mesh[e][i],lo),hi));", "edge[e][i].init(lo+(hi-lo)*i/(G-1));"
)
code = s[s.index("            Tpoints t={};") : s.index("            reg.push_back(t);")]
code = code.replace("Tpoints t={};", "t={};").replace("continue;", "return false;")
change(
    "            int lim[3][2];",
    "    void init(int g,int m)",
    extract("change('            int lim").replace("/12", "/10")
    + code
    + """
        return true;
    }
""",
)
repl("struct Support { const Tpoints *active[NS]; int n; };", extract("repl('struct Support"))
alloc = (
    extract("change('    void allocate(")
    .replace("M=13", "M=11")
    .replace("/24", "/20")
    .replace("K0=7", "K0=5")
)
change("    void allocate(", "    double objective(", alloc)
change(
    "                    double small=1e30;",
    "                    continue;",
    """
                    allocate(j,ops[j],c,rad,true);
                    total+=minima[j];
""",
)
change(
    "grids[0].init(14,112);",
    "for(auto &g:grids)g.faces();",
    "grids[0].init(21,96);grids[1].init(41,144);grids[2].init(41,184);grids[3].init(81,240);grids[4].init(81,352);",
)
s = s.replace(
    ".000030,.000009,.000003,.000001,.00000033", ".000018,.000006,.000002,.00000065,.00000017"
)
repl("if(score<anchor-.0007 && refresh>1)", "if(score<anchor-.0009 && refresh>4)")
s = (
    s[: s.index('extern "C" void getspread(')]
    + a[
        a.index('extern "C" void getspread(') : a.index(
            '"""', a.index('extern "C" void getspread(')
        )
    ]
)
# Additional fitted nonnegative weights on the stationarity minorants.
repl("static double pressure[P][9]={};", "constexpr int NF=6;static double pressure[P][9*NF]={};")
repl("double add=0;", "double add[NF];")
repl(
    "auto z=pressure[pair];double g=f*f*f;",
    "for(int i=0;i<NF;i++){auto z=pressure[pair]+9*i;double g=f*f*f;",
)
repl("add=z[0]+t*", "add[i]=z[0]+t*")
repl("t*z[7]));", "t*z[7]));}")
repl("values[P][K+5][MAXM]", "values[P][K+5+NF][MAXM]")
repl(
    "z.price(c);values[c][0][i]=z.f+z.add;",
    "z.price(c);values[c][0][i]=z.f;for(int a=0;a<NF;a++)values[c][K+5+a][i]=z.add[a];",
)
repl("double p[K],r[2],crowd,weak;", "double p[K],r[2],crowd,weak,fw[NF];")
repl("return z.f+z.add-inner_product", "return z.f+inner_product(fw,fw+NF,z.add,0.)-inner_product")
repl("r[0]-=w*z.r[0];", "for(int a=0;a<NF;a++)fw[a]+=w*z.add[a];r[0]-=w*z.r[0];")
repl(
    "low=_mm512_min_pd(low,a);",
    "for(int i=0;i<NF;i++)a=_mm512_fmadd_pd(_mm512_set1_pd(z.fw[i]),_mm512_load_pd(v[K+5+i]+j),a);low=_mm512_min_pd(low,a);",
)
repl(
    "auto t=g.pair[p];\n            for(int l=0;l<K;l++){",
    "auto t=g.pair[p];for(int i=0;i<NF;i++)z[p].fw[i]=f[DG+i]*f[DG+i];\n            for(int l=0;l<K;l++){",
)
repl(
    "auto a=g.pair[p];\n            for(int l=0;l<K;l++){",
    "auto a=g.pair[p];for(int i=0;i<NF;i++)grad[DG+i]+=2*f[DG+i]*dz[p].fw[i];\n            for(int l=0;l<K;l++){",
)
repl(
    "m.start(x);m.enter(x,1,0);",
    "m.start(x);m.enter(x,1,0); for(int k=0;k<NF;k++)m.scale[DG+k]=config[4];",
)
s = s.replace("if((j>=WT && j<WT+4)", "if((j>=DG && j<DG+NF)||(j>=WT && j<WT+4)")

# Relative values protect the smoothed minimum from cancellation at small temperature.
repl(
    "double threshold=base+smoothing;",
    "for(int k=0;k<n;k++)values[k]-=base; double threshold=smoothing;",
)
repl("for(int it=0;it<6;it++)", "for(int it=0;it<14;it++)")
repl("abs(sum-smoothing)<smoothing*1.e-7", "abs(sum-smoothing)<smoothing*1.e-12")
repl(
    "        return val;\n    }\n    inline double direct",
    "        return val+base;\n    }\n    inline double direct",
)
repl("m.scale[DG+k]=config[4]", "m.scale[DG+k]=config[4]*8")
repl("double rate=config[6];", "double rate=config[6]; int stuck=0;")
repl(
    "x=y;d=h;curr=newv;",
    """if(newv>=curr-1.e-13){if(++stuck>4)break;}else stuck=0;
            x=y;d=h;curr=newv;""",
)
repl("if(!useface)x=best;", "if(!useface)x=best;")
(d / "speed.cpp").write_text(s)
# Extra pass for near zero margins.
s = (
    s.replace("MAXG=97, MAXM=448", "MAXG=193, MAXM=608")
    .replace("M=11,num", "M=13,num")
    .replace("K0=5;", "K0=8;")
    .replace("(G-1)/10;", "(G-1)/12;")
    .replace("(grid->G-1)/20", "(grid->G-1)/24")
    .replace("init(21,96)", "init(25,112)")
    .replace("init(41,144)", "init(49,144)")
    .replace("init(41,184)", "init(49,216)")
    .replace("init(81,240)", "init(97,288)")
    .replace("init(81,352)", "init(193,512)")
    .replace(".00000017}", ".00000011}")
)
(d / "dense.cpp").write_text(s)
