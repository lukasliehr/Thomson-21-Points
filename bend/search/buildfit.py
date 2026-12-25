from pathlib import Path

src = Path(__file__).resolve().parents[2]
b = src / "strict/build"
d = src / "bend/build"
d.mkdir(exist_ok=True)
s = (b / "lifted.cpp").read_text()


def repl(a, v):
    global s
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a, v)


repl(
    "struct Node {",
    """static double pressure[P][9]={};
extern "C" void price(const double*w){memcpy(pressure,w,sizeof pressure);}
struct Node {
    double add=0;
    void price(int pair) {
        auto z=pressure[pair];double g=f*f*f;
        add=z[0]+t*(z[1]+t*z[2])+g*(z[3]+t*(z[4]+t*z[8]))+g*g*(z[5]+t*(z[6]+t*z[7]));
    }""",
)
repl(
    "for(int i=0;i<G;i++)edge[e][i].init(std::min(std::max(mesh[e][i],lo),hi));",
    "for(int i=0;i<G;i++){edge[e][i].init(std::min(std::max(mesh[e][i],lo),hi));edge[e][i].price(p);}",
)
repl("values[c][0][i]=z.f;", "z.price(c);values[c][0][i]=z.f+z.add;")
repl("return z.f-inner_product", "return z.f+z.add-inner_product")
repl("max(1.e-7,mu*strength[3])", "max(1.e-10,mu*strength[3])")
repl("grids[0].init(14,112);", "grids[0].init(14,112);")
(d / "tangent.cpp").write_text(s)
