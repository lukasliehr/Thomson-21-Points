"""Generate the interval checker from the released integer energy kernel."""

from pathlib import Path

src = Path("verify.cpp").read_text()


def repl(a, b):
    global src
    assert src.count(a) == 1, a
    src = src.replace(a, b)


repl('#include "graph.hpp"', '#include "strict.hpp"')
i = src.index("static I costs")
j = src.index("static I score", i)
src = (
    src[:i]
    + Path(__file__).with_name("balance.hpp").read_text()
    + Path(__file__).with_name("ranges.hpp").read_text()
    + src[j:]
)
repl("MAX_N=128", "MAX_N=156")
repl("assert(tb.n==96);", "assert(tb.n==G);")
repl("NV+2*E", "NV+3*E")
repl("    I edgeval[E][MAX_N];", "    I edgeval[E][MAX_N]={};")
repl("int32_t c[22]={};", "int32_t c[25]={};")
repl("c[16+a]=x[DL+e];", "c[16+a]=x[DL+e];assert(x[NV+2*E+e]>=0);c[22+a]=x[NV+2*E+e];")
repl(
    "for(int l=0;l<(int)v.size();l++){",
    """assert(0<=ranges[p][0] && ranges[p][0]<=ranges[p][1] && ranges[p][1]<int(v.size()));
        for(int l=ranges[p][0];l<=ranges[p][1];l++){""",
)
repl("if(ij.edge<0)total+=best;", "if(ij.edge<0){assert(best<INT64_MAX);total+=best;}")
repl("for(int i=0;i<tb.n;i++){", "for(int i=ranges[g.edge[e].p][0];i<=ranges[g.edge[e].p][1];i++){")
repl("""                if(std::abs(I(shift[e][i]))>QP)return INT64_MIN;""", "")
repl("+I(shift[e][i])*UQ", "")
repl(
    "total+=face_min(tb.n,tb.nodes.data(),c,h);",
    """I s=minimum(g,face,c,h);
        if(s==INT64_MAX)return INT64_MAX; // empty set of admissible vertices
        total+=s;""",
)
i = src.index('extern "C" int64_t proof')
src = (
    src[:i]
    + """extern "C" int64_t proof(const unsigned char *key,const int32_t *x,const int32_t *bounds,int cost){
    assert(cost>=0 && cost<=4000);
    broad::cap=(broad::Unit/1000000)*cost;
    std::memcpy(broad::ranges,bounds,sizeof broad::ranges);
    broad::Graph g(key);
    auto base=broad::score(g,x);
    if(!cost || base>0 || base==INT64_MIN)return base;
    return base+broad::balance(g,40);
}
extern "C" void read_boundary(const char* path){broad::boundary(path);}
extern "C" void read_extra(const char* path){broad::load_extra(path);broad::shape();}
"""
)
Path("strict.cpp").write_text(src)
