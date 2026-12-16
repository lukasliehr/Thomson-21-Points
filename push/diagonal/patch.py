"""Install the extra directed terms in the exact comparison."""
from pathlib import Path
src=Path('verify.cpp')
t=src.read_text()
assert 'read_extra' not in t
t=t.replace('static Table tb;', '''static Table tb;
struct Extra { int32_t val[3]; };
static std::vector<Extra> extra;
static void load_extra(const char *path) {
    std::ifstream f(path,std::ios::binary);
    size_t n=tb.n; assert(n>0 && n<=MAX_N);
    static_assert(sizeof(Extra)==3*4);
    extra.resize(n*n*n);
    assert(f.read((char*)extra.data(),extra.size()*sizeof(Extra)));
    assert(f.peek()==EOF);
    for(const auto &h:extra)for(int a=0;a<3;a++)assert(std::abs(I(h.val[a]))<=4*QP);
}''')
t=t.replace('values[q]=partial+h[2][k]+dot_face(c,p->v);','''values[q]=partial+h[2][k]+dot_face(c,p->v);
            for(int r=0;r<3;r++)values[q]+=I(c[16+r])*extra[q].val[r];''')
t=t.replace('int32_t c[16]={};','int32_t c[19]={};')
t=t.replace('c[4*a]=x[AL','''assert(extra.size()==tb.nodes.size());
            if(x[DL+e]<0)return INT64_MIN;
            c[16+a]=x[DL+e];
            c[4*a]=x[AL''')
t+='\nextern "C" void read_extra(const char* path){broad::load_extra(path);}\n'
for part in ['c[19]','DL+e','extra[q].val','load_extra']:assert part in t
src.write_text(t)
f=Path('fast.py');s=f.read_text()
s=s.replace('    lib.read_boundary(','''    lib.read_extra.argtypes=[ct.c_char_p];lib.read_extra.restype=None
    lib.read_extra(f'extra{n}.bin'.encode())
    lib.read_boundary(''')
f.write_text(s)
