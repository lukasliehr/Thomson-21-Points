"""Generate a scalar-test source by applying the two changes to the earlier checker."""
from pathlib import Path
src=Path(__file__).resolve().parents[2]/'push'/'force'/'verify.cpp'
s=src.read_text()
def replace(a,b):
    global s
    if s.count(a)!=1:raise RuntimeError('unexpected earlier checker')
    s=s.replace(a,b)
replace('static I costs[F][8];','''static I costs[F][8];
static int32_t shift[E][96];''')
replace('for(int j=0;j<NV;j++)if(std::abs(I(x[j]))>UQ)return INT64_MIN;',
'''static_assert(NV==1220);
    assert(tb.n==96);
    for(int j=0;j<NV+2*E;j++)if(std::abs(I(x[j]))>UQ)return INT64_MIN;''')
replace('if(t.tag){','''// These numbers define signed nodal prices. No polynomial
                // interpretation between adjacent nodes is needed.
                if(std::abs(I(shift[e][i]))>QP)return INT64_MIN;
                I z2=(I(t.shift)*t.shift)>>28,z3=(z2*t.shift)>>28;
                h[a][i]+=s*(I(x[NV+e])*z2+I(x[NV+E+e])*z3+I(shift[e][i])*UQ);
                if(t.tag){''')
replace('total+=face_min(tb.n,tb.nodes.data(),c,h);','''// The common nonnegative angle term is separately concave.
        c[12]+=3*std::max(0,std::min({c[0],c[4],c[8]}));
        total+=face_min(tb.n,tb.nodes.data(),c,h);''')
s+='\nextern "C" void assign_shifts(const int32_t *p){std::memcpy(broad::shift,p,sizeof broad::shift);}\n'
Path('verify.cpp').write_text(s)
