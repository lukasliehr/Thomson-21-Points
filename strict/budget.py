"""Add an exactly rounded polynomial to the directed scalar kernels."""

from pathlib import Path
from hashlib import sha256

root = Path(__file__).resolve().parents[1]
src = (root / "continuum/build/strict.cpp").read_text()
assert (
    sha256(src.encode()).hexdigest()
    == "4ab532adeeed7c2325ff7135b825a422dbc16132303dacecdcaf17564aeadd79"
)


def once(a, b):
    global src
    assert src.count(a) == 1
    src = src.replace(a, b)


once("static I score(", "static int32_t add[2*P+1]={};\nstatic I score(")
once("I coeff[P][9]={};", "I coeff[P][9]={};total+=Wide(add[2*P])*QP;")
once("I size=0;", "c[1]+=add[p];c[2]+=add[P+p];I size=0;")
src += """
extern "C" void price(const int32_t *cost){
    for(int i=0;i<=2*broad::P;i++){
        assert(std::abs(broad::I(cost[i]))<=broad::UQ);
        broad::add[i]=cost[i];
    }
}
"""
(root / "strict/build/radial.cpp").write_text(src)
