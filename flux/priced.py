"""Add an exact affine multiplier to the scalar lower-bound kernel."""

from pathlib import Path
from hashlib import sha256

src = Path("../continuum/build/strict.cpp").read_text()
assert (
    sha256(src.encode()).hexdigest()
    == "4ab532adeeed7c2325ff7135b825a422dbc16132303dacecdcaf17564aeadd79"
)


def repl(a, b):
    global src
    assert src.count(a) == 1
    src = src.replace(a, b)


repl(
    "static I score(",
    """static int32_t add[P+1]={};
static I score(""",
)
repl("I coeff[P][9]={};", "I coeff[P][9]={};total+=Wide(add[P])*QP;")
repl("I size=0;", "c[1]+=add[p];I size=0;")
src += """
extern "C" void price(const int32_t *cost){
    for(int i=0;i<=broad::P;i++){
        assert(std::abs(broad::I(cost[i]))<=broad::UQ);
        broad::add[i]=cost[i];
    }
}
"""
Path("build/price.cpp").write_text(src)
