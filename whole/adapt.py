"""Add 211 exact dyadic affine coefficients to the directed scalar checker."""

from hashlib import sha256
from pathlib import Path

s = Path("../coupled/adapt.cpp").read_text()
assert (
    sha256(s.encode()).hexdigest()
    == "83f0ca49d35f6a3bacc0804ee7762142235131d4285d13c032e365d657c3aa0f"
)


def once(a, b):
    global s
    assert s.count(a) == 1
    s = s.replace(a, b)


once("struct Verify {", "static double add[P+1];\nstruct Verify {")
once(
    "for (int i = 0; i < N; i++)\n            total -= 2",
    "total += add[P];\n        for (int i = 0; i < N; i++)\n            total -= 2",
)
once("r.c[0] = 1;", "r.c[0] = 1;\n            r.c[1] = add[p];")
s += """
extern "C" void price(const int64_t *z) {
    for(int i=0;i<=broad::P;i++) {
        assert(std::abs(double(z[i])) <= 0x1p42);
        ac::add[i]=double(z[i])*ac::unit;
    }
}
"""
Path("build/price.cpp").write_text(s)
