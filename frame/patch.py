"""Add the two signed linear terms to the released scalar integer checker."""

from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

target = Path("strict.cpp")
src = target.read_text()
assert sha256(src.encode()).hexdigest() == "4ab532adeeed7c2325ff7135b825a422dbc16132303dacecdcaf17564aeadd79"


def insert(before, text):
    global src
    assert src.count(before) == 1
    src = src.replace(before, text + before)


insert("static I score(", "static int la, lb, lc, lp;\n")
insert("    static_assert(NV==1220);", "    total += Wide(lp)*lc*QP/1000000;\n")
insert("        I size=0;", "        if (p==la || p==lb) c[1] -= lp;\n")
src += """
extern "C" void price(int a, int b, int c, int p) {
    assert(0 <= a && a < 210 && 0 <= b && b < 210 && a != b);
    assert(0 <= c && c <= 2000000 && 0 <= p && p <= broad::UQ);
    broad::la = a;
    broad::lb = b;
    broad::lc = c;
    broad::lp = p;
}
"""
target.write_text(src)
