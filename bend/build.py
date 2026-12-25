from pathlib import Path

src = Path(__file__).resolve().parents[1]
s = (src / "strict/build/strict.cpp").read_text()


def repl(a, b):
    global s
    assert s.count(a) == 1
    s = s.replace(a, b)


repl("struct Radial {", '#include "law.hpp"\nstruct Radial {\n    Law term;')
repl("r.c[0] = 1;", "r.c[0] = 1; r.term=terms[p];")
repl("D p0 = 1, p = t, v = c[0]", "D p0 = 1, p = t, v = term.val(t)+c[0]")
repl("D v = 3 * c[0]", "D v = term.deriv2(t)+3 * c[0]")
dest = src / "bend/build"
dest.mkdir(exist_ok=True)
(dest / "verify.cpp").write_text(s)
