from pathlib import Path
import sys

home = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(home))
from layout import *

p = home / "build"
(p / "full.hpp").write_text(graph((tree / "continuum/build/graph.hpp").read_text()))


def extend(s):
    s = s.replace("static_assert(NV==1391);", "").replace("values[P][11]", "values[P][K+5]")
    for i in [7, 8, 9, 10]:
        for v in ["values[c]", "v"]:
            s = s.replace(f"{v}[{i}]", f"{v}[K+{i - 6}]")
    s = s.replace(".122,.018}", ".122,.018,.015,.015,.015,.015,.015}").replace(
        ".026,.008}", ".026,.008,.01,.01,.01,.01,.01}"
    )
    s = s.replace(
        "scale[i]=k==R[l]?config[0]/avg[l]:1.;", "scale[i]=(k==R[l] && l<6)?config[0]/avg[l]:1.;"
    )
    return s.replace("#include <graph.hpp>", '#include "full.hpp"')


for name in ["mesh", "spread"]:
    src = p if name == "mesh" else tree / "coupled/build"
    s = extend((src / (name + ".cpp")).read_text())
    (p / ("h" + name + ".cpp")).write_text(s)
