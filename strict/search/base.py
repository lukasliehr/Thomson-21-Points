from pathlib import Path
import sys, time, os, ctypes as ct, json, lzma

home = Path(__file__).resolve().parents[1]
tree = home.parent
sys.path.insert(0, str(tree))
from core import states as st
from core.states import slot, pairs

sys.path.insert(0, str(tree / "coupled/search"))
from models import *
from floorfit import restore
from probe import pack
import scalar, balance, branches

original = st.original()
from anchor import center


def get(j, i, key=""):
    d = data[j][0]
    b = original[j, i]
    path = tree / f"flux/build/return/{j}.{i}"
    z = None
    for n, r in enumerate(key):
        f = path / ("r" + key[:n])
        assert f.exists()
        v = json.loads(f.read_text())
        assert v[0] == "B"
        b = branches.children(d, b, v[1], v[2])[int(r)]
        z = np.load(str(f) + ".npy")
    x = problem(j, i)[2] if z is None else z
    return d, b, x


def testset():
    out = []
    for j, i in [(8, 0), (3, 0), (8, 70), (3, 155), (7, 0), (8, 71), (8, 72), (8, 23), (3, 77)]:
        out.append((j, i, ""))
        if j == 7 or i == 0:
            continue
        path = tree / f"flux/build/return/{j}.{i}"
        for n in [10, 14, 18, 20] if i in (70, 155) else [10]:
            f = sorted(path.glob("r" + "?" * n + ".npy"))
            if f:
                out.append((j, i, f[-1].stem[1:]))
    return out


def loadlib(file):
    os.environ["FITTER"] = str(file)
    fit.setup()
    return fit.fit


def cost(lib, j, b, y, steps):
    a = ct.create_string_buffer(rows[j])
    bounds = np.ascontiguousarray(b, "d") / 1e6
    v = np.array(steps, "i4")
    x = np.ascontiguousarray(y, "d").copy()
    report = np.zeros(6)
    lib.warm(a, v.ctypes.data, x.ctypes.data, bounds.ctypes.data, report.ctypes.data)
    return x, report[0]
