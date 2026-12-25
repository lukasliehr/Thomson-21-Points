"""Optional proposal of a replacement signed comparison for one 3/77 intersection."""

from pathlib import Path
import argparse
import json
import lzma
import os
import sys
import numpy as np

here = Path(__file__).resolve().parents[1]
tree = here.parent
sys.path.insert(0, str(tree / "coupled/search"))
import models
import scalar
from probe import pack


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, choices=range(6))
    k = parser.parse_args().index
    case = json.loads((here / "intersections.json").read_text())["rows"][k]
    b = case["record_intervals"]
    w = json.loads(lzma.decompress((here / "six.xz").read_bytes()))[k]
    d = models.data[3][0]
    os.environ["MODEL"] = str(here / "build/model.so")
    models.init()
    scalar.init()
    models.config(3, models.template(3)[d.edges], [16, 9, 3, 7], False)
    baseline = scalar.verify(d, b, w, 9, 3e-7)[0]
    z = models.start(np.asarray(w, dtype="d") / 2**34)
    print("Subdomain", k, case["ids"], "original lower excess", baseline)
    for count in [(0, 0, 290, 420, 0), (0, 0, 260, 530, 180)]:
        z, r = models.warm(3, z, b, count)
        v = pack(3, None, z[:1391])
        new = scalar.verify(d, b, v, 9, 3e-7)[0]
        print("Numerical score", float(r[0]), "rechecked lower excess", new)
        if new > baseline:
            baseline = new
            (here / "build" / f"proposal-{k}.json").write_text(json.dumps(v, separators=(",", ":")))


if __name__ == "__main__":
    main()
