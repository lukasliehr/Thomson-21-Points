from pathlib import Path
import sys

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
from verify import *

rows = []
for j, t, k, mode, b in plan():
    obj = json.loads((here / f"build/{mode}/case-{j}-{t}.json").read_text())
    rows.append([j, t, k, ta.data[j][0].row[:-1].decode(), digest(b), obj])
(here / "outer.xz").write_bytes(
    lzma.compress(json.dumps(rows, separators=(",", ":")).encode(), preset=5)
)
