"""Apply the shifted determinant test even on all-contact faces."""

from pathlib import Path
import sys

base = Path(__file__).resolve().parents[1] / "push/tail"
sys.path.insert(0, str(base))
s = (base / "boundary.py").read_text()
assert s.count("1 if tags==0 else scaled") == 1
exec(s.replace("1 if tags==0 else scaled", "scaled"))
