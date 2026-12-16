"""Orbit compression, integer rounding, and a small outward shift."""
from pathlib import Path
import gzip, json, lzma, sys
from fractions import Fraction as Q
from pose import groupof
from widen import widen

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import codec

src,dst,order,threshold,bits,guard=sys.argv[1:]
obj=json.load(gzip.open(src+'.cert.json.gz'))
data=codec.pack(obj,[p.tolist() for p in groupof(int(order))],float(threshold),int(bits))
with lzma.open(src+'.raw.xz','wt',preset=5) as h:
    json.dump(data,h,separators=(',',':'))
widen(src+'.raw.xz',dst,Q(guard))
