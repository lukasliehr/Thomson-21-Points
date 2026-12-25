"""Pack numerical proposals under the original representative numbers."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import *


def selected():
    groups, active = start()
    for f in (base / 'first').glob('*.json'):
        j, i = map(int, f.stem.split('.'))
        d, _, _ = groups[j]
        S = active[str(j)]['changes'][i]
        if (j == 3 and i in (17, 212, 213)) or any(t not in d.edges for t in S):
            yield j, i


def pack(dst, items):
    groups, active = start()
    cert = []
    for j, i in sorted(items):
        d, b, _ = groups[j]
        S = active[str(j)]['changes'][i]
        node = json.loads((base / 'first' / f'{j}.{i}.json').read_text())
        cert.append([j, i, S, d.row[:-1].decode(), digest(b), node])
    buf = json.dumps(cert, separators=(',', ':')).encode()
    dst.write_bytes(lzma.compress(buf, preset=5))
    print(len(cert), 'proposals,', dst.stat().st_size, 'bytes')


if __name__ == '__main__':
    pack(base / 'excluded.xz', selected())
