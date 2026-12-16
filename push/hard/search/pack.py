"""Pack only accepted integer witnesses. Requires original discovery paths."""
from certify import *
import lzma,struct
def encode(j):
    options=[Path(f'top{j}.npy'),Path(f'../tune/top{j}.npy'),Path(f'../base{j}.npy')]
    best=-2**63
    chosen=None
    for p in options:
        if p.is_file():
            x=np.load(p)
            t=check(j,x)
            if t>best:best=t;chosen=x
    if best<=0:
        print(j,'open',best/2**54 if chosen is not None else -1,flush=True)
        return b''
    print(j,'closed',best,round(best/2**54,9),flush=True)
    return bytes([j])+data[j].tobytes()+chosen.astype('<i4').tobytes()
rows=[encode(j)for j in range(len(data))]
Path('cert.xz').write_bytes(lzma.compress(b''.join(rows)))
Path('left.g6').write_bytes(b''.join(data[j].tobytes()for j,r in enumerate(rows) if not r))
