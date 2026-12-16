"""Generate the file index for the standalone reduction package from this workspace."""
from pathlib import Path
import hashlib
root=Path(__file__).resolve().parents[1]
def files(folder):
    return {f.relative_to(root) for f in (root/folder).rglob('*') if f.is_file()and '__pycache__'not in f.parts}
items=files('advance')-files('advance/change/search')-files('advance/final/search')
items.update(files('structure')|files('geometry')|files('push/structure'))
items.update(map(Path,[
  'ADVANCE.md','local/reference.txt','local/PROOF.md','census/plantri58.tar.gz','spectral/tri.c','spectral/README.md','hinges/after.g6','hinges/PROOF.md',
  'cover/check_constant.py','cover/COMPLETION.md',
  'push/force/verify.cpp','push/force/price.py','push/force/README.md','push/force/reduced.g6','push/one/bits/open.g6','push/hard/left.g6',
  'push/core/free.json','push/core/both.json','push/tail/graph.hpp','push/tail/tables.py','push/tail/extra.py','push/tail/boundary.py','push/tail/verify.cpp','push/tail/README.md',
  'push/fast/README.md','push/fast/graph.hpp','push/fast/verify.cpp','push/fast/tables.py','push/fast/boundary.py']))
# The optional history of the preceding 145-record calculation is already
# subsumed by the direct certificate for 409 records.
for name in ['package.py','difficult/cert.xz','difficult/model.py','difficult/message.py','difficult/stream.py','difficult/prepare.sh','difficult/replay.sh',
             'compact/pack.py','middle/trials.py','middle/unex.g6','middle/options.py','final/find.py','final/templates.py','final/skeleton.py','final/share.py','final/rechoose.py','final/labels.json','final/first.json','final/first.log']:
    items.discard(Path('advance')/name)
out=root/'FRONTIER.sha256'
assert all((root/p).is_file()and not (root/p).is_symlink()and p.suffix not in ['.pyc','.bin','.so','.o'] for p in items)
out.write_text(''.join(f'{hashlib.sha256((root/p).read_bytes()).hexdigest()}  {p}\n'for p in sorted(items)))
print('Proof package',len(items),'checksummed files')
