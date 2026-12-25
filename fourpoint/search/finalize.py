"""finalize.py SOURCE_CERTIFICATES TARGET_FOURPOINT : final manifest: only the cells of the proof, files named after the cells, superseded certificates left out"""
import json,shutil,sys
from pathlib import Path
src=Path(sys.argv[1]); dst=Path(sys.argv[2]); out=dst/'certificates'; tmp=dst/'certificates.new'; tmp.mkdir()
ORDER=['Nrr','0NN','0NX','NLL','1LL','NrN','NrS','1rr-a','1rr-b','1rr-c','1rr-d','1rr-e','1rN-a','1rN-b','1rS-a1',"1rS-a1'",'1rS-a2',"1rS-a2'",'1rS-b']; NEW={'ring50':'Nrr','pat0NN':'0NN'}; SKIP={'cell55','ring44'}
cells=json.loads((src/'cells.json').read_text()); have={}
for c in cells:
    n=NEW.get(c['name'],c['name'])
    if c['name'] in SKIP: continue
    assert n in ORDER and n not in have,n; have[n]=c
missing=[n for n in ORDER if n not in have]; print('missing',missing)
res=[]
for n in ORDER:
    if n not in have: continue
    c=have[n]; f=n.rstrip("'")
    for old,new in ((c['certificate'],f+'.xz'),(c['clusters'],f+'.clusters.xz')):
        if not (tmp/new).exists(): shutil.copyfile(src/old,tmp/new)
    d=dict(name=n,certificate=f+'.xz',clusters=f+'.clusters.xz',permutations=c['permutations'],box=c['box'],balls=[b for b in c['balls'] if eval(b['lambda'])>0])
    if c.get('via'): d['via']=c['via']
    res.append(d)
(tmp/'cells.json').write_text(json.dumps(res,indent=1))
for f in ('envelope.json','rows.json'): shutil.copyfile(out/f,tmp/f)
print(len(res),'cells,',sum(p.stat().st_size for p in tmp.iterdir())/1e6,'MB')
