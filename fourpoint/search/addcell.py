"""addcell.py RUN PACKED NAME "statement" : add a packed certificate to certificates/cells.json; box and balls come from the run files"""
import json,sys
from pathlib import Path
run,packed,name,text=sys.argv[1:5]; S=Path.home()/'thomson21-finish.uF4MuBsW/sdp/entry/search'; T=Path.home()/'thomson21-finish.uF4MuBsW/package/fourpoint/certificates'; s=json.loads((S/(run+'.spec')).read_text()); balls=json.loads((S/(run+'.manifest.json')).read_text()); f=s['fam']
OP={'6,7':'8,17','6,20':'10,17','7,16':'11,17','16,20':'17,19'}; lo,hi=['0.44','1'],['-1','0.44']; fx='r' if 'r' in f[1:] else 'R'
def pattern():
    box={}
    for e,c in zip(OP,(fx,fx,f[1],f[2])): box[e]={'R':lo,'r':lo,'N':hi,'S':hi,'X':['0.44','0.5'],'L':hi}[c]; o={'R':hi,'r':['-1','0.5'],'N':hi,'S':lo,'X':['0.44','0.5'],'L':None}[c]; box.update({OP[e]:o} if o else {})
    box.update({'N':{'0,2':hi,'1,5':hi},'1':{'1,5':lo,'0,2':hi},'0':{'0,2':lo,'1,5':hi}}[f[0]]); return box
def cut(box,e,a,b): x=box.get(e,['-1','1']); box[e]=[str(max(float(x[0]),a)),str(min(float(x[1]),b))]
G=json.loads((S/(run+'.group')).read_text()) if (S/(run+'.group')).exists() else None; box=pattern()
for e,(a,b) in s.get('pin',{}).items(): cut(box,e,a,b)
for e,(a,b) in s.get('box',{}).items():      # these intervals were closed under the symmetry group of the pattern
    assert G,'group file missing'; i,j=map(int,e.split(','))
    for p in G: cut(box,'%d,%d'%tuple(sorted((p[i],p[j]))),a,b)
new=[dict(name=name,certificate=packed+'.xz',clusters=packed+'.clusters.xz',permutations=[list(range(21))],box=box,statement=text,balls=[b for b in balls if b['lambda']!='0'])]
if s.get('hull'):      # pattern 1rS: the automorphism p of the contact graph carries the mirrored part (the pins moved by p) into the box of the certificate
    assert f=='1rS' and '1,5' in s['pin']; p=[3,12,4,0,2,5,19,14,16,10,9,18,1,15,7,13,8,20,11,6,17]; b2=pattern()
    for e,(a,b) in s['pin'].items(): i,j=map(int,e.split(',')); cut(b2,'%d,%d'%tuple(sorted((p[i],p[j]))),a,b)
    new.append(dict(new[0],name=name+"'",box=b2,via=p,statement=text+' (mirrored part, after the relabelling "via")'))
cells=json.loads((T/'cells.json').read_text()); cells=[c for c in cells if c['name'] not in [q['name'] for q in new]]+new; (T/'cells.json').write_text(json.dumps(cells,indent=1))
for x in ('.xz','.clusters.xz'): (T/(packed+x)).write_bytes((S/(packed+x)).read_bytes())
print(name,box,len(balls),'balls')
