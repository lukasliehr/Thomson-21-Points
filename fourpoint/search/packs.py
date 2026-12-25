"""packs.py NAME OUT BITS DROP CBITS : orbit compression of an exported certificate, clusters rounded to CBITS bits, re-verified after unpacking"""
import sys,json,gzip,lzma
from pathlib import Path
sys.path[:0]=['..','.']
import codec,check16,check4
check16.use_gmpy2(); name,out,bits,drop=sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]); cb=int(sys.argv[5]) if len(sys.argv)>5 else 46; obj=json.load(gzip.open(name+'.cert.json.gz')); cl=json.loads(lzma.open(name+'.clusters.json.xz').read())
for c in cl['clusters']:
    for b in c['blocks']:
        d=b['F']['e']-cb
        if d>0: m=[[(v+(1<<(d-1)))>>d for v in r] for r in b['F']['m']]; b['F']=dict(e=cb,m=[r for r in m if any(r)])
    q=c['q']; d=q['e']-cb
    if d>0: c['q']=dict(deg=q['deg'],e=cb,m=[(v+(1<<(d-1)))>>d for v in q['m']])
data=codec.pack(obj,cl['permutations'],drop,bits)
with lzma.open(out+'.xz','wt',preset=9) as h: json.dump(data,h,separators=(',',':'))
with lzma.open(out+'.clusters.xz','wt',preset=9) as h: json.dump(cl,h,separators=(',',':'))
ct=codec.unpack(out+'.xz'); r=check4.verify(ct,json.loads(lzma.open(out+'.clusters.xz').read()),jobs=4); print(out,'sizes',Path(out+'.xz').stat().st_size,Path(out+'.clusters.xz').stat().st_size,'bound %.9f'%float(r['bound']),'cluster remainder %.1e, triples %.1e, pairs %.1e'%tuple(float(r[k]) for k in ('cluster_loss','triple_l1','minor_sum')))
