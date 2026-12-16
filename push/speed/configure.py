"""Install the quick-first variant next to the stock fast/mass.py."""
from pathlib import Path
src=Path('mass.py').read_text()
a=src.index('    def __init__(self,j):')
src=src[:a]+'''    def __init__(self,j):
        self.quick=None
        if j==1:self.quick=Stage(0)
        if j==0:n,m,steps=18,144,[16,5,28,0,0,1,1]
        else:
    '''+src[src.index('        n,m,steps=',a):]
src=src.replace("here=Path('v3' if j==1 else '.')","here=Path('quick' if j==0 else 'v3' if j==1 else '.')").replace('self.size=992 if j==1','self.size=992 if j<=1')
src=src.replace('        par=config(j)','''        par=config(j)
        if j==0:par[[1,2,3,5,9]]=[.22,.62,.20,.035,9.]''')
src=src.replace('    def exclude(self,rows):','''    def exclude(self,rows):
        if self.quick is None:return self.unit(rows)
        rest,a,b=self.quick.unit(rows)
        if not len(rest):return rest,a,b
        remain,t,u=self.unit(rest)
        return remain,t+a,u+b
    def unit(self,rows):''')
src=src.replace("inputs=['mass.py'","inputs=['day.py','quick/opt.so','quick/check.so','v3/opt.so','v3/check.so','opt.so','check.so','tab18-144.bin','bd18.bin'")
Path('day.py').write_text(src)
Path('audit_day.py').write_text(Path('aggregate.py').read_text().replace('import mass as m','import day as m'))
# Optional partition into the two already enumerated low-degree streams
# and every other completion. Always account for the original raw generator bytes.
bulk=src.replace('def domain(rows):','def domain(rows, excess=False):')
bulk=bulk.replace('    return D.max(1)','    if excess:return np.maximum(D-6,0).sum(1)\n    return D.max(1)')
bulk=bulk.replace('return rows[d>=MINDEG],census,digest(data)','assert MINDEG==7\n    return rows[domain(rows,True)>=2],census,digest(data)')
bulk=bulk.replace("inputs=['day.py'","inputs=['bulk.py'")
assert 'domain(rows,True)' in bulk and 'excess=False' in bulk and "inputs=['bulk.py'" in bulk
Path('bulk.py').write_text(bulk)
audit=Path('aggregate.py').read_text().replace('import mass as m','import bulk as m')
audit=audit.replace('if len(shards)==1000:assert list(counts)==[1174,3149774,33205663]', '''if len(shards)==1000:
    assert list(counts)==[1174,3149774,33205663]
    assert list(stages[0])==[0,3131437,33205663]''')
Path('audit_bulk.py').write_text(audit)
