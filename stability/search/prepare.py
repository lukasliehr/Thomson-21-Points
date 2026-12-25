"""Patch the optional N21 labelled solver to propose the chosen domains."""
from pathlib import Path

src=Path('central.py').read_text()
a=src.index('        a,b=-1')
b=src.index('    cfg=cf.config',a)
src=src[:a]+'''        a,b=-1,Q('.792')
        if mode in ('floors','uniform'):
            l,h=json.loads(Path('../../search/envelope.json').read_text())[i]
            a,b=Q(l,10**6),Q(h,10**6)
        if t>Q('.55'):
            k=next(k for k,u in enumerate([.610,.642,.65,.68,.72]) if float(t)<u)
            if mode=='floors':
                if k<4:a=max(a,Q([587,631,641,662][k],1000))
            else:
                radius={'core52':[22]*5,'ell':[120]*5,
                        'orbit':[20,20,20,28,45],'uniform':[20,20,20,20,0]}[mode][k]
                if radius:
                    d=Q(radius,1000)
                    a,b=max(a,t-d),min(b,t+d)
        bounds.append((a,b))
''' + src[b:]
src=src.replace('pp-U<-.0006','pp-U<-.05').replace('best-U>-.0007','best-U>-.0501')
src=src.replace("    cfg['box_products']",'''    if mode=='ell':
        for (i,j),s in zip(pairs,cf.centers):
            w1=Q('1.5') if s>Q('.55') else Q(0)
            a=w1-Q(str(c))
            cfg['pair_extra'][f'{i},{j}']=[float(x) for x in (a*s*s,-2*a*s,a)]
    cfg['box_products']''')
src=src.replace("    for i in range(90):","    for i in range(54 if mode=='uniform' else 90):")
Path('propose.py').write_text(src)
