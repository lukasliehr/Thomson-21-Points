"""Verify direct entry from the two eight-spoke orbits and project onto the old events."""
if __package__:
    from .audit import *
else:
    from audit import *

def prove():
    levels=[613000,644000,440000,440000]
    verify('direct10',levels,'.0052',goal='.6462')
    T=[619000,648000];w=[8000,5000]
    ratio=min(Q(a-b,s) for a,b,s in zip(T,levels[:2],w,strict=True))
    assert ratio==Q(3,4)
    caps=[]
    for i,ev in enumerate(data['pivot_cases']):
        e=tuple(ev['edge']);assert e in groups[i] and ev['threshold']==T[i]
        end=T[i]-ratio*w[i]
        assert end.denominator==1 and end>=levels[i]
        caps.append([*e,int(end)])
        left=set(groups[0]+groups[1])-{e}
        for u,v,a,b,c in ev['inequalities']:
            left.remove((u,v))
            j=0 if (u,v) in groups[0] else 1
            assert a>0 and b>0 and c+b*end>=a*levels[j]
        assert not left
    print('PASS. Strict new pivot ceilings in the old cover',caps)
    return dict(scale=10**6,floors=levels,strict_old_trigger_ceilings=caps)
if __name__=='__main__':
    text=json.dumps(prove(),separators=(',',':'))+'\n'
    path=here/'complete.json'
    if '--save' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
