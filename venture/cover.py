"""Recompute the extended 20-spoke implication on both event labels."""
if __package__:
    from .audit import *
else:
    from audit import *

def derive():
    levels=[609000,641000,559000,440000]
    verify('narrow8',levels,'.008',goal='.612')
    old=[619000,648000]
    weights=[8000,5000]
    fall=min(Q(u-l,w) for u,l,w in zip(old,levels[:2],weights,strict=True))
    assert fall==Q(5,4)
    trigger=[]
    for i,ev in enumerate(data['pivot_cases']):
        e=tuple(ev['edge']);assert e in groups[i] and ev['threshold']==old[i]
        end=old[i]-fall*weights[i]
        assert end.denominator==1 and end>=levels[i]
        trigger.append([*e,int(end)])
        left=set(groups[0]+groups[1])-{e}
        for u,v,a,b,c in ev['inequalities']:
            left.remove((u,v))
            j=0 if (u,v) in groups[0] else 1
            assert a>0 and b>0 and c+b*end>=a*levels[j]
        assert not left
    print('PASS. D1 failure forced up through threshold 5/4, pivot intervals start at',trigger)
    charge=json.loads((here/'signed.json').read_text())['total_and_peak']['extended']
    from radii.turn import S
    q=min(S[e].lower() for e in groups[2])-A('.559')
    assert q*A('.0885')>A('.00427') and q*A('.099')>A('.00477')
    return dict(scale=10**6,floors=levels,trigger=trigger,
                if_trigger_at_least_require_any_below=[[*e,levels[2]] for e in groups[2]],
                signed_totals={k:v[0] for k,v in charge.items()},one_center_Z=charge['Z'][1],distinct_changes_Z=[4270,4770])
if __name__=='__main__':
    text=json.dumps(derive(),separators=(',',':'))+'\n'
    path=here/'cover.json'
    if '--save' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
