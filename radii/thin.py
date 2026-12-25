"""A four-edge trigger in either near band, conditional on the verified 24-spoke result."""
if __package__:
    from .certify import *
else:
    from certify import *

def verify():
    cut=check('thin8',[611000,643000,559000,440000],'.0075','.570')
    entry=[[i,j,v] for (i,j),v in sorted(cut.items()) if v>440000]
    assert len(entry)==20
    first=[[i,j,559000] for i,j in sorted(groups[2])]
    assert len(first)==4
    pre=json.loads((here/'band.json').read_text())
    assert pre['near_any_below']==[[i,j,550000 if (i,j) in groups[2] else 580000] for i,j in sorted(groups[2]|groups[3])]
    # The two subcases are "below .550 on D1" and "all D1 at least .550".
    if_middle=[[i,j,580000] for i,j in sorted(groups[3])]
    output=dict(scale=10**6,entry=entry,near_any_below=first,
                if_all_D1_at_least_550000_require_any_below=if_middle)
    for name,T,prices in [('Z',S,Zprices),('P',SP,Pprices)]:
        def cost(i,l):
            return 2*A(prices[-1][-1][2][i])*(min(T[e].lower() for e in groups[i])-A(l))
        x=min(cost(0,'.619'),cost(1,'.648'))
        y=cost(2,'.550')
        z=cost(2,'.559')+cost(3,'.580')
        assert x+min(y,z)>A('.0974' if name=='Z' else '.0618')
        assert x+z>A('.156' if name=='Z' else '.119')
    output.update(near_signed_total={'Z':97400,'P':61800},
                  near_middle_signed_total={'Z':156000,'P':119000})
    print('PASS. In each near band D1 has a product below .559. If all D1 are at least .550 then D2 has a product below .580.')
    print('PASS. H(Z) > .0974 in both near bands. If all D1 are at least .550 then H(Z) > .156 and H(P) > .119.')
    return output
if __name__=='__main__':
    text=json.dumps(verify(),separators=(',',':'))+'\n'
    path=here/'thin.json'
    if '--save' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
