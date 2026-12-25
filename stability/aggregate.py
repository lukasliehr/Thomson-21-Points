from verify import *
def verify_weighted(name,weight,coef,budget,scope):
    ct=codec.unpack(here/(name+'.xz'))
    assert ct.N==21 and ct.sizes==[1]*21 and set(ct.edges)==set(pairs)
    error=A(0)
    for e in pairs:
        u,v,w=map(ball,ct.pair[e]['extra'])
        c=weight[e]-coef
        error+=abs(w-c)+abs(u-c*Z[e]**2)+abs(v+2*c*Z[e])
        lo,hi=(check16.as_fraction(ct.pair[e][key]) for key in ('lo','hi'))
        if e not in C:
            assert lo<=-1 and hi>=Q('.792')
        else:
            assert ball(lo)<Z[e]-scope and (hi>=Q('.792') or ball(hi)>Z[e]+scope)
    assert error<A('8.1e-9')
    print(name,'correction cost',error,flush=True)
    B=check16.as_fraction(check16.verify(ct)['bound'])
    print(name,'raw bound',check16.dec_floor(B,18),flush=True)
    assert ball(B)-error>A('167.640288599')
    assert ball(Q('167.6416224')-B)+budget+error<coef*A('.458')
    print(name,'Gram distance bound',((ball(Q('167.6416224')-B)+budget+error)/coef).sqrt())
if __name__=='__main__':
    assert A('.01130')<A('.119')**2
    verify_weighted('ell',{e:A('1.5') if e in C else A(0) for e in pairs},A('.04'),A('1.5')*A('.01130'),A('.119'))
