"""Generate exact no-common-contact gap certificates via adaptive splitting."""
from search import attempt, F, Path, candidate, json, sys
from multiprocessing import Pool
def attempt_piece(x):
    n,u,b,a,l,r=x
    l=round(l,10); r=round(r,10)
    try:
        w=attempt(n,u,b,(l+r)/2,l,r,a)
        return [[r,w]]
    except ValueError:
        if r-l<.0005: raise
        print('split',l,r,flush=True)
        return attempt_piece((n,u,b,a,l,(l+r)/2))+attempt_piece((n,u,b,a,(l+r)/2,r))

def main(n,a,l,r,workers=3):
    u=candidate(n)
    fn=Path(f'cert{n}.json')
    cert=json.loads(fn.read_text())
    b=cert['upper'][-1][0]
    k=round((r-l)/.045)
    cuts=[round(l+(r-l)*i/k,10) for i in range(k+1)]
    with Pool(workers) as pool:
        out=pool.map(attempt_piece,[(n,u,b,a,L,R) for L,R in zip(cuts,cuts[1:])],chunksize=1)
    rows=sum(out,[])
    gap={'theta':a,'start':l,'end':r,'rows':rows}
    fn=Path(f'gap{n}_{round(a*1000)}.json')
    fn.write_text(json.dumps(gap,indent=1))
if __name__=='__main__':
    n=int(sys.argv[1])
    main(n,*map(float,sys.argv[2:5]),int(sys.argv[5]) if len(sys.argv)>5 else 3)
