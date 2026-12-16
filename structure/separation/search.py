"""Search and verify each proposed certificate before saving it."""
from preliminary import sampled, initial
from check import candidate, interval, initial as check_initial, F
import json
from pathlib import Path
import sys

def attempt(n,u,top,t,lo,hi,theta,d=11):
    if n==18 and d==11 or theta<top:
        w,m=zip(*(sampled(n,float(u),top,x,d,theta,steps=5) for x in (lo,hi)))
    else:
        w,m=sampled(n,float(u),top,t,d,theta,steps=5)
    print('sample', n,top,t,lo,hi,theta,m,flush=True)
    data=json.loads(json.dumps(w),parse_float=F)
    L=interval(n,u,F(str(lo)),F(str(hi)),F(str(theta)),F(str(top)),data)
    return w

def main(n):
    u=candidate(n)
    top={21:.88}[n]
    levels={21:[.84,.82,.81,.805,.8,.795,.792,.7915]}[n]
    c,m=initial(n,float(u),top)
    out={'N':n,'initial':c,'upper':[]}
    fn=Path(f'cert{n}.json')
    check_initial(n,u,json.loads(json.dumps(c),parse_float=F))
    for t in levels:
        w=attempt(n,u,top,t,t,top,top,8 if n==18 and t>=.76 else 11)
        out['upper'].append([t,w])
        top=t
    fn.write_text(json.dumps(out,indent=1))

if __name__=='__main__':
    main(int(sys.argv[1]))
