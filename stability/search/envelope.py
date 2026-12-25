"""Common orbit intervals from the three final completions, in millionths."""
import itertools,json
from pathlib import Path
from fractions import Fraction as Q
def make_domains():
    pairs=list(itertools.combinations(range(21),2))
    E=json.load(open('../continuum/remaining.json'))['envelope']
    rows=[list(map(int,l.split())) for l in open('../bridge/saddle.txt')]
    def dot(i,j):
        return sum(a*b for a,b in zip(rows[i],rows[j]))
    keys=[round(dot(i,j)/(dot(i,i)*dot(j,j))**.5,4) for i,j in pairs]
    out=[]
    for e,t in zip(pairs,keys):
        group=[b for b,k in zip(E,keys) if k==t]
        out.append([min(l for l,h in group),max(h for l,h in group)])
    return out
if __name__=='__main__':
    Path('search/envelope.json').write_text(json.dumps(make_domains(),separators=(',',':'))+'\n')
