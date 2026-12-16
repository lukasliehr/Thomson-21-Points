"""Round a PSD numerical candidate and split the available energy improvement."""
import sys,json
from fractions import Fraction as Q
D=2**52
def scale(k):return round(k*D)
def positive(M):
    A=[list(map(Q,row)) for row in M]
    assert all(row==list(col) for row,col in zip(A,zip(*A)))
    while A:
        assert A[0][0]>0
        A=[[u-v*z[0]/A[0][0] for u,v in zip(z[1:],A[0][1:])] for z in A[1:]]
def verify(d):
    assert len(d["force"])==14 and len(d["leg"])==16
    assert all(type(d[q]) is int for q in ["bound","tau","opening","normal","charge"])
    assert all(type(v) is int for v in d["force"])
    assert d['N']==21 and d['K']==d['H']==14 and d['top']==Q(1583,2000) and d["theta"]==Q(11,25) and d["common"]==0 and d["normal"]==d["charge"]==0
    assert Q(d['bound'],D)*1330>Q('167.64162241')
    assert all(isinstance(j,int) and j>=0 for j in d['leg'])
    assert len(d['blocks'])==15
    for k,F in enumerate(d['blocks']):
        n=16-k+int(k>0)
        assert all(type(x) is int for row in F for x in row)
        assert len(F)==n and all(len(row)==n for row in F)
        positive(F)
if __name__=="__main__":
    d=json.load(open(sys.argv[1]))
    for p in ('bound','tau','opening','normal','charge'):d[p]=scale(d[p])
    d['bound']=scale(Q('167.64162242')/1330)
    d['tau']+=scale(Q(sys.argv[3] if len(sys.argv)>3 else '0.0000014'))
    for p in ('leg','force'):d[p]=list(map(scale,d[p]))
    if d["common"]==0:
        assert d["charge"]==0 and d["normal"]==0
        for G in d["blocks"][1:]:
            for row in G:row.append(0)
            G.append([0]*(len(G)+1))
    for F in d['blocks']:
        for i,row in enumerate(F):
            F[i]=list(map(scale,row))
            F[i][i]+=80
    verify(json.loads(json.dumps(d),parse_float=Q))
    json.dump(d,open(sys.argv[2],"w"),indent=1)
    print("verified exact PSD and bound",d['bound']*1330/D)
