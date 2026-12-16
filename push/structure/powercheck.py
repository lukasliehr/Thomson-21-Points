"""Verify a bound on the upper tail of pair products."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).parent/'counts'))
from verify import Face,Q,X,Y,Z,display
if not __debug__: raise RuntimeError("Enable assertions")
class Moment(Face):
    def __init__(self,path):
        super().__init__(path)
        data=json.loads(Path(path).read_text())
        self.charge=Q(data['weight'],2**data['scale'])
        assert self.n==21 and not self.factors and self.charge>0
        assert all(w==0 for w in self.linear)
        assert self.box[1][1]>=Q(7915,10**4)
        self.mu=Q(data["hmult"],2**data["scale"])
        self.htarget=data["htarget"]
        assert self.mu>=0 and self.htarget in (0,1) and data["power"]==12 and self.box[1]==(Q(11,25),Q(1583,2000))
    def polynomial(self,j):
        P,D=super().polynomial(j)
        lo,hi=self.box[1]
        P-=self.charge*sum(w**12 for w in (X,Y,Z)[3-j:])/19
        P-=self.mu*(int(j==3)-Q(2*j,19)+Q(76-self.htarget,1330))
        return P,D
if __name__=="__main__":
    obj=Moment(sys.argv[1])
    a,b,c,d=obj.checked(Path(sys.argv[2]).resolve(),Q(int(sys.argv[3]),10**7),weighted=False)
    assert a==b==c==0
    assert obj.htarget==int(sys.argv[4]) and -d/obj.charge < Q((2081,1696)[obj.htarget],1000)
    print("verified sum of power 12 excesses above",obj.box[1][0],"<=",display(-d/obj.charge),flush=True)
