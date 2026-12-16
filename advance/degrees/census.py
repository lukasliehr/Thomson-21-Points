"""Audit all partition sizes, record transitions and graph6 stream hashes."""
from pathlib import Path
import sys,hashlib,re,json
if not __debug__:raise SystemExit('enable assertions')
def report():
    n=[0]*5;b=[0]*5
    after=[0]*6
    logs=[]
    for j in range(16):
        raw=Path(f'formed/{j}.g6').read_bytes()
        left=Path(f'cleared/{j}.g6').read_bytes()
        logs0=Path(f'formed/{j}.log').read_text()
        assert f'21 {j}/16' in logs0
        parts=[tuple(map(int,t))for t in re.findall(r'stratum (\d+) (\d+) (\d+)',logs0)]
        assert [x[0]for x in parts]==list(range(5))
        for a,u,v in parts:
            assert 0<=v<=u
            n[a]+=u;b[a]+=v
        assert len(raw)==37*sum(t[2]for t in parts)
        stat=Path(f'cleared/{j}.log').read_text().split()
        assert stat[:7]==[f'formed/{j}.g6','dimension','20','steps','3','damp','35'] and stat[7]=='n'
        s=[int(stat[10]),*map(int,stat[12:16]),int(stat[17])]
        assert sum(s)==int(stat[8])==len(raw)//37 and len(left)==37*s[-1] and min(s)>=0
        after=[a+c for a,c in zip(after,s)]
        it=iter(raw.splitlines(keepends=True))
        assert all(len(r)==37 and r in it for r in left.splitlines(keepends=True))
        logs.append([j,parts,s,hashlib.sha256(raw).hexdigest(),hashlib.sha256(left).hexdigest()])
    assert n==[1174,18337,129786,3001651,33205663]
    assert sum(b)==516288 and after[-1]==237444
    print('census',n,'total',sum(n))
    print('after degree table',b,'excluded',sum(n[2:])-sum(b),'remaining',sum(b))
    print('common, base, agreement rounds, remaining',after)
    for key,folder,num in [('all','formed',sum(b)),('grouped','cleared',after[-1])]:
        blob=b''.join(Path(f'{folder}/{j}.g6').read_bytes() for j in range(16))
        assert len(blob)==num*37 and blob==Path(key+'.g6').read_bytes()
        print(key,num,hashlib.sha256(blob).hexdigest())
    return json.dumps(logs,separators=(',',':'))+'\n'
if __name__=='__main__':
    text=report()
    if sys.argv[1:]==['--save']:Path('ledger.json').write_text(text)
    else:assert Path('ledger.json').read_text()==text
