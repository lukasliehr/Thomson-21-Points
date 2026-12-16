"""Min-marginal agreement with exact integer shifts. Pruning independent of convergence."""
def simple(fs,v,c,fixed,loops=5):
    rows=[row[:7]for row in c]
    const=v-sum(min(row)for row in rows)
    adj=[[]for i in range(57)]
    for i,ee in enumerate(fs):
        for k,r in enumerate(ee):adj[r].append((i,k))
    assert all(len(q)==2 for q in adj)
    while True:
        mask=[[j for j in range(7)if all(not fixed[i] or fixed[i]==(1+((j>>k)&1)) for k,i in enumerate(ee))]for ee in fs]
        if any(not m for m in mask):return True,0,[]
        for it in range(loops):
            for e,[(i,k),(j,h)]in enumerate(adj):
                if fixed[e]:continue
                l=[min((rows[g][m] for m in mask[g] if ((m>>s)&1)==a),default=None) for g,s in [(i,k),(j,h)]for a in [0,1]]
                if None in l:continue
                shift=(l[3]-l[2]-l[1]+l[0])//2
                for m in range(7):
                    if m>>k&1:rows[i][m]+=shift
                    if m>>h&1:rows[j][m]-=shift
        mins=[min(row[j] for j in m)for row,m in zip(rows,mask)]
        cost=const+sum(mins)
        if cost>0:return True,cost,[]
        delta=[[0,0] for i in range(57)]
        changed=0
        for e,q in enumerate(adj):
            if fixed[e]:continue
            for a in range(2):
                delta[e][a]=sum(min((rows[i][j]-mins[i] for j in mask[i] if (j>>k)&1==a),default=1<<200)for i,k in q)
            l,h=delta[e]
            if cost+h>0:fixed[e]=1;changed+=1
            if cost+l>0:fixed[e]=2;changed+=1
            if min(cost+h,cost+l)>0:return True,cost,delta
        if not changed:return False,cost,delta

def run(fs,vc,fixed):
    while True:
        count=fixed.count(0);best=-1<<150
        for v,c in vc:
            ok,val,d=simple(fs,v,c,fixed)
            if ok:return True,val,[]
            if val>best:best=val;delta=d
        if fixed.count(0)==count:return False,best,delta
