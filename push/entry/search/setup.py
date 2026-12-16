"""Prepare the numerical proposal code from the 15 point reference."""
import shutil,sys,os
from pathlib import Path
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path.home()/'Thomson-15-Points/Certificates/Reference'
for sub in ['camp/src-b','camp/exact','reduction/day/solver']:
    d=Path('ref')/sub;d.mkdir(parents=True,exist_ok=True)
    for f in (src/sub).iterdir():
        if f.suffix in ('.py','.cpp') or f.name=='Makefile':shutil.copyfile(f,d/f.name)
f=d/'forms.py';s=f.read_text()
find='vfree[j : j + m.D + 1] = rr[off : off + m.D + 1]'
assert s.count(find)==1
f.write_text(s.replace(find,find+' - m.rhs[off : off + m.D + 1]'))
f=Path('ref/camp/src-b/tb2.py')
s=f.read_text();i=s.index('                    R = svec_rows(Q[k]');j=s.index('                    if len(nz):',i)
s=s[:i]+'''                    i1=np.nonzero(np.any(f1!=0,axis=0))[0]
                    i2=np.nonzero(np.any(f2!=0,axis=0))[0]
                    m1,m2=np.repeat(i1,len(i2)),np.tile(i2,len(i1))
                    pi,qi=np.minimum(m1,m2),np.maximum(m1,m2)
                    nz=qi*(qi+1)//2+pi
                    R=Q[k][:,None]*f1[:,m1]*f2[:,m2]*np.where(m1==m2,1.0,1/S2)
'''+s[j:]
f.write_text(s.replace('self.P3 @ R[:, nz]', 'self.P3 @ R'))
# Include the box-product multiplier in the untrusted converter, then use
# the same checker as for the final packed certificate.
f=Path('ref/camp/exact/certlib.py')
s=f.read_text()
find='("lo", "hi") and w[2:]'
assert s.count(find)==1
f.write_text(s.replace(find,'("lo", "hi", "bp") and w[2:]'))
shutil.copyfile(Path(__file__).resolve().parents[1]/'check16.py',f.with_name('check16.py'))
