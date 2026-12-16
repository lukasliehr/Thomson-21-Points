from prices import *
for stem in sys.argv[1:]:
    x=np.load(stem+'.npz')['x']
    assert max(abs(x[21:]))<1e-6
    v=np.rint(x*S).astype('i8').tolist()
    Path(stem+'.json').write_text(json.dumps(dict(z=v[11:21],angle=v[6:11],link=v[4],weak=v[2]))+'\n')
