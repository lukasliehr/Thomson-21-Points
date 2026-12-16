"""Additional higher-resolution comparisons of the same form."""
from sweep import *
if __name__=='__main__':
    w=int(os.getenv('WORKERS',10))
    prefix=sys.argv[1]
    phase(prefix+'3.g6',prefix+'4.g6',60,230,260,300,w)
    phase(prefix+'4.g6',prefix+'5.g6',96,700,780,1300,w)
    print('Remaining',prefix,len(Path(prefix+'5.g6').read_bytes())//37)
