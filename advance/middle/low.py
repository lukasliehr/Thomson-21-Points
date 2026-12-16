"""Re-run the low-degree population with one shared-face and three short comparisons."""
from sweep import *
if __name__=='__main__':
    w=int(os.getenv('WORKERS',10))
    phase('low0.g6','low1.g6',24,64,22,0,w)
    phase('low1.g6','low2.g6',36,64,22,0,w)
    phase('low2.g6','low3.g6',36,140,110,115,w)
