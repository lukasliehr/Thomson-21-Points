"""Optional scheduling for the single-crossing search in sweep.py."""
from equilibrium import *

if __name__ == '__main__':
    Path('shapes').mkdir(exist_ok=True)
    for j, group in reps.items():
        for i, S in enumerate(group):
            w, m, _, _ = signature(j, S)
            if m != 1 or Path(f'first/{j}.{i}.json').exists():
                continue
            x, value = get(j, i)
            np.save(f'shapes/{j}.{i}', x)
            print(j, i, w, round(float(value), 7), len(gaps(j, i)), flush=True)
