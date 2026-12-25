from geofit import *
from core import reflex

tasks = reflex.events(dx.limited(dx.read()))
jobs = [(j, t, k, qs, "angle") for (j, t, k), qs in tasks.items()]
balance.setup()
with mp.get_context("fork").Pool(int(os.getenv("WORKERS", 5))) as team:
    team.map(solve, jobs, chunksize=1)
