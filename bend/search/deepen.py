"""Resume the scalar search below incomplete paths only."""

from lens1 import *
from flux.search import solve as scalar_search


def uncovered(j, i):
    return list(finds(j, i))


if __name__ == "__main__":
    scalar_search.place = repo / "flux/build/return"
    scalar_search.missing = uncovered
    scalar_search.setup()
    scalar_search.schedule()
