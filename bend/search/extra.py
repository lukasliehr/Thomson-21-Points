"""Propose further hull exclusions in the two 58-contact assignments."""
from pathlib import Path
import sys

repo = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(repo))
from bend import pole

sys.path.insert(0, str(repo / "whole"))
import search

if __name__ == "__main__":
    assert not search.double
    search.sources[search.name] = pole.cases
    search.dest = pole.wd / "build/extras"
    search.go()
