#!/bin/bash
set -euo pipefail
pkg=${1:-"$HOME/thomson-17-32-study/package"}
cp -r "$pkg/counts" .
cp "$pkg/special"/{hist.py,export_hist.py,bins.py} .
sed -i 's/CAND={16/CAND={21:167.6416224,16/' counts/search.py
sed -i 's/self.n in (16,17,18)/self.n in (16,17,18,21)/' counts/verify.py
sed -i "s/BASE.parent\//'BASE'\//g; s/'BASE'/BASE/g" hist.py
sed -i "s/parent.resolve().parent/parent.resolve()/" export_hist.py
sed -i 's/n=18/n=21/; s/==18/==21/; s/16-d/19-d/; s/\*816/\*1330/; s/2\*(48-r)/2*(57-r)/; s/^  p=Path.*/  p=Path(f"21-r{r}.g6")/; s/  ok=.*/  ok=(v<=7)/' bins.py
sed -i '/^  G=rows(p)/i\  if not p.stat().st_size:continue' bins.py
cp hist.py historical.py
python3 -B hist.py setup
g++ -std=c++20 -O3 counts/ref/bern.cpp -o bern
