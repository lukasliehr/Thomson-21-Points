#!/bin/bash
set -euo pipefail
pkg=${1:-"$HOME/thomson-17-32-study/package"}
cp "$pkg/zonal"/{prepare.py,fast16.cpp,minimum16.cpp,table.py} .
sed -i "s/16,17,18/16,17,18,21/; s/{16:'92/{21:'167.6416224',16:'92/" prepare.py
python3 -B prepare.py 21 6 stable
