#!/bin/bash
set -euo pipefail
sed "s/(-1,a),(a,b)/(-1,a),(.35,b)/; s/if 'bins' in raw .*/out['edge_min']='0.35'\n if False:/" export_hist.py > export_overlap.py
sed -i "s/\[(Q(-1),a),(a,b)\]/[(Q(-1),a),(rat(data.get('edge_min',data['theta'])),b)]/" counts/verify.py
sed -e 's/R(43, 100), R(4, 5)/R(46, 100), R(99, 125)/;s/\[(Q(-1), Q(43, 100)), (Q(43, 100), Q(4, 5))\]/[(Q(-1), Q(46, 100)), (Q(35, 100), Q(99, 125))]/;s/(A, B)/(R(35, 100), B)/g;s/2\*c\*A\*A/2*c*R(35,100)**2/' curves.py > curve_overlap.py
