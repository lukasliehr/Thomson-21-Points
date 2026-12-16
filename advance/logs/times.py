from pathlib import Path
import csv
from decimal import Decimal
with Path(__file__).with_name('times.tsv').open()as f:rows=list(csv.DictReader(f,delimiter='\t'))
total=sum(Decimal(r['wall_seconds'])for r in rows)
cpu=sum(Decimal(r['user_seconds'])+Decimal(r['system_seconds'])for r in rows)
print('Sum of individual replay stages',total,'seconds,',total//60,'minutes plus',total%60,'seconds')
print('CPU seconds',cpu,'CPU hours',round(cpu/3600,4))
print('Time until one day after charging stages in sequence, hours',round(24-total/3600,4))
