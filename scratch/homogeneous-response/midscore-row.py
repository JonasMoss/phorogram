from ast import literal_eval
from pathlib import Path
import sys
data=literal_eval(Path(sys.argv[1]).read_text().strip().splitlines()[-1])
data=[v-110*max(i-71,0)**2 for i,v in enumerate(data)]
print("    ('"+sys.argv[2]+"', '"+sys.argv[3]+"', [")
for i in range(0,len(data),7): print('        '+', '.join(map(str,data[i:i+7]))+',')
print('    ]),')
