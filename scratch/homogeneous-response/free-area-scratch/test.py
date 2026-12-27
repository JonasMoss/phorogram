exec(open('check-signed.py').read())
for b in drifts:
 c=list(bridge_cells(b))
 print(b,len(c),sum(x[1] for x in c)/S,max(x[2].hi-x[2].lo for x in c)/S)
