exec(open("check-signed.py").read())
cells = {b: list(bridge_cells(b)) for b in drifts}
from ast import literal_eval
W = literal_eval(open("mom4.txt").readline())
margins=certify(cells,Q('1.08'),Q('2.3145'),Q('.012'),W)
print(list(round(float(x),5) for x in margins))
