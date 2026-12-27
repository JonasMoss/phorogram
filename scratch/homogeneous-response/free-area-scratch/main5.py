exec(open("check-signed.py").read())
cells = {b: list(bridge_cells(b)) for b in drifts}
from ast import literal_eval
W = literal_eval(open("price.txt").readline())
margins=certify(cells,Q('1.05'),Q('2.19'),Q('.14'),W)
print(list(round(float(x),5) for x in margins))
