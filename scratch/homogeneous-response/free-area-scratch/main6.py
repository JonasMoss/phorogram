exec(open("check-signed.py").read())
cells = {b: list(bridge_cells(b)) for b in drifts}
from ast import literal_eval
W = literal_eval(open("price.txt").readlines()[2])
margins=certify(cells,Q('1.02'),Q('2.046'),Q('.3'),W)
print(list(round(float(x),5) for x in margins))
