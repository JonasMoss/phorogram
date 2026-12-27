exec(open("signed6.py").read())
cells = {b: list(bridge_cells(b)) for b in drifts}
from ast import literal_eval
W = literal_eval(open("mom4.txt").readlines()[2])
margins=certify(cells,Q('1.09'),Q('2.331'),Q('0'),W)
print(list(round(float(x),5) for x in margins))
