# Trees that see only the data

For [the note on raw trees and the taut string](../../notes/raw-trees.md). Local model, no samples.

```
g++ -O2 -std=c++17 trees.cpp -o trees
./trees cand M L replicates seed      # tested random candidates
./trees low M L replicates seed       # lowest of M candidates, direction known
./trees string mesh L replicates seed # string, its prunings, middle half, midpoint
python check.py                       # exact tests of Theorems 1 and 1'
python exact.py > exact.txt           # one candidate and midpoint, exact recursions
```

`model.csv` has L = 64 (48 for mesh 256). Seeds: 1 for cand, 21 and 22 for low, 3, 4 (mesh 256) and 11 to 13 (mesh 64) for string. Repeated rows are different seeds.
