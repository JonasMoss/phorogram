# Constants for a fixed set of split fractions

Programs for [split-constants.md](../../notes/split-constants.md). Python needs NumPy only.

| File | What it does |
|---|---|
| [one_fraction.py](one_fraction.py) | $C_{\{p\}}$ and the midpoint profile from the recursion for the law of the gain. No simulation |
| [one_fraction_table.py](one_fraction_table.py), [one_fraction.txt](one_fraction.txt) | the table over $p$, the profile, and changes of the numerical settings (about a minute) |
| [patterns.py](patterns.py), [patterns.txt](patterns.txt) | one pattern with several pieces: constants, phases and swings for [split-patterns.md](../../notes/split-patterns.md) (a few seconds) |
| [templates.py](templates.py) | finite test for adding the base pattern to a menu of [templates](../../notes/split-patterns.md#8-a-finite-test-for-templates-of-one-pattern). Run `python3 templates.py` for the checks |
| [add_pattern.py](add_pattern.py), [add_pattern.txt](add_pattern.txt) | halving with a second pattern, on the same paths (a few seconds) |
| [certify.py](certify.py), [certify.txt](certify.txt) | two-sided bounds for Theorem 3 in exact integer arithmetic. `python3 certify.py` takes about a minute, `python3 certify.py 500` a second |
| [check_lower.py](check_lower.py), [check_lower.txt](check_lower.txt) | tests of two steps in the lower bound of [split-rate.md](../../notes/split-rate.md) (a few seconds) |
| [menus.cpp](menus.cpp) | several fractions: Brownian paths, all mesh intervals, free knots on the same paths |
| [menus.py](menus.py), [combine.py](combine.py) | tables of the raw output, and the estimates of $C_S-C$ |
| [summary.txt](summary.txt) | output of combine.py |

Runs behind `summary.txt` (the raw output is not kept, the seeds reproduce it):

```
g++ -O3 -march=native -ffast-math -o menus menus.cpp
M="50 40 40-60 35-65 30-70 40-50-60 30-50-70 25-50-75 e5 e7 e9 e15 e19 e31"
./menus 64 3 128 230 21 $M > A1.out      # about 20 minutes each with four programs at once
./menus 64 3 128 230 22 $M > A2.out
./menus 32 2 256 230 23 $M > B1.out
./menus 256 4 16 40 31 40-60 30-50-70 e3 e5 e7 e9 e15 e19 e31 e63 > F1.out
timeout 280 ./menus 256 4 16 4000 32 50 40 40-60 30-50-70 e3 e5 e7 e9 e15 e19 e31 e63 > F2.out
python3 combine.py A1.out A2.out -- B1.out -- F1.out F2.out
```

Menu names: `40-60` is $\{0.4,0.6\}$, `e5` is $\{\frac16,\dots,\frac56\}$. `F2` stops on time, so its number of paths depends on the machine.

*Check of the whole chain.* With 6,850 paths of length 64 (`./menus 64 2 64 100000 41 50 40`, seeds 41 and 42, 85 seconds each) the exact values for $p=0.5$ and $0.4$ minus the simulated excess give $\varphi(64)=0.2460(10)$ and $0.2453(8)$, against $0.2454$ from [multilevel.txt](../placement/multilevel.txt). For $\varphi(32)$ it is $0.2584(10)$ and $0.2573(8)$ against $0.2579$. In the two long runs the fits for $p=0.5$ and $0.4$ were up to 2.7 standard errors low, which these extra paths did not repeat.
