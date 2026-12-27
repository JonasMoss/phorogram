# Checking the restored CART work

The [original branch](https://github.com/JonasMoss/phorogram/tree/rescue/cart-long-root) preserves the 69 commits through `d530ec2`. The [commit list](../paired/commits.tsv) gives their subjects. All nine missing tables and the [four-cell argument](../gate/enclose_four.md) are back at their original paths. The surviving CSV excerpts agree with the restored rows and columns.

The restored [coupling program](../recover.cpp) includes the single-pass mode. The [contact calculation](../gate/contact_sum.cpp) checks the previous barrier endpoints. The broader set of [axiom checks](../../../lean/CartCheck.lean) from main is retained.

## Reproduction

Run these checks from the repository root. The [recorded octave test](../branch/README.md#recorded-octave-decision) uses the original draws. The [gate instructions](../gate/README.md) explain how to reproduce the directed sums. None of these checks establishes the probability hypotheses of the [long-root argument](../../../notes/cart-propagation.md#8-one-long-root).

~~~sh
awk '/^import HaarRisk\.Cart/ {print $2}' oracle/lean/CartCheck.lean | xargs lake build
lake env lean oracle/lean/CartCheck.lean
(cd oracle/sim/cart/gate && python3 -B -m unittest test_witness_price test_propagate && python3 -B check_integral.py)
(cd oracle/sim/cart/branch && python3 -B -m unittest test_check_sweep && python3 -B check.py anchor.csv)
(cd oracle/sim/cart/branch && python3 -B check_sweep.py sweep.csv.gz && python3 -B check_sweep.py --tail tail.csv.gz)
python3 -B oracle/sim/cart/gate/propagate_long.py
~~~
