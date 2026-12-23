# Plan: no rule is uniformly sharp on a ball in H¹[0,1]

The statement is Theorem 1 of `oracle/notes/uniformity.md` with its constant c₀(f₀) min(δ²,1). It is a
little stronger: f₀ may be uniform, and the threshold for n does not depend on the rule. The contract is
in `oracle/notes/wip/no-uniform-ball.lean`.

## Changes to the paper proof

1. **Linear base.** The paper puts the bumps on the set where f₀ has slopes of order one. Here f₀ is
   first replaced by a linear density with a fixed slope b on a short interval J where f₀ is close to
   one. Such a point exists because f₀ has integral one. Among k neighbouring intervals of length u/k
   there is one with little energy, by the pigeonhole principle. So the change costs O(1/k) in the square
   of the H¹ norm, and k is of order 1/min(δ²,1). The height of the linear piece keeps the mass.
2. **The rest of [0,1]** is cut off by two knots in J. Two extra knots cost at most C/(|J| n) in mean, and
   the gain is of order |J| n^(-2/3). So the repair of the partition uses bins in J only, and the
   tube is needed on J only.
3. **Zeros of f₀** do no harm. The product laws are compared with the law of the base density. The ratios
   are between 1/2 and 2.
4. The rest is the proof for Lipschitz classes: `Bump`, `Signs`, `Ratio` and most lemmas of `Family` and
   `Repair` are used without change.

## Files

| File | Content | Lines |
|---|---|---|
| `BallTube.lean` | the largest count error on [0,1] in mean, the tube on an interval | 218 |
| `BallRepair.lean` | the window with bounds lo and hi, one more knot | 360 |
| `BallFamily.lean` | a change of a density, the family over a base that is linear on J, windows | 371 |
| `BallLaw.lean` | product laws relative to the base, common mass of the two signs | 193 |
| `BallAverage.lean` | the average, `flat_bad`: the lower bound for one base density | 349 |
| `BallBase.lean` | the base density, its distance to f₀ | 421 |
| `BallMain.lean` | `no_uniform_ball`, `no_uniform_ball_mean` | 126 |

## State

Finished, no sorry, 2038 lines (first estimate 1550). Constants: y from `exists_tube_on`, D = 400y+5,
b = 1/(1+24y^3), l = (n b^2)^(-1/3). For one base density with a linear piece of length 4r the excess is
c₁ r/(∫f₁'² + 1) with an absolute c₁ (`flat_bad`). The pieces have r = u/m with u depending on f₀ and
m of order 1/min(δ²,1).
