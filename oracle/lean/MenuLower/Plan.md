# The lower bound for every menu: statement and lemma plan

Status: proved, `menu_lower` in `Main.lean`.

M7 of `notes/menu-plan.md`. Paper proof: `notes/score-knots.md` (Theorem 2, Proposition 3) and
`notes/mesh-excess.md`.

## Statement

```lean
theorem menu_lower : ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 →
      (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      freeConst f + (c * (scoreJ f)^(3/2:ℝ) - ε)/√l ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n
```

`knotLoss f X S` (SharpRisk/KnotStep) is the least loss at the sample X over the partitions of [0,1]
with all knots in S. The points 0 and 1 are always allowed and are not counted. The quantifiers are
"for all large n, for all M", so M may depend on f and n in any way. The integrand is integrable
for finite M (`menu_integrable`), so the integral is a true mean. The uniform density needs no
exception: there J = 0, and the bound only says that the risk is at least -ε/√l.

Compared with the note: Theorem 2 has an exact limit and allows families F_n of menus with
log|F_n| = o(n^{1/3}), from which the sample may choose. Proposition 3 is the lower bound for uneven
spacing. Here the menu is fixed before the sample is seen, and only the lower bound occurs.

## Difference from the paper proof

The note takes the limit in one block uniformly over the menus with a price per knot and a
compactness argument for the positions. Lean rounds the allowed knots to a fixed fine grid of the
block instead. Then only finitely many sets A of allowed grid points occur in a block, and
uniformity over M costs nothing.

* Block J has T units of length about n^{-1/3} and T k cells. A cell is allowed if M has a point in
  it. Points closer than one cell become one point, so crowded menus cause no trouble. The
  allowed cells of all blocks are at most |M|.
* A partition with knots in M becomes a chain through allowed cells and the base points 0, k,
  Tk-k, Tk of the block. This is the block comparison of the free lower bound (SharpRisk/Compare),
  whose chain visits only these points. The errors are the old ones and do not depend on M.
* For μ > 0 the sum over the blocks of E V_J(A_J) + μ |A_J| is at least the sum of the minimum over
  all A, which does not see M. For n → ∞ its average tends to the integral of
  min over A of [modelRisk with allowed set A at (|f'|, f)] + μ |A|.
* Gaussian block with allowed set A, density b, slope a. Take windows of width
  w = min((μ/b)^{2/3}, μ₀) in natural units. Either A has at least const L/w points, which costs
  const L √w in units of b, or most windows contain no point of A. In the second case the mesh
  "multiples of the window width, plus A" has small gaps and contains A. The midpoints of the empty
  windows are not in A, have equal gaps on both sides, and `MeshExcess.mean_excess` gives const √w
  per unit length. So menus with few or no knots in a block are completed, and nothing is thinned.
* Result per unit length: C (ab)^{2/3} + c b^{1/3} a^{2/3} min(μ^{1/3}, κ b^{1/3}), if T and k are
  large depending on (a,b,μ). Integrate over x (T, k → ∞, dominated), then
  μ^{1/3} = t = const √(J/l) and l → ∞: const J t - t³ l = const J^{3/2}/√l.

No Hölder inequality and no compactness is needed. Order of the choices: f, ε, l, μ, then T and k,
then n. The bias factor 1+3ε' of the block comparison depends on l, which is allowed.

Not covered: menus chosen from the sample, menus with l growing with n (the threshold for n depends
on f, ε and l), and the exact limit of Theorem 2 in the note.

## Files

1. `Bar`: `barCost A m c`, the cost c with a penalty c 0 m for steps to a point outside A. Its `opt`
   is the least cost of the chains in A. Bounds, Lipschitz continuity, integrability.
2. `Compare`: the block comparison for allowed cells.
3. `Cells`: allowed cells of M, their number; the comparison summed over the blocks, in the mean.
4. `Limit`: the limit in one block for a fixed A, and of the average of the priced minimum.
5. `Group`: sums of unequal groups of standard normals, scaled, are again standard normals.
6. `Mesh`: the completed mesh and its centres. `Model`: the bound for a Gaussian block.
7. `Integral`: T, k → ∞ in the integral. `Main`: choice of the parameters, `menu_lower`.
