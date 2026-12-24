# Lean plan for the counting bound

Paper proof: `oracle/notes/split-rate.md`, sections 1 and 2. Library `CountGap`, namespace `OracleCount.CountGap`. Everything Gaussian happens on a mesh of width δ with the existing `gaussLaw`, `path`, `cst`, `best`. Real knots enter only at the end, by rounding. K is an absolute constant.

| File | Content |
|---|---|
| `Defs` | `rem`, `add`, merge orders `Mrg` |
| `Path` | `sav_le`, `adds_le`: both sums are at most cost − best |
| `Order` | `exists_order`: a merge order with few large labels |
| `Factor` | `factor_le`: the exponential moment splits into factors |
| `Leaf` | `leaf_small`: the factor of one bin |
| `Fixed` | `fixed_le`: Proposition 4 |
| `Family` | `mesh_family`: the bound for finite families on a mesh |
| `Round` | `family_gap`: the same for real knots and any Brownian motion on [0,h] |
| `Split` | trees with q fractions, the Gaussian and the empirical risk |

## Statements

**Factor.** For `0 < ε`, `0 < δ`, `T.Ok δ p q` and measurable `g : ℝ → ℝ≥0∞`,

    ∫⁻ x, g (path δ x q - path δ x p) *
        ENNReal.ofReal (exp (-(T.sav ε δ (path δ x) p q + T.adds δ (path δ x) p q)/(2*ε))) ∂gaussLaw
      ≤ (∫⁻ y, g y ∂gaussianReal 0 (wid δ p q).toNNReal) *
        (T.labels.map fun β => ENNReal.ofReal (2 * √(max ε β))).prod *
        ((T.bins p q).map fun e => leafMean ε δ e.1 e.2).prod

with `leafMean ε δ p q = ∫⁻ x, ENNReal.ofReal (exp (-(add δ (path δ x) p q)/(2*ε))) ∂gaussLaw`. Induction on T. Leaf: `add` depends on the bridge only, which is independent of the increment. Node: the two sides are independent. Apply the induction hypothesis to each side with the other one fixed. By `stepOf_split`, `rem` is Y² − b with Y = (b₀X₁ − a₀X₂)/√(a₀b₀(a₀+b₀)) for increments X₁, X₂ over lengths a₀, b₀, and b ≤ β. Y is standard normal and independent of X₁+X₂. With u = min(1,ε/β) the factor is E exp(−u(Y²−b)/(2ε)) ≤ e^{1/2}(1+u/ε)^{-1/2} ≤ 2√max(ε,β), as ub ≤ ε.

**Leaf.** There is K > 0 such that for all ε, L, ρ > 0 there is δ₀ > 0 with

    leafMean ε δ p q ≤ ENNReal.ofReal (K*ε/(wid δ p q)^3 + ρ)

for 0 < δ ≤ δ₀, p < q, wid δ p q ≤ L. For (wid)³ ≤ Kε this is trivial, since leafMean ≤ 1. Otherwise n = q − p is large. Let D be the bridge of the path over the bin, at the points 0..n. *Cyclic lemma:* for d ≥ 1 the probability that D has no sign change between neighbours in [d, n−d] is at most 4d/n. Proof: the law of the increments is invariant under cyclic shifts. If shifts s and s' both have only positive values at all distances ≥ d, then |s−s'| < d on the circle, since each value would be below the other. The same for negative values. At a sign change k, k+1 one has D_k² ≤ (D_{k+1}−D_k)², so the knot k at distance a from the nearer end saves at least h²a/8 − 2(D_{k+1}−D_k)²/a. The last term is small off an event of small probability when a ≥ δn^{3/4}. Sum over d.

**Family.** There are κ > 0 and K such that for A ≥ 1 and L ≥ 1 there is δ₀ > 0 with

    (sharpC + κ/A^2) * (m*δ) - K ≤ ∫ x, 𝒯.inf' h𝒯 (fun T => tot (cst δ (path δ x)) (insert 0 (insert m T)) 0 m) ∂gaussLaw

for 0 < δ ≤ δ₀, 1 ≤ mδ ≤ L and every nonempty `𝒯 : Finset (Finset ℕ)` with T ⊆ Ioo 0 m for T ∈ 𝒯 and #{T ∈ 𝒯 | #T = N} ≤ A^N for all N.

**Round.** The same κ (or a smaller one) and K. Let X be a `GaussianClock μ X A'` with A' t = t on [0,h], h ≥ 1. For a list l of reals with 0 < l₁ < … < l_N < h let `listCost X h ω 0 l` be the sum of len³/12 + increment²/len over the bins. For a countable index type ι, T : ι → lists of this kind with at most A^N indices of length N (as `Set.encard`), ∫ ⨅ i, listCost … ≥ (sharpC + κ/A²)h − K. First finite families: round the knots to a mesh h/r, r → ∞. For large r distinct knots stay distinct, and the cost converges in L¹. Then take finite subfamilies.

**Split.** At most (4q)^N shapes in `Shape S` have N forks, q = #S. e^x · `SplitField.cost` for `whiteField` is `listCost` of the process √h w(t/h), h = e^x. So the profile is at least sharpC + κ/q². Final statements: as `empirical_shared_gap` with κ/q² in place of κ/(q+1)^10, and for general S the profile P of `empirical_profile` with P x ≥ sharpC + κ/q² for all x, and the limit inferior of the empirical risk.
