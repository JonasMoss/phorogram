module

public import RegularSecond.Select.Mean

/-! # The split of a lag criterion

If all observations are in (0,1], `lagCrit` is a term free of m, plus its mean, plus the local form
with slope weight 2s, plus the cross part. This is an identity. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {m n j l : ℕ}

/-- The part of the criterion that is free of m: $2sP_nf-s\int f^2$. -/
def critFree (f : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (X : Fin n → ℝ) : ℝ :=
  lagTotal K a * (2 * ((∑ i, f (X i)) / n) - ∫ x, f x ^ 2)

theorem integral_avg_mul (hf : UnitDensity f f') (hm : 0 < m) :
    ∫ x in (0:ℝ)..1, (avg f (1 / m) 0 x - f x) * f x = -bias f (1 / m) 0 := by
  have hh : (0:ℝ) < 1 / m := by positivity
  have ha := memLp_avg (a := 0) hh hf.memLp
  rw [← hf.integral_eq (g := fun x => (avg f (1 / m) 0 x - f x) * f x) fun x h => by simp [h]]
  have h1 := step_orth (a := 0) hh (G := fun k => mass f (1 / m) 0 k / (1 / m)) ha hf.memLp
  have i1 : Integrable fun x => (f x - avg f (1 / m) 0 x) ^ 2 := (hf.memLp.sub ha).integrable_sq
  have i2 : Integrable fun x => avg f (1 / m) 0 x * (f x - avg f (1 / m) 0 x) :=
    ha.integrable_mul (hf.memLp.sub ha)
  calc _ = ∫ x, (-(f x - avg f (1 / m) 0 x) ^ 2 - avg f (1 / m) 0 x * (f x - avg f (1 / m) 0 x)) := by
        congr 1; ext x; ring
    _ = _ := by
        have i3 : Integrable fun x => -(f x - avg f (1 / m) 0 x) ^ 2 := i1.neg
        rw [integral_sub i3 i2, integral_neg]
        change _ - (∫ x, avg f (1 / m) 0 x * (f x - avg f (1 / m) 0 x)) = _
        change (∫ x, avg f (1 / m) 0 x * (f x - avg f (1 / m) 0 x)) = 0 at h1
        rw [h1, sub_zero]; rfl

theorem slopePart_eq (hf : UnitDensity f f') (hm : 0 < m) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : Inside X) : slopePart f m X =
      m / n * (∑ j ∈ Finset.range m, pr f m j * xi f m X j) - (∑ i, f (X i)) / n + ∫ x, f x ^ 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ i, avg f (1 / m) 0 (X i) = m * ∑ j ∈ Finset.range m, (n * pr f m j ^ 2 +
      pr f m j * xi f m X j) := by
    refine (hasSum_bins (hasSum_count (1 / m) 0 X fun k => mass f (1 / m) 0 k / (1 / m))
      fun j hj => by rw [count_outside hm hX hj]; simp).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [xi, pr]; field_simp; ring
  have h2 := sum_pr_sq hf hm
  rw [slopePart, integral_avg_mul hf hm, Finset.sum_sub_distrib, h1, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have e : bias f (1 / m) 0 = (∫ x, f x ^ 2) - m * ∑ j ∈ Finset.range m, pr f m j ^ 2 := by linarith
  rw [e]
  field_simp
  ring

/-- **The split.** -/
theorem lagCrit_split (hf : UnitDensity f f') (K : ℕ) (a : ℕ → ℝ) (β : ℝ) (hm : 0 < m) (hn : 0 < n)
    {X : Fin n → ℝ} (hX : Inside X) : lagCrit K a β m X = critFree f K a X + critMean f K a β n m +
      form K a (2 * lagTotal K a) f m X + crossPart K a f m X := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hc (j : ℕ) : (count (1 / m) 0 X (j:ℤ) : ℝ) = xi f m X j + n * pr f m j := by rw [xi]; ring
  have h1 : ∑ j ∈ Finset.range m, (count (1 / m) 0 X (j:ℤ) : ℝ) ^ 2 =
      (∑ j ∈ Finset.range m, xi f m X j ^ 2) + 2 * n * (∑ j ∈ Finset.range m, pr f m j * xi f m X j) +
        n ^ 2 * ∑ j ∈ Finset.range m, pr f m j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hc]; ring
  have h2 (l : ℕ) : ∑ j ∈ Finset.range (m - l),
      ((count (1 / m) 0 X (j + l : ℕ) : ℝ) - count (1 / m) 0 X (j:ℤ)) ^ 2 =
      (∑ j ∈ Finset.range (m - l), ((xi f m X (j + l) - xi f m X j) ^ 2
        - n * (pr f m j + pr f m (j + l) - (pr f m (j + l) - pr f m j) ^ 2))) +
      n * lagMass f m l + 2 * n * (∑ j ∈ Finset.range (m - l),
        (pr f m (j + l) - pr f m j) * (xi f m X (j + l) - xi f m X j)) + n ^ 2 * lagEnergy f m l := by
    rw [lagMass, lagEnergy, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hc, hc]; ring
  have h3 : ∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
      ((count (1 / m) 0 X (j + l : ℕ) : ℝ) - count (1 / m) 0 X (j:ℤ)) ^ 2 =
      (∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l), ((xi f m X (j + l) - xi f m X j) ^ 2
        - n * (pr f m j + pr f m (j + l) - (pr f m (j + l) - pr f m j) ^ 2))) +
      2 * n * (∑ l ∈ Finset.Icc 1 K, a l * ∑ j ∈ Finset.range (m - l),
        (pr f m (j + l) - pr f m j) * (xi f m X (j + l) - xi f m X j)) +
      n ^ 2 / m * ∑ l ∈ Finset.Icc 1 K, a l * (m * lagEnergy f m l + m / n * lagMass f m l) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h2 l]; field_simp; ring
  have h4 : ∑ j ∈ Finset.range m, (xi f m X j ^ 2 - n * (pr f m j - pr f m j ^ 2)) =
      (∑ j ∈ Finset.range m, xi f m X j ^ 2) - n * (1 - ∑ j ∈ Finset.range m, pr f m j ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hf.sum_pr hm]
  have h5 := sum_pr_sq hf hm
  have e : bias f (1 / m) 0 = (∫ x, f x ^ 2) - m * ∑ j ∈ Finset.range m, pr f m j ^ 2 := by linarith
  rw [lagCrit, h1, h3, form, quadPart, h4, slopePart_eq hf hm hn hX, critFree, critMean, crossPart, e]
  field_simp
  ring

end OracleCount.RegularSecond
