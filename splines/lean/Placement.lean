import Irregular

/-! Pointwise optimization of scaled histogram MISE. -/
namespace Phorograms.Placement
noncomputable section

/-- a is local squared bias divided by width cubed, b is density,
q is the number of bins per unit length divided by n^(1/3). -/
def cost (a b q : ℝ) := a / q^2 + b*q
def best (a b : ℝ) := (2*a/b) ^ ((1:ℝ)/3)

lemma cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    (best a b)^3 = 2*a/b := by
  unfold best
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem excess {a b q t : ℝ} (hb : 0 < b) (hq : 0 < q) (ht : t^3 = 2*a/b) :
    cost a b q - 3*b*t/2 = b * (q-t)^2 * (2*q+t) / (2*q^2) := by
  have he := (eq_div_iff hb.ne').mp ht
  unfold cost
  field_simp
  nlinarith

theorem sharp {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q) :
    3*b*best a b/2 ≤ cost a b q := by
  have ht : 0 ≤ best a b := by unfold best; positivity
  rw [← sub_nonneg, excess hb hq (cube a b ha hb)]
  positivity

theorem equality {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q) :
    cost a b q = 3*b*best a b/2 ↔ q = best a b := by
  have ht : 0 ≤ best a b := by unfold best; positivity
  rw [← sub_eq_zero, excess hb hq (cube a b ha hb)]
  have h1 : 0 < 2*q + best a b := by positivity
  have h2 : 0 < 2*q^2 := by positivity
  simp [div_eq_zero_iff, hb.ne', h1.ne', h2.ne', sub_eq_zero]

/-- Exact local scaling. r is the cube root of sample size. -/
theorem scaled_cell {r w : ℝ} (hr : 0 < r) (hw : 0 < w) (bias mass : ℝ) :
    r^2 * (bias + mass / r^3 / w) =
      w * cost (bias / w^3) (mass / w) (1/(r*w)) := by
  unfold cost
  field_simp

open MeasureTheory ProbabilityTheory Histogram

/-- Exact finite partition formula including the binomial correction. -/
theorem scaled_risk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {f : ℝ → ℝ}
    (P : Grid) (hn : 0 < n) (S : Sample μ X f)
    (hf : IntervalIntegrable f volume 0 1)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    {r : ℝ} (hr : 0 < r) (hnr : r^3 = (n : ℝ)) :
    r^2 * μ[P.error X f] + (∑ j ∈ Finset.range P.m, (P.mass f j)^2 / P.width j) / r =
      ∑ j ∈ Finset.range P.m, P.width j *
        cost (P.bias f j / (P.width j)^3) (P.mass f j / P.width j) (1/(r*P.width j)) := by
  rw [(P.exact_mise hn S hf hf2).2, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hw := P.pos (Finset.mem_range.mp hj)
  rw [← scaled_cell hr hw, ← hnr]
  field_simp
  ring
end
end Phorograms.Placement
