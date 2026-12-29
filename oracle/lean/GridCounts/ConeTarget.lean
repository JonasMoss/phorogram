module

public import GridCounts.ConeReplace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Approximation cost on a bin with nearly constant slope

In oracle/notes/ratio-one-general.md, §3, Lemma 1, item 2, the target
is specified by its increments. Compare squared increments directly,
since their integral over pairs determines the integrated squared bias.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Approximation cost on [a,b], using distance from a as coordinate. -/
def targetBias (q : ℝ → ℝ) (a b : ℝ) : ℝ := bias (fun x => q (a+x)) (b-a)

private theorem reflect (g : ℝ → ℝ) (a b : ℝ) :
    (∫ x in (0:ℝ)..b-a, g (a+x)) = ∫ x in (0:ℝ)..b-a, g (b-x) := by
  rw [intervalIntegral.integral_comp_add_left g a,
    intervalIntegral.integral_comp_sub_left g b]
  simp [add_sub_cancel]

/-- Equivalently use distance from b. -/
theorem targetBias_rev (q : ℝ → ℝ) (a b : ℝ) :
    targetBias q a b = bias (fun x => q (b-x)) (b-a) := by
  unfold targetBias bias average
  rw [reflect q a b]
  exact reflect (fun y => (q y - (∫ x in (0:ℝ)..b-a, q (b-x)) / (b-a))^2) a b

private theorem center {q : ℝ → ℝ} (hq : Continuous q) {l : ℝ} (hl : 0 < l)
    (z : ℝ) : (∫ x in (0:ℝ)..l, (q x - z)^2) =
      bias q l + l * (z - average q l)^2 := by
  let u := average q l
  have eq : (∫ x in (0:ℝ)..l, q x - u) = 0 := by
    rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    unfold u average
    field_simp
    ring
  have h : Continuous (fun x => q x - u) := hq.sub continuous_const
  have decomp (x : ℝ) :
      (q x - z)^2 = (q x - u)^2 + (2*(u-z)) * (q x - u) + (z-u)^2 := by ring
  simp_rw [decomp]
  have g : Continuous (fun x => 2*(u-z) * (q x - u)) := continuous_const.mul h
  erw [intervalIntegral.integral_add (((h.pow 2).add g).intervalIntegrable _ _)
       intervalIntegrable_const,
      intervalIntegral.integral_add ((h.pow 2).intervalIntegrable _ _)
       (g.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, eq, mul_zero, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rfl

private theorem bias_id {l : ℝ} (hl : 0 < l) : bias (fun x => x) l = l^3 / 12 := by
  have h := center continuous_id hl 0
  have ha : average (fun x => x) l = l/2 := by
    rw [average, integral_id]
    field_simp
    ring
  change (∫ x in (0:ℝ)..l, (x - 0)^2) =
      bias (fun x => x) l + l * (0 - average (fun x => x) l)^2 at h
  simp only [sub_zero, integral_pow, ha] at h
  norm_num at h
  linarith

private theorem pair_integral {q : ℝ → ℝ} (hq : Continuous q) (l : ℝ)
    (A : ℝ) :
    (∫ y in (0:ℝ)..l, A * (bias q l + l * (q y - average q l)^2)) =
      2*l * (A * bias q l) := by
  have g : Continuous (fun y => l * (q y - average q l)^2) :=
    continuous_const.mul ((hq.sub continuous_const).pow 2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (g.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      sub_zero, smul_eq_mul]
  unfold bias
  ring

/-- A comparison of all pairwise squared increments on a bin transfers
to the integrated squared bias, with exactly the same coefficients. -/
theorem bias_compare {f g : ℝ → ℝ} {l A B : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hl : 0 < l)
    (h : ∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l, A * (f x - f y)^2 ≤ B * (g x - g y)^2) :
    A * bias f l ≤ B * bias g l := by
  have cont {q : ℝ → ℝ} (hq : Continuous q) (C z : ℝ) :
      Continuous (fun x => C * (q x - z)^2) :=
    continuous_const.mul ((hq.sub continuous_const).pow 2)
  have outer {q : ℝ → ℝ} (hq : Continuous q) (C : ℝ) :
      Continuous (fun y => C * (bias q l + l * (q y - average q l)^2)) :=
    continuous_const.mul (continuous_const.add (cont hq _ _))
  rw [← mul_le_mul_iff_right₀ (show 0 < 2*l by positivity),
    ← pair_integral hf l, ← pair_integral hg l]
  apply intervalIntegral.integral_mono_on hl.le
    ((outer hf A).intervalIntegrable _ _) ((outer hg B).intervalIntegrable _ _)
  intro y hy
  have ht := intervalIntegral.integral_mono_on (μ := volume) hl.le
    ((cont hf A (f y)).intervalIntegrable _ _) ((cont hg B (g y)).intervalIntegrable _ _)
    (fun x hx => h x hx y hy)
  rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    center hf hl, center hg hl] at ht

/-- In the normalization of the common-knot event the reference slope
has absolute value one. This comparison also allows a decreasing target. -/
theorem targetBias_bounds {q : ℝ → ℝ} {a b : ℝ} (hq : Continuous q) (hab : a < b)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      (1 - 1/10^12) * (x-y)^2 ≤ (q x - q y)^2 ∧
      (q x - q y)^2 ≤ (1 + 1/10^12) * (x-y)^2) :
    (1 - 1/10^12) * (b-a)^3 / 12 ≤ targetBias q a b ∧
    targetBias q a b ≤ (1 + 1/10^12) * (b-a)^3 / 12 := by
  have hl := sub_pos.mpr hab
  have g : Continuous (fun x => q (a+x)) :=
    hq.comp (continuous_const.add continuous_id)
  have mem (x : ℝ) (hx : x ∈ Icc 0 (b-a)) : a+x ∈ Icc a b :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  unfold targetBias
  rw [mul_div_assoc, mul_div_assoc, ← bias_id hl]
  constructor
  · rw [← one_mul (bias (fun x => q (a+x)) (b-a))]
    apply bias_compare continuous_id g hl
    intro x hx y hy
    simpa only [add_sub_add_left_eq_sub, one_mul, id_eq] using (h _ (mem x hx) _ (mem y hy)).1
  · rw [← one_mul (bias (fun x => q (a+x)) (b-a))]
    apply bias_compare g continuous_id hl
    intro x hx y hy
    simpa only [add_sub_add_left_eq_sub, one_mul, id_eq] using (h _ (mem x hx) _ (mem y hy)).2

end OracleCount.GridCone
