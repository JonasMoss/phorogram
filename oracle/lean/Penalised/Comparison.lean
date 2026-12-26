module
public import Penalised.Refine
public import StepCounts.Bound
import Mathlib.Tactic

/-! The penalised comparison is pathwise. No independence is assumed between cuts and data. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {B C : Bins} {w δ price : ℝ} {X : Fin n → ℝ} {f : ℝ → ℝ}

theorem refines_unit (h : FreePartition B) : Refines B {(0,1)} := by
  intro e he
  exact ⟨(0,1), by simp, (h.proper e he).1, (h.proper e he).2.2⟩

theorem children_unit (h : FreePartition B) : children B (0,1) = B := by
  apply Finset.filter_true_of_mem
  exact fun e he => ⟨(h.proper e he).1, (h.proper e he).2.2⟩

theorem sum_integral_eq (h : FreePartition B) (hf : IntervalIntegrable f volume 0 1) :
    (∑ e ∈ B, ∫ x in e.1..e.2, f x) = ∫ x in (0:ℝ)..1, f x := by
  have hu := (unit_partition (G := 1) (by decide)).free
  simpa only [children_unit h] using
    (refines_unit h).sum_integral hu h (b := (0,1)) (by simp) hf

theorem mass_bounds (X : Fin n → ℝ) (l r : ℝ) :
    0 ≤ sampleMass X l r ∧ sampleMass X l r ≤ 1 := by
  rw [sampleMass_card]
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  norm_cast
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem weight_bounds (h : Valid w B) (hw : 0 < w) (X : Fin n → ℝ) :
    0 ≤ weight X B ∧ weight X B ≤ 1 / w := by
  have hu := (unit_partition (G := 1) (by decide)).free
  have hs := (refines_unit h.1).sum_sampleMass hu h.1 (b := (0,1)) (by simp) X
  rw [children_unit h.1] at hs
  have hh (e : ℝ × ℝ) (he : e ∈ B) : 0 ≤ sampleHeight X e.1 e.2 :=
    div_nonneg (mass_bounds X _ _).1 (hw.le.trans (h.2 _ he))
  constructor
  · exact Finset.sum_nonneg fun e he =>
      mul_nonneg (hh e he) (sub_nonneg.mpr (mass_bounds X _ _).2)
  · calc
      weight X B ≤ ∑ e ∈ B, sampleMass X e.1 e.2 / w := by
        refine Finset.sum_le_sum fun e he => ?_
        exact (mul_le_of_le_one_right (hh e he) (sub_le_self _ (mass_bounds X _ _).1)).trans
          (div_le_div_of_nonneg_left (mass_bounds X _ _).1 hw (h.2 _ he))
      _ ≤ 1 / w := by
        rw [← Finset.sum_div, hs]
        exact div_le_div_of_nonneg_right (mass_bounds X _ _).2 hw.le

theorem height_mass (X : Fin n → ℝ) {l r : ℝ} (hl : l < r) :
    (r-l) * sampleHeight X l r = sampleMass X l r := by
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr hl.ne')

/-- Pythagoras for the empirical fit on a refinement of a single parent. -/
theorem child_gain (hr : Refines C B) (hb : FreePartition B) (hc : FreePartition C)
    {b : ℝ × ℝ} (hm : b ∈ B) (X : Fin n → ℝ) :
    (∑ e ∈ children C b, (e.2-e.1) *
      (sampleHeight X e.1 e.2 - sampleHeight X b.1 b.2)^2) =
    (∑ e ∈ children C b, (e.2-e.1) * sampleHeight X e.1 e.2 ^ 2) -
      (b.2-b.1) * sampleHeight X b.1 b.2 ^ 2 := by
  let v := sampleHeight X b.1 b.2
  calc
    _ = ∑ e ∈ children C b, ((e.2-e.1) * sampleHeight X e.1 e.2 ^ 2 -
          2*v * sampleMass X e.1 e.2 + v^2 * (e.2-e.1)) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← height_mass X (hc.proper e (Finset.mem_filter.mp he).1).2.1]
      dsimp [v]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hr.sum_sampleMass hb hc hm, hr.sum_width hb hc hm, ← height_mass X (hb.proper b hm).2.1]
      dsimp [v]
      ring

theorem risk_refinement (hr : Refines C B) (hb : FreePartition B) (hc : FreePartition C)
    (hf : Continuous f) (X : Fin n → ℝ) :
    ise f X B ≤ 2 * ise f X C + 2 * (energy X C - energy X B) := by
  unfold ise energy
  rw [← hr.sum_children hb hc (fun e => ∫ x in e.1..e.2, (f x - sampleHeight X e.1 e.2)^2),
      ← hr.sum_children hb hc (fun e => (e.2-e.1)*sampleHeight X e.1 e.2 ^ 2),
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b hm => ?_
  rw [← child_gain hr hb hc hm,
    ← hr.sum_integral hb hc hm (F := fun x => (f x - sampleHeight X b.1 b.2)^2) (by apply Continuous.intervalIntegrable; fun_prop),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hl := (hc.proper e (Finset.mem_filter.mp he).1).2.1
  let u := sampleHeight X e.1 e.2
  let v := sampleHeight X b.1 b.2
  calc
    _ ≤ ∫ x in e.1..e.2, 2 * (f x - u)^2 + 2 * (u - v)^2 := by
      apply intervalIntegral.integral_mono_on hl.le
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro x _
      change (f x - v)^2 ≤ _
      nlinarith [sq_nonneg (f x - 2*u + v)]
    _ = _ := by
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
      dsimp [u,v]
      ring

theorem fit_comparison (h : NearMax w δ (lsScore X price) B) (hw : 0 < w)
    (hp : 0 ≤ price) (hn : 0 < n) (hf : Continuous f) (hc : Valid w C)
    (hr : Refines C B) :
    ise f X B ≤ 2 * ise f X C + 2 * ((price / w + δ) / n) := by
  apply (risk_refinement hr h.valid.1 hc.1 hf X).trans
  gcongr
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)), div_eq_mul_one_div price]
  have hb := h.bound C hc
  unfold lsScore at hb
  linarith only [hb, mul_le_mul_of_nonneg_left (weight_bounds hc hw X).2 hp,
    mul_nonneg hp (weight_bounds h.valid hw X).1]

end OracleCount.Penalised
