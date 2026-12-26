module

public import RegularSecond.LineSpline.Dom

/-! # Splines on ℝ or (0,∞) and their inverse inequalities

A spline is a function with a slope that is constant on the cells between knots. The bounds use one
cell at a time, so they do not see the domain. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {s s' e w : ℝ → ℝ} {δ h x y : ℝ} {j : ℤ}

/-- The slope of a spline on cell j. -/
def slo (δ : ℝ) (s : ℝ → ℝ) (j : ℤ) : ℝ := (s ((j + 1) * δ) - s ((j + 1 / 2) * δ)) / (δ / 2)

/-- The slope of a spline. -/
def sl (δ : ℝ) (s : ℝ → ℝ) (x : ℝ) : ℝ := slo δ s (bin δ 0 x)

/-- Square integrable splines with knots at the multiples of δ, zero outside U. -/
def Spl (U : Set ℝ) (δ : ℝ) (s : ℝ → ℝ) : Prop := H1 U s (sl δ s)

theorem node_mem (hδ : 0 < δ) (j : ℤ) : ((j:ℝ) + 1) * δ ∈ cell δ 0 j ∧ ((j:ℝ) + 1 / 2) * δ ∈ cell δ 0 j := by
  simp only [cell, mem_Ioc, zero_add]
  refine ⟨⟨?_, le_rfl⟩, ?_, ?_⟩ <;> nlinarith

/-- A step slope on a cell. -/
theorem H1.step_lin {G : ℤ → ℝ} (H : H1 U s fun x => G (bin δ 0 x)) (hU : IsDom U) (hδ : 0 < δ)
    (hx : x ∈ cell δ 0 j) (hy : y ∈ cell δ 0 j) : s y - s x = (y - x) * G j := by
  rw [H.incell hU hδ hx hy, intervalIntegral.integral_congr_ae (g := fun _ => G j), ← smul_eq_mul,
    ← intervalIntegral.integral_const]
  refine .of_forall fun t ht => ?_
  rw [(bin_eq_iff hδ).mpr]
  rcases le_total x y with h1 | h1
  · rw [uIoc_of_le h1] at ht; exact cell_sub hx hy ht
  · rw [uIoc_of_ge h1] at ht; exact cell_sub hy hx ht

theorem H1.spl {G : ℤ → ℝ} (H : H1 U s fun x => G (bin δ 0 x)) (hU : IsDom U) (hδ : 0 < δ) :
    Spl U δ s ∧ ∀ j, slo δ s j = G j := by
  have e (j : ℤ) : slo δ s j = G j := by
    rw [slo, H.step_lin hU hδ (node_mem hδ j).2 (node_mem hδ j).1]; field_simp; ring
  refine ⟨?_, e⟩
  have : sl δ s = fun x => G (bin δ 0 x) := funext fun x => e _
  rw [Spl, this]; exact H

theorem Spl.lin (H : Spl U δ s) (hU : IsDom U) (hδ : 0 < δ) (hx : x ∈ cell δ 0 j)
    (hy : y ∈ cell δ 0 j) : s y - s x = (y - x) * slo δ s j := H1.step_lin H hU hδ hx hy

theorem sl_sub (s s' : ℝ → ℝ) : sl δ (fun x => s x - s' x) = fun x => sl δ s x - sl δ s' x := by
  ext x; simp only [sl, slo]; ring

theorem sl_add (s s' : ℝ → ℝ) : sl δ (fun x => s x + s' x) = fun x => sl δ s x + sl δ s' x := by
  ext x; simp only [sl, slo]; ring

theorem sl_smul (c : ℝ) (s : ℝ → ℝ) : sl δ (fun x => c * s x) = fun x => c * sl δ s x := by
  ext x; simp only [sl, slo]; ring

theorem Spl.sub (H : Spl U δ s) (H' : Spl U δ s') : Spl U δ fun x => s x - s' x := by
  rw [Spl, sl_sub]; exact H1.sub H H'

theorem Spl.add (H : Spl U δ s) (H' : Spl U δ s') : Spl U δ fun x => s x + s' x := by
  rw [Spl, sl_add]; exact H1.add H H'

theorem Spl.smul (H : Spl U δ s) (c : ℝ) : Spl U δ fun x => c * s x := by
  rw [Spl, sl_smul]; exact H1.smul H c

theorem Spl.zero : Spl U δ fun _ => 0 := by
  have : sl δ (fun _ => 0) = fun _ => 0 := by ext x; simp [sl, slo]
  rw [Spl, this]
  exact ⟨.zero, .zero, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => by simp⟩

theorem Spl.sum {ι : Type*} (S : Finset ι) {β : ι → ℝ → ℝ} (H : ∀ i ∈ S, Spl U δ (β i)) :
    Spl U δ fun x => ∑ i ∈ S, β i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Spl.zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (H a (Finset.mem_insert_self _ _)).add (ih fun i hi => H i (Finset.mem_insert_of_mem hi))

/-- The square integral of a line. -/
theorem line_sq (a c p : ℝ) (hδ : 0 < δ) : ∫ t in Ioc p (p + δ), (a + c * (t - p)) ^ 2 =
    a ^ 2 * δ + a * c * δ ^ 2 + c ^ 2 * δ ^ 3 / 3 := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have hd (t : ℝ) : HasDerivAt (fun t => a ^ 2 * (t - p) + a * c * (t - p) ^ 2 + c ^ 2 * (t - p) ^ 3 / 3)
      ((a + c * (t - p)) ^ 2) t := by
    have h1 := (hasDerivAt_id' t).sub_const p
    have := ((h1.const_mul (a ^ 2)).add ((h1.pow 2).const_mul (a * c))).add
      (((h1.pow 3).const_mul (c ^ 2)).div_const 3)
    refine this.congr_deriv ?_
    push_cast; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t => (a + c * (t - p)) ^ 2).intervalIntegrable _ _)]
  ring

/-- **Inverse inequalities in one cell.** -/
theorem affine_bounds (hδ : 0 < δ) (j : ℤ) {a c : ℝ} (hs : ∀ t ∈ cell δ 0 j, s t = a + c * (t - j * δ)) :
    c ^ 2 * δ ^ 3 ≤ 12 * ∫ t in cell δ 0 j, s t ^ 2 ∧
    ∀ x ∈ cell δ 0 j, s x ^ 2 * δ ≤ 4 * ∫ t in cell δ 0 j, s t ^ 2 := by
  set p := (j:ℝ) * δ
  have e : ∫ t in cell δ 0 j, s t ^ 2 = a ^ 2 * δ + a * c * δ ^ 2 + c ^ 2 * δ ^ 3 / 3 := by
    rw [← line_sq a c p hδ, show cell δ 0 j = Ioc p (p + δ) by simp only [cell, p]; congr 1 <;> ring]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hs t]
    simp only [cell, mem_Ioc, p] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  rw [e]
  refine ⟨?_, fun x hx => ?_⟩
  · nlinarith [mul_nonneg hδ.le (sq_nonneg (2 * a + c * δ))]
  · rw [hs x hx]
    simp only [cell, mem_Ioc] at hx
    set t := x - p
    have h0 : 0 ≤ t := by simp only [t, p]; linarith [hx.1]
    have h1 : t ≤ δ := by simp only [t, p]; linarith [hx.2]
    have h2 : (a + c * t) ^ 2 ≤ 4 * (a ^ 2 + a * (c * δ) + (c * δ) ^ 2 / 3) := by
      obtain ⟨r, hr⟩ : ∃ r, t = r * δ := ⟨t / δ, by field_simp⟩
      have r0 : 0 ≤ r := by rw [hr] at h0; exact nonneg_of_mul_nonneg_left h0 hδ
      have r1 : r ≤ 1 := by rw [hr] at h1; exact le_of_mul_le_mul_right (by linarith) hδ
      rw [hr, show c * (r * δ) = r * (c * δ) by ring]
      set b := c * δ
      nlinarith [sq_nonneg (2 * a + b), sq_nonneg (3 * a + (2 - r) * b), sq_nonneg (a + b),
        mul_nonneg r0 (sub_nonneg.mpr r1), mul_nonneg (mul_nonneg r0 (sub_nonneg.mpr r1)) (sq_nonneg b),
        mul_nonneg r0 (sq_nonneg a), mul_nonneg r0 (sq_nonneg (a + b)),
        mul_nonneg (sub_nonneg.mpr r1) (sq_nonneg a), mul_nonneg (sub_nonneg.mpr r1) (sq_nonneg (2 * a + b))]
    nlinarith

theorem Spl.cell_bounds (H : Spl U δ s) (hU : IsDom U) (hδ : 0 < δ) (j : ℤ) :
    slo δ s j ^ 2 * δ ^ 3 ≤ 12 * ∫ t in cell δ 0 j, s t ^ 2 ∧
    ∀ x ∈ cell δ 0 j, s x ^ 2 * δ ≤ 4 * ∫ t in cell δ 0 j, s t ^ 2 :=
  affine_bounds hδ j (a := s ((j + 1) * δ) - slo δ s j * δ) fun t ht => by
    have := H.lin hU hδ ht (node_mem hδ j).1
    linear_combination -this

variable (H : Spl U δ s) (hU : IsDom U) (hδ : 0 < δ)
include H hU hδ

theorem Spl.sl_sq (x : ℝ) : sl δ s x ^ 2 ≤ 12 / δ ^ 2 * avg (fun t => s t ^ 2) δ 0 x := by
  have := (H.cell_bounds hU hδ (bin δ 0 x)).1
  rw [avg, mass, sl, div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith

/-- The L² inverse inequality. -/
theorem Spl.energy : ∫ x, sl δ s x ^ 2 ≤ 12 / δ ^ 2 * ∫ x, s x ^ 2 := by
  have hi := H1.sq H |>.integrable_sq
  rw [← integral_avg (a := 0) hδ hi, ← integral_const_mul]
  exact integral_mono (H1.slope H).integrable_sq ((integrable_avg hδ hi).const_mul _) (H.sl_sq hU hδ)

omit hU hδ in
theorem Spl.cell_le (j : ℤ) : ∫ t in cell δ 0 j, s t ^ 2 ≤ ∫ t, s t ^ 2 :=
  setIntegral_le_integral (H1.sq H).integrable_sq (.of_forall fun _ => sq_nonneg _)

theorem Spl.sl_sup (x : ℝ) : sl δ s x ^ 2 ≤ 12 / δ ^ 3 * ∫ x, s x ^ 2 := by
  have h1 := (H.cell_bounds hU hδ (bin δ 0 x)).1
  have h2 := H.cell_le (bin δ 0 x)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), sl]
  linarith

theorem Spl.sup (x : ℝ) : s x ^ 2 ≤ 4 / δ * ∫ x, s x ^ 2 := by
  have h1 := (H.cell_bounds hU hδ (bin δ 0 x)).2 x (mem_bin hδ x)
  have h2 := H.cell_le (bin δ 0 x)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Lipschitz bound inside U. -/
theorem Spl.lip (hx : x ∈ U) (hy : y ∈ U) :
    |s y - s x| ≤ √(12 / δ ^ 3 * ∫ x, s x ^ 2) * |y - x| := by
  rw [H1.ftc H x hx y hy, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
    abs_le_sqrt (H.sl_sup hU hδ t)

end OracleCount.RegularSecond.LineSpline
