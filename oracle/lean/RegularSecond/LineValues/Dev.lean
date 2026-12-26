module

public import RegularSecond.Shared.Loss

/-! # The bias of a sum of functions that do not meet

If on every bin one of u, v is constant, then the bias of u+v is the sum of the two biases. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues

variable {u v : ℝ → ℝ} {h a c x : ℝ}

/-- The error of the bin averages. -/
def dev (u : ℝ → ℝ) (h a x : ℝ) : ℝ := u x - avg u h a x

/-- Continuous, and constant near both ends of the line. -/
structure Ev (u : ℝ → ℝ) : Prop where
  cont : Continuous u
  ends : ∃ R, 0 < R ∧ (∀ x ≤ -R, u x = u (-R)) ∧ ∀ x ≥ R, u x = u R

theorem mem_bin (hh : 0 < h) (a x : ℝ) : x ∈ cell h a (bin h a x) := (bin_eq_iff hh).mp rfl

theorem mem_cell_near (hh : 0 < h) {y : ℝ} (hy : y ∈ cell h a (bin h a x)) : |y - x| ≤ h := by
  have h1 := mem_bin hh a x
  rw [cell, mem_Ioc] at hy h1
  rw [abs_le]; constructor <;> linarith [hy.1, hy.2, h1.1, h1.2]

theorem dev_const (hh : 0 < h) (hc : ∀ y ∈ cell h a (bin h a x), u y = c) : dev u h a x = 0 := by
  rw [dev, avg, mass, setIntegral_congr_fun (measurableSet_cell h a _) hc,
    setIntegral_const_cell hh, hc x (mem_bin hh a x)]
  field_simp; ring

theorem cont_cell (hu : Continuous u) (j : ℤ) : IntegrableOn u (cell h a j) :=
  hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem dev_add (hu : Continuous u) (hv : Continuous v) :
    dev (fun x => u x + v x) h a x = dev u h a x + dev v h a x := by
  simp only [dev, avg, mass]
  rw [integral_add (cont_cell hu _) (cont_cell hv _)]; ring

theorem Ev.bound (H : Ev u) : ∃ M, 0 ≤ M ∧ ∀ x, |u x| ≤ M := by
  obtain ⟨R, hR, h1, h2⟩ := H.ends
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    H.cont.continuousOn
  have h0 : ∀ x ∈ Icc (-R) R, |u x| ≤ M := hM
  refine ⟨M, (abs_nonneg _).trans (h0 0 ⟨by linarith, hR.le⟩), fun x => ?_⟩
  rcases le_or_gt x (-R) with h | h
  · rw [h1 x h]; exact h0 _ ⟨le_rfl, by linarith⟩
  rcases le_or_gt R x with h' | h'
  · rw [h2 x h']; exact h0 _ ⟨by linarith, le_rfl⟩
  exact h0 x ⟨h.le, h'.le⟩

theorem measurable_dev (hu : Continuous u) : Measurable (dev u h a) :=
  hu.measurable.sub (measurable_step h a fun j => mass u h a j / h)

theorem dev_le (hh : 0 < h) {M : ℝ} (hM : ∀ x, |u x| ≤ M) (x : ℝ) : |dev u h a x| ≤ 2 * M := by
  have h1 := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := a)
    (bin h a x)).lt_top fun y _ => (Real.norm_eq_abs (u y)).le.trans (hM y)
  rw [volume_cell hh, Real.norm_eq_abs] at h1
  have h2 : |avg u h a x| ≤ M := by
    rw [avg, abs_div, abs_of_pos hh, div_le_iff₀ hh]; exact h1
  exact (abs_sub _ _).trans (by linarith [hM x])

theorem Ev.dev_far (H : Ev u) (hh : 0 < h) : ∃ R, 0 < R ∧ ∀ x, R < |x| → dev u h a x = 0 := by
  obtain ⟨R, hR, h1, h2⟩ := H.ends
  refine ⟨R + h, by positivity, fun x hx => ?_⟩
  rcases lt_abs.mp hx with h' | h'
  · exact dev_const (c := u R) hh fun y hy => h2 y (by
      have := (abs_le.mp (mem_cell_near hh hy)).1; linarith)
  · exact dev_const (c := u (-R)) hh fun y hy => h1 y (by
      have := (abs_le.mp (mem_cell_near hh hy)).2; linarith)

theorem Ev.integrable (H : Ev u) (hh : 0 < h) (a : ℝ) : Integrable fun x => dev u h a x ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := H.bound
  obtain ⟨R, hR, h1⟩ := H.dev_far (a := a) hh
  have hs : Function.support (fun x => dev u h a x ^ 2) ⊆ Icc (-R) R := by
    intro x hx
    by_contra hc
    refine hx ?_
    have : R < |x| := by
      by_contra h2; exact hc (abs_le.mp (not_lt.mp h2))
    simp only [h1 x this]; norm_num
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  refine Measure.integrableOn_of_bounded (M := (2 * M) ^ 2) (by simp)
    ((measurable_dev H.cont).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  gcongr; exact dev_le hh hM x

/-- **Biases add up.** -/
theorem bias_add (hu : Ev u) (hv : Ev v) (hh : 0 < h)
    (hc : ∀ j, (∃ c, ∀ y ∈ cell h a j, u y = c) ∨ ∃ c, ∀ y ∈ cell h a j, v y = c) :
    bias (fun x => u x + v x) h a = bias u h a + bias v h a := by
  change ∫ x, dev (fun x => u x + v x) h a x ^ 2 = (∫ x, dev u h a x ^ 2) + ∫ x, dev v h a x ^ 2
  rw [← integral_add (hu.integrable hh a) (hv.integrable hh a)]
  congr 1; ext x
  rw [dev_add hu.cont hv.cont]
  have : dev u h a x * dev v h a x = 0 := by
    rcases hc (bin h a x) with ⟨c, h1⟩ | ⟨c, h1⟩ <;> rw [dev_const hh h1] <;> ring
  linear_combination 2 * this

theorem bias_le_sq (hv : MemLp v 2 volume) (hh : 0 < h) (a : ℝ) : bias v h a ≤ ∫ x, v x ^ 2 := by
  rw [bias_eq hh hv, sub_le_self_iff]
  exact div_nonneg (tsum_nonneg fun _ => sq_nonneg _) hh.le

/-- Functions that vanish outside a bounded set. -/
theorem Ev.of_supp (hu : Continuous u) {R : ℝ} (h0 : ∀ x, R < |x| → u x = 0) : Ev u := by
  have hR : R < |R| + 1 := by linarith [le_abs_self R]
  have hp : 0 < |R| + 1 := by positivity
  refine ⟨hu, |R| + 1, hp, fun x hx => ?_, fun x hx => ?_⟩
  · rw [h0 x (hR.trans_le (by rw [le_abs]; right; linarith)),
      h0 _ (by rw [abs_neg, abs_of_pos hp]; exact hR)]
  · rw [h0 x (hR.trans_le (hx.le.trans (le_abs_self x))), h0 _ (by rw [abs_of_pos hp]; exact hR)]

theorem Ev.add (hu : Ev u) (hv : Ev v) : Ev fun x => u x + v x := by
  obtain ⟨R, hR, h1, h2⟩ := hu.ends
  obtain ⟨S, hS, k1, k2⟩ := hv.ends
  have a1 := le_max_left R S
  have a2 := le_max_right R S
  refine ⟨hu.cont.add hv.cont, max R S, by positivity, fun x hx => ?_, fun x hx => ?_⟩
  · rw [h1 x (by linarith), k1 x (by linarith), h1 (-max R S) (by linarith),
      k1 (-max R S) (by linarith)]
  · rw [h2 x (by linarith), k2 x (by linarith), h2 (max R S) (by linarith),
      k2 (max R S) (by linarith)]

theorem memLp_of_supp (hu : Continuous u) {R : ℝ} (h0 : ∀ x, R < |x| → u x = 0) :
    MemLp u 2 volume := by
  refine hu.memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R)) fun x hx => ?_)
  by_contra hc
  exact hx (h0 x (by by_contra h2; exact hc (abs_le.mp (not_lt.mp h2))))

/-- The bias of φ', in terms of φ at the edges. -/
theorem bias_deriv {φ : ℝ → ℝ} (hh : 0 < h) (hd : ∀ x, HasDerivAt φ (v x) x) (hv : Continuous v)
    {R : ℝ} (h0 : ∀ x, R < |x| → v x = 0) : bias v h a =
      (∫ x, v x ^ 2) - (∑' k : ℤ, (φ (a + (k + 1) * h) - φ (a + k * h)) ^ 2) / h := by
  rw [bias_eq hh (memLp_of_supp hv h0)]
  congr 3; ext j
  rw [mass, cell, ← intervalIntegral.integral_of_le (by nlinarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hv.intervalIntegrable _ _)]

end OracleCount.RegularSecond.LineValues
