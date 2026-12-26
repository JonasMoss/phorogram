module

public import RegularSecond.LineSpline.Step
public import RegularSecond.LineSpline.Spline

/-! # Interpolation at the knots

The spline that agrees with f at the knots is $f-\int_0^x(v-v_\delta)$. Its slope is $v_\delta$ and its
squared error is $O(\delta^3)$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v : ℝ → ℝ} {C T δ h x t : ℝ} {j : ℤ}

/-- The integral of the deviation of v from its cell means. -/
def slack (v : ℝ → ℝ) (δ x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, dev v δ t

theorem int_dev_cell (hδ : 0 < δ) (hv : MemLp v 2 volume) (j : ℤ) : ∫ t in cell δ 0 j, dev v δ t = 0 := by
  simp only [dev]
  rw [integral_sub (memLp_cell hv δ j) (memLp_cell (memLp_avg hδ hv) δ j)]
  simp only [avg]
  rw [setIntegral_step hδ (fun j _ => mass v δ 0 j / δ), setIntegral_const_cell hδ, mass]
  field_simp; ring

theorem slack_sub (hδ : 0 < δ) (hv : MemLp v 2 volume) (a b : ℝ) :
    slack v δ b - slack v δ a = ∫ t in a..b, dev v δ t := by
  have hi := ii_of (dev_memLp hδ hv)
  rw [slack, slack, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]

theorem slack_node (hδ : 0 < δ) (hv : MemLp v 2 volume) (j : ℤ) : slack v δ (j * δ) = 0 := by
  have hs (j : ℤ) : slack v δ ((j + 1 : ℤ) * δ) = slack v δ (j * δ) := by
    rw [← sub_eq_zero, slack_sub hδ hv, intervalIntegral.integral_of_le (by push_cast; nlinarith),
      ← int_dev_cell hδ hv j]
    simp only [cell, zero_add]; push_cast; rfl
  induction j using Int.induction_on with
  | zero => simp [slack]
  | succ i ih => rw [hs, ih]
  | pred i ih =>
    have := hs (-(i:ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

theorem slack_sq (hδ : 0 < δ) (hv : MemLp v 2 volume) (x : ℝ) :
    slack v δ x ^ 2 ≤ δ ^ 2 * avg (fun t => dev v δ t ^ 2) δ 0 x := by
  have hd := dev_memLp hδ hv
  obtain ⟨h1, h2⟩ := mem_bin hδ x
  set j := bin δ 0 x with hj
  rw [zero_add] at h1 h2
  have e1 : δ ^ 2 * avg (fun t => dev v δ t ^ 2) δ 0 x = δ * ∫ t in cell δ 0 j, dev v δ t ^ 2 := by
    rw [avg, mass, ← hj]; field_simp
  have e2 : slack v δ x = ∫ t in Ioc (j * δ) x, dev v δ t := by
    rw [← intervalIntegral.integral_of_le h1.le, ← slack_sub hδ hv, slack_node hδ hv, sub_zero]
  rw [e1, e2]
  have hs : Ioc (j * δ) x ⊆ cell δ 0 j := fun t ht => ⟨by rw [zero_add]; exact ht.1,
    by rw [zero_add]; exact ht.2.trans h2⟩
  refine (sq_setInt_le measure_Ioc_lt_top.ne (hd.restrict _)).trans (mul_le_mul ?_ ?_
    (integral_nonneg fun _ => sq_nonneg _) hδ.le)
  · exact (measureReal_mono hs (volume_cell_ne_top j)).trans_eq (volume_cell hδ j)
  · exact setIntegral_mono_set hd.integrable_sq.integrableOn (.of_forall fun _ => sq_nonneg _)
      hs.eventuallySubset

theorem slack_memLp (hδ : 0 < δ) (hv : MemLp v 2 volume) : MemLp (slack v δ) 2 volume ∧
    ∫ x, slack v δ x ^ 2 ≤ δ ^ 2 * ∫ t, dev v δ t ^ 2 := by
  have hi := (dev_memLp hδ hv).integrable_sq
  have hc : Continuous (slack v δ) :=
    intervalIntegral.continuous_primitive (ii_of (dev_memLp hδ hv)) 0
  have h1 := (integrable_avg (a := 0) hδ hi).const_mul (δ ^ 2)
  have h2 : Integrable fun x => slack v δ x ^ 2 :=
    h1.mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact slack_sq hδ hv x)
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr h2, ?_⟩
  rw [← integral_avg (a := 0) hδ hi, ← integral_const_mul]
  exact integral_mono h2 h1 (slack_sq hδ hv)

/-- **Interpolation.** -/
theorem exists_interp (H : H1 U f v) (M : Mod U v C T) (hU : IsDom U) (hδ : 0 < δ) (hT : δ ≤ T) :
    ∃ g, Spl U δ g ∧ (∀ x, sl δ g x = avg v δ 0 x) ∧ ∫ x, (g x - f x) ^ 2 ≤ 2 * C * δ ^ 3 := by
  obtain ⟨h1, h2⟩ := slack_memLp hδ M.sq
  have M' := M.step hU hδ hT
  have h3 : MemLp (U.indicator (slack v δ)) 2 volume := h1.indicator hU.meas.nullMeasurableSet
  have key : H1 U (fun x => f x - U.indicator (slack v δ) x) fun x => mass v δ 0 (bin δ 0 x) / δ := by
    refine ⟨H.sq.sub h3, M'.sq, fun x hx => by rw [H.off x hx, indicator_of_notMem hx, sub_zero],
      M'.off, fun x hx y hy => ?_⟩
    rw [indicator_of_mem hx, indicator_of_mem hy]
    have e1 := H.ftc x hx y hy
    have e2 := slack_sub hδ M.sq x y
    have e3 : ∫ t in x..y, dev v δ t = (∫ t in x..y, v t) - ∫ t in x..y, mass v δ 0 (bin δ 0 t) / δ :=
      intervalIntegral.integral_sub (ii_of M.sq _ _) (ii_of M'.sq _ _)
    linarith
  obtain ⟨k1, k2⟩ := H1.spl (G := fun j => mass v δ 0 j / δ) key hU hδ
  refine ⟨_, k1, fun x => k2 _, ?_⟩
  calc _ = ∫ x, U.indicator (slack v δ) x ^ 2 := by congr 1; ext x; ring
    _ ≤ ∫ x, slack v δ x ^ 2 := by
      refine integral_mono h3.integrable_sq h1.integrable_sq fun x => ?_
      dsimp only
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]; simp [sq_nonneg]
    _ ≤ δ ^ 2 * (2 * C * δ) := h2.trans (mul_le_mul_of_nonneg_left (M.var hU hδ hT) (by positivity))
    _ = _ := by ring

end OracleCount.RegularSecond.LineSpline
