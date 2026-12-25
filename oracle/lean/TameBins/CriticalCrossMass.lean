module

public import TameBins.CriticalCutSides
import Mathlib.Tactic

/-!
# The masses near a pole

`mass_ge`: the mass between a pole and a place on its arm is at least `c u ψ(u)`. `other_gap`: the
mass on the other side of the pole, where nothing is known of the density except its shape.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Cross
open TameBins.Sparse.Ends OracleCount Cut

variable {f : ℝ → ℝ} {e : End} {a b c u v w x y p C : ℝ}

theorem far_z (e : End) : far e e.z = 0 := by simp [far]

/-- (a): the mass beyond `u` is larger than `u ψ(u)`, up to a constant. -/
theorem mass_ge (hf : Density f) (h : Live f e) (hL : HasLim f e (p : EReal)) (hρ : e.ρ = -1) :
    ∃ c, 0 < c ∧ ∃ v₀, ∀ w ≥ v₀, c * (w * e.psi f w) ≤ gapOf f (e.pt w) e.z := by
  obtain ⟨-, a, ha, h1, h2⟩ := h
  set s := |p| + 1
  have hs : 0 < s := by positivity
  have hp : (p : EReal) < (s : EReal) := by
    exact_mod_cast (le_abs_self p).trans_lt (lt_add_one _)
  obtain ⟨b, h3, h4⟩ := ((rpow_monotone h1 h2 hL hp).and (eventually_ge_atTop 1)).exists
  refine ⟨((2:ℝ) ^ s)⁻¹, by positivity, b, fun w hw => ?_⟩
  have hw0 : 0 < w := by linarith
  have hw2 : w ≤ 2 * w := by linarith
  have h5 : e.pt (2 * w) ∈ uIcc (e.pt w) e.z := by
    refine mem_far e ?_
    rw [far_pt, far_pt, far_z, hρ, uIcc_of_ge (Real.exp_pos _).le]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (by linarith)⟩
  refine le_trans ?_ (gapOf_mono f h5)
  rw [gapOf_pt hf e hw2]
  have hi : IntervalIntegrable (e.psi f) volume w (2 * w) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hw2).2
      (integrableOn_psi hf.integrable e measurableSet_Ioc)
  have h6 := intervalIntegral.integral_mono_on hw2
    (intervalIntegrable_const (c := ((2:ℝ) ^ s)⁻¹ * e.psi f w)) hi fun u hu => by
      have h7 : w ^ s * e.psi f w ≤ u ^ s * e.psi f u := h3 hw (hw.trans hu.1) hu.1
      have h8 : u ^ s ≤ 2 ^ s * w ^ s := by
        rw [← Real.mul_rpow two_pos.le hw0.le]
        exact Real.rpow_le_rpow (hw0.le.trans hu.1) hu.2 hs.le
      have h9 := mul_le_mul_of_nonneg_right h8 (psi_nonneg hf e u)
      rw [inv_mul_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hw0 s)
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h6
  refine (le_of_eq ?_).trans h6
  ring

/-- `le_gapOf` without a condition at the two ends. -/
theorem le_gapOf' (hf : Density f) (h : ∀ t ∈ uIcc x y, t ≠ x → t ≠ y → C ≤ f t) :
    C * |y - x| ≤ gapOf f x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [gapOf_comm, abs_sub_comm]
    exact this (fun t ht h1 h2 => h t (uIcc_comm x y ▸ ht) h2 h1) (le_of_not_ge hxy)
  rw [gapOf_eq hf, abs_of_nonneg (sub_nonneg.2 hxy)]
  refine le_trans ?_ (le_abs_self _)
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo hxy (intervalIntegrable_const (c := C))
    hf.integrable.intervalIntegrable fun t ht => h t (by
      rw [uIcc_of_le hxy]; exact Ioo_subset_Icc_self ht) ht.1.ne' ht.2.ne
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- On any side of a point the density at distance `t` or more is at most the mean over the distances
below `t`, or bounded. -/
theorem side_bound (hf : Shape f) (hρ : e.ρ = -1) : ∃ a B, 0 ≤ B ∧ ∀ v ≥ a, ∀ y,
    Real.exp (-v) ≤ far e y → far e y ≤ Real.exp (-a) →
      f y ≤ gapOf f e.z (e.pt v) / Real.exp (-v) + B := by
  obtain ⟨a, -, h⟩ := near_end hf e
  have hd := hf.density
  have arm : ∀ {x}, x ∈ e.arm a ↔ 0 < far e x ∧ far e x < Real.exp (-a) := fun {x} =>
    e.mem_arm_zero hρ
  have ha1 : Real.exp (-(a + 1)) < Real.exp (-a) := Real.exp_lt_exp.2 (by linarith)
  have hm : e.pt (a + 1) ∈ e.arm a := mem_image_of_mem _ (lt_add_one a)
  have far1 : ∀ v, far e (e.pt v) = Real.exp (-v) := fun v => by rw [far_pt, hρ, neg_one_mul]
  have hB : 0 ≤ f (e.pt (a + 1)) := hd.nonneg _
  -- the density falls or rises with the distance
  have key : (∀ x ∈ e.arm a, ∀ y ∈ e.arm a, far e x ≤ far e y → f y ≤ f x) ∨
      (∀ x ∈ e.arm a, ∀ y ∈ e.arm a, far e x ≤ far e y → f x ≤ f y) := by
    rcases h with ⟨k, -, h⟩ | h
    · exact .inl fun x hx y hy _ => by rw [h x hx, h y hy]
    unfold far
    rcases h.monotone (e.isOpen_arm a) (e.ordConnected_arm a) with h1 | h1 <;>
      rcases e.dir with h2 | h2 <;> rw [h2]
    · exact .inr fun x hx y hy hxy => h1 hx hy (by linarith)
    · exact .inl fun x hx y hy hxy => h1 hy hx (by linarith)
    · exact .inl fun x hx y hy hxy => h1 hx hy (by linarith)
    · exact .inr fun x hx y hy hxy => h1 hy hx (by linarith)
  refine ⟨a + 1, _, hB, fun v hv y h1 h2 => ?_⟩
  have h0 := Real.exp_pos (-v)
  have hy : y ∈ e.arm a := arm.2 ⟨h0.trans_le h1, h2.trans_lt ha1⟩
  rcases key with h3 | h3
  · refine le_trans ?_ (le_add_of_nonneg_right hB)
    rw [le_div_iff₀ h0]
    have h4 := le_gapOf' (x := e.z) (y := e.pt v) (C := f y) hd fun s hs hs1 hs2 => by
      have h5 := far_mem e hs
      rw [far_z, far1, uIcc_of_le h0.le] at h5
      have h6 : far e s ≠ 0 := fun h => hs1 (far_inj e (by rw [h, far_z]))
      have h7 : 0 < far e s := lt_of_le_of_ne h5.1 (Ne.symm h6)
      exact h3 s (arm.2 ⟨h7, (h5.2.trans (h1.trans h2)).trans_lt ha1⟩) y hy (h5.2.trans h1)
    rwa [← abs_far e, far1, far_z, sub_zero, abs_of_pos h0] at h4
  · refine le_trans (h3 y hy _ hm (by rw [far1]; exact h2)) ?_
    have : 0 ≤ gapOf f e.z (e.pt v) / Real.exp (-v) := div_nonneg gapOf_nonneg h0.le
    linarith

/-- The mass on any side of a point, between the distance `exp (-v)` and a larger one. -/
theorem other_gap (hf : Shape f) (hρ : e.ρ = -1) : ∃ v₀ B, 0 ≤ B ∧ ∀ v ≥ v₀, ∀ y,
    Real.exp (-v) ≤ far e y →
      gapOf f (e.pt v) y ≤ (gapOf f e.z (e.pt v) / Real.exp (-v) + B) * |y - e.pt v| := by
  obtain ⟨a, B, hB, h⟩ := side_bound hf hρ
  refine ⟨a + 1, B + 2 * Real.exp a, by positivity, fun v hv y hy => ?_⟩
  have h0 := Real.exp_pos (-v)
  have h1 : 0 ≤ gapOf f e.z (e.pt v) / Real.exp (-v) := div_nonneg gapOf_nonneg h0.le
  have hy' : Real.exp (e.ρ * v) ≤ far e y := by rwa [hρ, neg_one_mul]
  rcases le_total (far e y) (Real.exp (-a)) with h2 | h2
  · refine (gapOf_le hf.density fun s hs => ?_).trans (mul_le_mul_of_nonneg_right
      (show gapOf f e.z (e.pt v) / Real.exp (-v) + B ≤ _ by linarith [Real.exp_pos a])
      (abs_nonneg _))
    have h3 := far_mem e hs
    rw [far_pt, hρ, neg_one_mul, uIcc_of_le hy] at h3
    exact h v (by linarith) s h3.1 (h3.2.trans h2)
  · refine (gapOf_le_one f _ _).trans ?_
    rw [dist_at hy', hρ, neg_one_mul]
    have h3 : 2 * Real.exp (-v) ≤ Real.exp (-a) := by
      calc 2 * Real.exp (-v) ≤ Real.exp 1 * Real.exp (-v) := by
            gcongr; linarith [Real.add_one_le_exp 1]
        _ = Real.exp (1 + -v) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1:ℝ) = 2 * Real.exp a * (Real.exp (-a) / 2) := by linarith
      _ ≤ _ := by
        gcongr
        · linarith
        · linarith

end TameBins.Profile.Tails.Cross
