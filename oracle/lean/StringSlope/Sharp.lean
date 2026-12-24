module

public import StringSlope.Consistent
public import SlopeRule.Guard
public import TautString.Exists
import Mathlib.Tactic

/-! # The taut string gives the oracle's constant

`tautSlope X ε k z` is the slope of a taut string of the sample. `taut_slope_consistent`: it is
consistent. `string_sharp`: histograms that are chosen with the guarded slope have the oracle's
constant for every density in H¹[0,1]. `window_ok`: k = n^{1/6}, rounded, satisfies the conditions.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString SharpCount SharpRisk SlopeRule FrequencyRule

variable {f : ℝ → ℝ} {k : ℕ → ℕ} {z r0 : ℝ}

open Classical in
/-- The slope of a taut string of radius ε, or 0 if there is no string. -/
def tautSlope {n : ℕ} (X : Fin n → ℝ) (ε : ℝ) (k : ℕ) (z : ℝ) : ℝ → ℝ :=
  if h : ∃ g, IsStringSlope X ε k z g then h.choose else 0

theorem tautSlope_memLp {n : ℕ} (X : Fin n → ℝ) (ε : ℝ) (k : ℕ) (z : ℝ) :
    MemLp (tautSlope X ε k z) 2 unitVol := by
  unfold tautSlope
  split_ifs with h
  · obtain ⟨S, m, t, w, -, e⟩ := h.choose_spec
    rw [e]; exact stringSlope_memLp X k z m t w
  · exact MemLp.zero

/-- For large n almost every sample has a string. -/
theorem tautSlope_spec (h : H1Density f) (hr0 : 0 < r0) : ∀ᶠ n : ℕ in atTop,
    ∀ᵐ X ∂sampleLaw f n, IsStringSlope X (r0/√n) (k n) z (tautSlope X (r0/√n) (k n) z) := by
  have h1 : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (1/r0), eventually_gt_atTop 0] with n hr hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
  filter_upwards [sample_regular h n] with X hX
  have hε : 1/(n:ℝ) ≤ 2*(r0/√n) := by
    have h2 : 1 ≤ √(n:ℝ)*r0 := by rwa [div_le_iff₀ hr0] at hr
    have h3 : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn0.le
    have h4 : 1/(n:ℝ) ≤ r0/√n := by
      rw [div_le_div_iff₀ hn0 hs, one_mul]
      calc √(n:ℝ) ≤ √n*(√n*r0) := le_mul_of_one_le_right hs.le h2
        _ = r0*n := by rw [← mul_assoc, h3]; ring
    have : 0 ≤ r0/√(n:ℝ) := by positivity
    linarith
  obtain ⟨B, v, hB⟩ := string_exists' hn (reg_injective hX.1) hX.1.mem hε
  obtain ⟨m, t, T, -⟩ := hB.taut hX.1.mem hn (by positivity)
  have hex : ∃ g, IsStringSlope X (r0/√n) (k n) z g := ⟨_, _, m, t, _, T, rfl⟩
  rw [tautSlope, dite_eq_left hex]
  exact hex.choose_spec

theorem taut_slope_consistent (h : H1Density f) (hz : 0 ≤ z) (hr0 : 0 < r0)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop)
    (hk2 : Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < sqDist (tautSlope X (r0/√n) (k n) z) (deriv f)}) atTop (𝓝 0) :=
  string_slope_consistent h hz hr0 hk1 hk2 (tautSlope_spec h hr0) hη

/-- **Histograms from the slope of the taut string have the oracle's constant.** -/
theorem string_sharp {a : ℝ} (ha : 1 ≤ a) (h : H1Density f) (hz : 0 ≤ z) (hr0 : 0 < r0)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop)
    (hk2 : Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      SlopeFit X (dataWidth a X (guard X (tautSlope X (r0/√n) (k n) z)))
        (guard X (tautSlope X (r0/√n) (k n) z)) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (limitRisk f)) :=
  guarded_sharp ha h (s := fun n X => tautSlope X (r0/√n) (k n) z)
    (fun n X => tautSlope_memLp X _ _ _)
    (fun _ hη => taut_slope_consistent h hz hr0 hk1 hk2 hη) hτ hm hB

/-- n^{1/6}, rounded. -/
def sixth (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/6:ℝ) + 1/2⌋₊

theorem window_ok : Tendsto (fun n => (sixth n : ℝ) / Real.log n) atTop atTop ∧
    Tendsto (fun n => (sixth n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0) := by
  have hb : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/6:ℝ)/2 ≤ sixth n ∧ (sixth n : ℝ) ≤ 2*(n:ℝ)^(1/6:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1:ℝ) ≤ (n:ℝ)^(1/6:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have h2 := Nat.lt_floor_add_one ((n:ℝ)^(1/6:ℝ) + 1/2)
    have h3 := Nat.floor_le (show 0 ≤ (n:ℝ)^(1/6:ℝ) + 1/2 by linarith)
    unfold sixth; constructor <;> linarith
  have hlog {p : ℝ} (hp : 0 < p) : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  constructor
  · have h1 : Tendsto (fun n : ℕ => (Real.log n / (n:ℝ)^(1/6:ℝ))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hlog (by norm_num), ?_⟩)
      filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      exact div_pos (Real.log_pos (by linarith)) (by positivity)
    refine tendsto_atTop_mono' _ ?_ (h1.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [hb] with n hn
    have := Real.log_natCast_nonneg n
    rw [inv_div, ← mul_div_assoc]
    gcongr; linarith [hn.1]
  · have h1 := (sqrt_tendsto (hlog (p := 1/3) (by norm_num))).const_mul 4
    rw [mul_zero] at h1
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h1
    filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
    have hl := Real.log_natCast_nonneg n
    have e : √(Real.log n/(n:ℝ)^(1/3:ℝ)) = (n:ℝ)^(1/3:ℝ) * √(Real.log n/n) := by
      have h2 : Real.log n/(n:ℝ)^(1/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 * (Real.log n/n) := by
        have h3 : (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by
          rw [← Real.rpow_add hn0', ← Real.rpow_add hn0']; norm_num
        have h4 : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
        rw [div_eq_iff h4.ne']
        field_simp
        linear_combination (-Real.log n)*h3
      rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h5 : (sixth n : ℝ)^2 ≤ 4*(n:ℝ)^(1/3:ℝ) := by
      calc (sixth n : ℝ)^2 ≤ (2*(n:ℝ)^(1/6:ℝ))^2 := by gcongr; exact hn.2
        _ = 4*((n:ℝ)^(1/6:ℝ)*(n:ℝ)^(1/6:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hn0']; norm_num
    rw [e, ← mul_assoc]
    gcongr

end OracleCount.StringSlope
