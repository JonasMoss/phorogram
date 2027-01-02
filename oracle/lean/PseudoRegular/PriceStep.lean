module

public import PseudoRegular.PathCompare
public import PseudoRegular.ThinStrict
public import PseudoRegular.RunLaw
import Mathlib.Tactic

/-! # The two price comparisons determine the run-price limit -/

open Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk PriceLimit

/-- Compare the excess at unit length scale σ to the excess for the
other charge at length scale σ/q. -/
def PriceStep (r : Bool) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ σ : ℝ in 𝓝[>] 0,
    pathPrice r (σ^3) - sharpC ≤
      (1 + (thinGamma r / thinGamma (!r)) * (q:ℝ)^(5/2:ℝ)) *
        (pathPrice (!r) ((σ/q)^3) - sharpC) + ε * σ^(5/2:ℝ)

private def scaledRate (r : Bool) (σ : ℝ) :=
  (pathPrice r (σ^3) - sharpC) / σ^(5/2:ℝ)

private def stepFactor (r : Bool) (q : ℕ) :=
  thinGamma r / thinGamma (!r) + ((q:ℝ)^(5/2:ℝ))⁻¹

private theorem stepFactor_tendsto (r : Bool) :
    Tendsto (stepFactor r) atTop (𝓝 (thinGamma r / thinGamma (!r))) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/2)).comp
    tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,add_zero] using!
    ht.inv_tendsto_atTop.const_add (thinGamma r / thinGamma (!r))

private theorem scaledRate_eq (r : Bool) {σ : ℝ} (hσ : 0 < σ) :
    scaledRate r σ = (σ^3)^(-(5/6):ℝ) * (pathPrice r (σ^3) - sharpC) := by
  rw [scaledRate,div_eq_inv_mul,rpow_neg (by positivity),← rpow_natCast_mul hσ.le]
  norm_num

private theorem PriceStep.normalized {r : Bool} (h : PriceStep r) {q : ℕ} (hq : 0 < q)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0,
      scaledRate r σ ≤ stepFactor r q * scaledRate (!r) (σ/q) + ε := by
  filter_upwards [h q hq _ he,self_mem_nhdsWithin] with σ hh hs
  have hσ : 0 < σ := hs
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have h1 : 0 < σ ^ (5/2:ℝ) := by positivity
  have h2 : 0 < (q:ℝ) ^ (5/2:ℝ) := by positivity
  rw [scaledRate,scaledRate,div_rpow hσ.le hq'.le,stepFactor]
  refine (div_le_div_of_nonneg_right hh h1.le).trans_eq ?_
  field_simp
  ring

private theorem priceLaw_scaled {p : ℝ} (hp : PriceLaw p) :
    Tendsto (scaledRate false) (𝓝[>] 0) (𝓝 p) := by
  have ht : Tendsto (fun σ : ℝ => σ^3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! ((continuous_id.pow 3).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with σ hs using pow_pos (show 0 < σ from hs) _
  refine (hp.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hs using
    (scaledRate_eq false hs).symm

private theorem run_scaled_limit (h : ∀ r, PriceStep r) {p : ℝ} (hp : PriceLaw p) :
    Tendsto (scaledRate true) (𝓝[>] 0) (𝓝 (thinGamma true / thinGamma false * p)) := by
  have hb := priceLaw_scaled hp
  obtain ⟨hf,hl,_⟩ := thinGamma_strict
  have ht : 0 < thinGamma true := (half_pos hf).trans hl
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · have hh : thinGamma false / thinGamma true * y < p := by
      have hx := (lt_div_iff₀ hf).mp
        (show y < thinGamma true * p / thinGamma false by rwa [div_mul_eq_mul_div] at hy)
      rw [div_mul_eq_mul_div,div_lt_iff₀ ht]
      linarith
    obtain ⟨q,hq,hqy⟩ := ((eventually_gt_atTop 0).and
      (((stepFactor_tendsto false).mul_const y).eventually_lt_const hh)).exists
    have hq' : 0 < (q:ℝ) := by positivity
    have hpos : 0 < stepFactor false q := by
      simp only [stepFactor,Bool.not_false]
      positivity
    have hscale : Tendsto (fun σ : ℝ => σ * q) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0)).mul_const (q:ℝ))
      filter_upwards [self_mem_nhdsWithin] with σ hs using mul_pos (show 0 < σ from hs) hq'
    obtain ⟨z,hz,hz'⟩ := exists_between hqy
    filter_upwards [hscale.eventually ((h false).normalized hq (sub_pos.mpr hz)),
      (hb.comp hscale).eventually_const_lt hz'] with σ h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [Bool.not_false,mul_div_cancel_right₀ _ hq'.ne'] at h1
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [h1,h2]
  obtain ⟨q,hq,hqy⟩ := ((eventually_gt_atTop 0).and
    (((stepFactor_tendsto true).mul_const p).eventually_lt_const hy)).exists
  have hq' : 0 < (q:ℝ) := by positivity
  have hscale : Tendsto (fun σ : ℝ => σ / q) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0)).div_const (q:ℝ))
    filter_upwards [self_mem_nhdsWithin] with σ hs using div_pos (show 0 < σ from hs) hq'
  obtain ⟨z,hz,hz'⟩ := exists_between hqy
  filter_upwards [(h true).normalized hq (sub_pos.mpr hz'),
    ((hb.comp hscale).const_mul (stepFactor true q)).eventually_lt_const hz] with σ h1 h2
  simp only [Function.comp_apply,Bool.not_true] at h1 h2
  linarith only [h1,h2]

/-- The reciprocal comparisons, first for fixed q then as q tends to
infinity, identify the excess run price in terms of the excess bin price. -/
theorem priceStep_limit (h : ∀ r, PriceStep r) {p : ℝ} (hp : PriceLaw p) :
    RunLaw (thinGamma true / thinGamma false * p) := by
  have ht : Tendsto (fun s : ℝ => s ^ (1/3:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hu := (Real.continuous_rpow_const (q := 1/3) (by norm_num)).tendsto (0:ℝ)
      rw [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] at hu
      exact hu.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs using Real.rpow_pos_of_pos
      (show 0 < s from hs) _
  refine ((run_scaled_limit h hp).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  rw [Function.comp_apply,scaledRate_eq true (by positivity),← Real.rpow_mul_natCast hs'.le,
    show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num,Real.rpow_one]
  rfl

end OracleCount.PseudoRegular
