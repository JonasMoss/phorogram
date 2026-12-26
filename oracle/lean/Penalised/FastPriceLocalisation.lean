module
public import Penalised.FastScore
import Mathlib.Tactic

/-! Localisation via a slowly diverging comparison offset. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real Filter Topology MeasureTheory

theorem weight_compare {n : ℕ} {X : Fin n → ℝ} {D E : Bins} {w α p q : ℝ}
    (hD : NearMax w 1 (criterion α p X) D) (hE : NearMax w 1 (criterion α q X) E) :
    (q-p) * (penalty α X E - penalty α X D) ≤ 2 := by
  have a := hD.bound E hE.valid
  have b := hE.bound D hD.valid
  unfold criterion at a b
  linarith

theorem mean_weight_compare {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {D E : (Fin n → ℝ) → Bins} {w α p q d : ℝ}
    (hd : 0 < d) (hp : p + 1 ≤ q)
    (hD : ∀ᵐ X ∂μ, NearMax w 1 (criterion α p X) (D X))
    (hE : ∀ᵐ X ∂μ, NearMax w 1 (criterion α q X) (E X))
    (iD : Integrable (fun X => penalty α X (D X)) μ)
    (iE : Integrable (fun X => penalty α X (E X)) μ) :
    (∫ X, penalty α X (E X) ∂μ) / d ≤ (∫ X, penalty α X (D X) ∂μ) / d + 2/d := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  have h := integral_mono_ae iE (iD.add (integrable_const (2 : ℝ))) (by
    filter_upwards [hD,hE] with X a b
    change penalty α X (E X) ≤ penalty α X (D X) + 2
    nlinarith [weight_compare a b])
  simp only [Pi.add_apply] at h
  rw [integral_add iD (integrable_const (2 : ℝ))] at h
  simpa using h

/-- W is expected penalty divided by the count scale, e is the comparison
allowance, and floor is a lower cutoff on the rare probability. -/
theorem offset_localisation {W e floor x : ℕ → ℝ} {A T : ℝ}
    (ha : 0 < A) (hw : Tendsto W atTop (𝓝 T)) (he : Tendsto e atTop (𝓝 0))
    (hf : Tendsto floor atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < floor n)
    (probe : ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ᶠ n in atTop, floor n ≤ r n) →
      ∀ᶠ n in atTop, x n + 1 ≤ -2 * log (r n) → T + A * r n ≤ W n + e n) :
    Tendsto x atTop atTop := by
  let u := fun n => |W n + e n - T|
  let r := fun n => floor n + √(u n)
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using ((hw.add he).sub_const T).abs
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using hf.add hu.sqrt
  have hle : ∀ᶠ n in atTop, floor n ≤ r n :=
    .of_forall fun n => le_add_of_nonneg_right (sqrt_nonneg _)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hp, hle, probe r hr hle, hr.eventually (gt_mem_nhds ha),
    hr.eventually (gt_mem_nhds (exp_pos (-(b+1)/2)))] with n hn hl hq hsmall hexp
  have hpos := hn.trans_le hl
  by_contra! hx
  have hlog := (log_lt_iff_lt_exp hpos).mpr hexp
  have h := hq (by linarith)
  have hb : A * r n ≤ u n := (show A * r n ≤ W n + e n - T by linarith).trans (le_abs_self _)
  have hc : √(u n) ≤ r n := le_add_of_nonneg_left hn.le
  have hs : u n ≤ r n ^ 2 := by
    rw [← sq_sqrt (show 0 ≤ u n from abs_nonneg _)]
    exact pow_le_pow_left₀ (sqrt_nonneg _) hc 2
  nlinarith

end OracleCount.Penalised.Extreme.Fast
