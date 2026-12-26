module
public import RegularSecond.Mesh.Value
public import RegularSecond.LineValues.Main

/-! # The fine grid recovers continuous hindsight for compact support

Theorem 4(d) for fixed origin on either unbounded domain and free origin
on the line. The mesh depends on sample size and the width search is unbounded. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Mesh
open LineFormula
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

variable {B : Set (ℝ × ℝ)} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (H : continuousFamily Ω B)
include hΩ hf H

theorem integrable (hn : 0 < n) :
    Integrable (bestLoss (n := n) (menu B n) f) (sampleLaw f n) := by
  have hw := hf.weak hΩ
  obtain ⟨G,hG⟩ := (show (menu B n).Nonempty from nonempty H (by positivity))
  have hp : ∀ F ∈ menu B n, 0 < F.1 := fun _ h => (fits_of_mem H.mem h.1).1
  refine (integrable_loss_weak hw (a := G.2) (hp _ hG) n).mono'
    (measurable_bestLoss_weak hw (countable H) hp n).aestronglyMeasurable (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (bestLoss_nonneg _ _ _)]
  exact bestLoss_le f X hG

variable (hs : HasCompactSupport f)
include hs

/-- Both quantities vanish. The simultaneous rate is in `deterministic`. -/
theorem cost_value :
    Tendsto (fun n => menuCost (menu B n) B f v n) atTop (𝓝 0) ∧
    Tendsto (fun n => lineValue (menu B n) f v n - lineValue B f v n) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := deterministic hΩ hf H hs
  have ht : Tendsto (fun n => C / √(log (lineCount v n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
      (hf.count_tendsto hΩ)))
  refine ⟨squeeze_zero_norm' ?_ ht,squeeze_zero_norm' ?_ ht⟩
  · filter_upwards [h] with n ⟨h1,h2,_⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]
  · filter_upwards [h] with n ⟨_,_,h3⟩
    rwa [Real.norm_eq_abs]

/-- Expected regret against the unrestricted continuous family is o(γₙ). -/
theorem hindsight :
    Tendsto (fun n => ((∫ X, bestLoss (menu B n) f X ∂sampleLaw f n) -
      ∫ X, bestLoss B f X ∂sampleLaw f n) / lineScale f v n) atTop (𝓝 0) := by
  have hm := LineValues.logMoment_of_compact hf.integrable hs (by norm_num : (0:ℝ) ≤ 1/4)
  have ht := (hf.rep_mean hΩ H.mem (represents hΩ hf H hs)).add
    (((formula_line Ω hΩ _ _ hf B H.mem).2.2.2 (.inl hm)).1)
  rw [add_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hf.scale_facts hΩ 1] with n ⟨hn,_,_,_,hp⟩
  have := (hf.weak hΩ).isProbability_sample n
  have hA := integrable hΩ hf H hn
  have hB := hf.integrable_best hΩ H.mem n
  let P := sampleLaw f n
  let s := lineScale f v n
  let u := bestRisk B f n
  let t := lineValue B f v n
  have hi : Integrable (fun X => max (t - (u - bestLoss (menu B n) f X) / s) 0) P :=
    ((integrable_const _).sub (((integrable_const _).sub hA).div_const _)).pos_part
  have hj : Integrable (fun X => |lineGain B f v X - t|) P :=
    ((((integrable_const _).sub hB).div_const _).sub (integrable_const _)).abs
  have hr (X : Fin n → ℝ) : bestLoss B f X ≤ bestLoss (menu B n) f X := by
    have : Nonempty (menu B n) := (show (menu B n).Nonempty from
      nonempty H (by positivity)).to_subtype
    exact le_ciInf fun G : menu B n => bestLoss_le f X G.2.1
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (integral_mono hB hA hr)) hp.le),
    ← integral_sub hA hB,← integral_div,← integral_add hi hj]
  refine integral_mono ((hA.sub hB).div_const _) (hi.add hj) fun X => ?_
  change (bestLoss (menu B n) f X - bestLoss B f X) / s ≤
    max (t - (u - bestLoss (menu B n) f X) / s) 0 + |(u - bestLoss B f X) / s - t|
  refine le_trans ?_ (add_le_add (le_max_left _ _) (le_abs_self _))
  exact le_of_eq (by ring)

end OracleCount.RegularSecond.Mesh
