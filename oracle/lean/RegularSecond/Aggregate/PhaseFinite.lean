module

public import RegularSecond.LineFormula.Hindsight

/-! # Upper bound for a deterministic sequence of origins, without a tail assumption -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases

variable {f f' : ℝ → ℝ}

abbrev phaseGrids := LineH1.originGrids

private theorem full_domain : (univ : Set ℝ) ∈ lineDomains := by simp [lineDomains]

theorem phase_subset (a : ℕ → ℝ) : phaseGrids a ⊆ freeGrids := by
  rintro _ ⟨m,hm,rfl⟩
  change 0 < 1 / (m:ℝ)
  positivity

theorem phase_integrable (hf : LineH1 univ f f') (a : ℕ → ℝ) (n : ℕ) :
    Integrable (bestLoss (phaseGrids a) f (n := n)) (sampleLaw f n) := by
  have hw := hf.weak full_domain
  have hc : (phaseGrids a).Countable := by
    refine (countable_range fun m : ℕ => ((1 / (m:ℝ), a m) : ℝ × ℝ)).mono ?_
    rintro _ ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  have hp : ∀ G ∈ phaseGrids a, 0 < G.1 := fun _ h => phase_subset a h
  refine (integrable_loss_weak hw (h := 1) (a := a 1) zero_lt_one n).mono'
    (measurable_bestLoss_weak hw hc hp n).aestronglyMeasurable (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (bestLoss_nonneg _ _ _)]
  exact bestLoss_le f X (G := (1, a 1)) ⟨1, one_pos, by norm_num⟩

/-- The continuous *risk* benchmark costs nothing here. The samplewise
infimum is restricted to one origin for each positive integer count. -/
theorem phase_upper (hf : LineH1 univ f f') (hs : HalfSmooth univ f') (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ => ∫ X, max ((bestRisk freeGrids f n - bestLoss (phaseGrids a) f X) /
      lineScale f f' n - 1) 0 ∂sampleLaw f n) atTop (𝓝 0) := by
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl,rfl⟩
  have hne : (phaseGrids a).Nonempty := ⟨_,1,one_pos,rfl⟩
  have h := hf.upper_mean_subset full_domain hG (phase_subset a) hne (hf.near_menu_at full_domain a)
  rw [Metric.tendsto_nhds]
  intro ε he
  let r := min 1 (ε/2)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [h.eventually (gt_mem_nhds (half_pos he)),
    hf.value_half_up full_domain hG hs hr (min_le_left _ _)] with n hu hv
  have := (hf.weak full_domain).isProbability_sample n
  let Z := fun X : Fin n → ℝ => (bestRisk freeGrids f n - bestLoss (phaseGrids a) f X) /
    lineScale f f' n
  let Φ := lineValue freeGrids f f' n
  have hi : Integrable (fun X => max (Z X - Φ) 0) (sampleLaw f n) :=
    ((((integrable_const _).sub (phase_integrable hf a n)).div_const _).sub
      (integrable_const _)).sup (integrable_const _)
  have hle (X) : max (Z X - 1) 0 ≤ max (Z X - Φ) 0 + r := by
    apply max_le
    · dsimp only [Φ]
      linarith [le_max_left (Z X - lineValue freeGrids f f' n) 0]
    · exact add_nonneg (le_max_right _ _) hr.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_max_right _ _)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (hi.add (integrable_const r)) (.of_forall hle)).trans_lt ?_
  erw [integral_add hi (integrable_const r), integral_const, probReal_univ, one_smul]
  change (∫ X, max (Z X - Φ) 0 ∂sampleLaw f n) < ε / 2 at hu
  linarith only [hu, show r ≤ ε/2 from min_le_right _ _]

end OracleCount.RegularSecond.Aggregate.Phases
