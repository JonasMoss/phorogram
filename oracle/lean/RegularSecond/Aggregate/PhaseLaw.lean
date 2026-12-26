module

public import RegularSecond.Aggregate.Phases

/-! # Measurability and integrability of the shifted fits -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {n : ℕ} {f f' : ℝ → ℝ}

private theorem pos : 0 < slopeEnergy (fun _ => 1) := by simp [slopeEnergy]

theorem score_measurable (hn : 0 < n) (m : ℕ) (p : Fin 8) :
    Measurable (fun X : Fin n → ℝ => score m X p) := by
  apply shifted_score_meas (edge m p) lineMultipliers (lineKernels domain)
  intro i hi
  obtain ⟨c,hc,h⟩ := lineKernels_valid domain i hi
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  have hd : 0 < gap4 c n := by unfold gap4; positivity
  have ht := (ker_cut P hd (h n hn)).meas P.dom hd
  simpa only [show cut univ (lineKernels domain i n) = lineKernels domain i n by
    ext x y; simp [cut]] using ht

theorem profile_measurable (hn : 0 < n) (m : ℕ) : Measurable (profile n m) := by
  apply measurable_of_Iic
  intro t
  have he : profile n m ⁻¹' Iic t =
      ⋃ p : Fin 8, {X : Fin n → ℝ | score m X p ≤ t} := by
    ext X
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h => ⟨phase m X, (phase_spec m X).1.le.trans h⟩,
      fun ⟨p,h⟩ => (Finset.inf'_le (score m X) (Finset.mem_univ p)).trans h⟩
  rw [he]
  exact MeasurableSet.iUnion fun p => measurableSet_le (score_measurable hn m p) measurable_const

theorem phase_measurable (hn : 0 < n) (m : ℕ) : Measurable (phase (n := n) m) := by
  apply measurable_to_countable'
  intro p
  have he : phase (n := n) m ⁻¹' {p} =
      {X | score m X p = profile n m X} ∩
      ⋂ q : Fin 8, ⋂ (_ : q < p), {X | score m X q = profile n m X}ᶜ := by
    ext X
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff]
    obtain ⟨hw,ht⟩ := phase_spec m X
    constructor
    · rintro rfl
      exact ⟨hw, fun q hq he => (ht q he).not_gt hq⟩
    · rintro ⟨hp,h⟩
      exact le_antisymm (ht p hp) (le_of_not_gt fun hq => h _ hq hw)
  rw [he]
  have hm (q) := measurableSet_eq_fun (score_measurable hn m q) (profile_measurable hn m)
  exact (hm p).inter (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => (hm q).compl)

private theorem menu_integrable (hf : LineH1 univ f f') (hn : 0 < n)
    (hp : ∀ m ∈ menu n, 0 < m)
    (M : (Fin n → ℝ) → ℕ) (P : (Fin n → ℝ) → Fin 8)
    (hm : Measurable M) (hq : Measurable P) (hw : ∀ X, M X ∈ menu n) :
    Integrable (fun X => loss f (1 / M X) (edge (M X) (P X)) X) (sampleLaw f n) := by
  have h := hf.weak domain
  have := h.isProbability_sample n
  have hu : Measurable (fun z : (Fin n → ℝ) × (ℕ × Fin 8) =>
      loss f (1 / (max 1 z.2.1 : ℕ)) (edge z.2.1 z.2.2) z.1) := by
    apply measurable_from_prod_countable_left
    intro j
    exact measurable_loss (a := edge j.1 j.2) (h := 1 / (max 1 j.1 : ℕ)) (by positivity) hf.sq n
  have he (X) : max 1 (M X) = M X := max_eq_right (hp _ (hw X))
  have ht := hu.comp (measurable_id.prodMk (hm.prodMk hq))
  simp only [Function.comp_def,id_eq,he] at ht
  refine Integrable.of_bound ht.aestronglyMeasurable
    ((∫ x, f x ^ 2) + (n:ℝ) ^ (1/3 : ℝ) * log n) (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (loss_nonneg _ _ _ _)]
  have hm0 := hp _ (hw X)
  apply (loss_le_weak (a := edge (M X) (P X)) (h := 1 / M X) h (by positivity) hn X).trans
  simpa using add_le_add_right (hw X).2 (∫ x, f x ^ 2)


theorem fixed_integrable (hf : LineH1 univ f f') (p : Fin 8) :
    ∀ᶠ n : ℕ in atTop, Integrable (atPhase f p (n := n)) (sampleLaw f n) := by
  have hm : ∀ᶠ n : ℕ in atTop, ∀ m, Measurable (fixedScore p n m) :=
    (eventually_gt_atTop 0).mono fun _ hn m => score_measurable hn m p
  filter_upwards [count_meas _ pos hm, count_spec (fixedScore p) pos,
    eventually_gt_atTop 0, menu_pos] with n h hw hn hp
  exact menu_integrable hf hn hp _ (fun _ => p) h measurable_const fun X => (hw X).1.1

theorem selected_integrable (hf : LineH1 univ f f') :
    ∀ᶠ n : ℕ in atTop, Integrable (selected f (n := n)) (sampleLaw f n) := by
  have hm : ∀ᶠ n : ℕ in atTop, ∀ m, Measurable (profile n m) :=
    (eventually_gt_atTop 0).mono fun _ hn => profile_measurable hn
  filter_upwards [count_meas _ pos hm, pick_spec, eventually_gt_atTop 0, menu_pos]
    with n h hw hn hp
  have hu : Measurable (fun z : (Fin n → ℝ) × ℕ => phase z.2 z.1) :=
    measurable_from_prod_countable_left fun m => phase_measurable hn m
  change Measurable (pick (n := n)) at h
  have hh := hu.comp (f := fun X : Fin n → ℝ => (X,pick X)) (measurable_id.prodMk h)
  exact menu_integrable hf hn hp pick (fun X => phase (pick X) X) h hh fun X => (hw X).1

theorem regret_of_shifted (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (hm : LogMoment f (1/4))
    (hshift : ∀ p : Fin 8, p ≠ 0 →
      Tendsto (fun n => (∫ X, atPhase f p X - bestLoss freeGrids f X ∂sampleLaw f n) /
        lineScale f f' n) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) :=
  (regret_of_fixed hf hs hm ((selected_integrable hf).mono fun _ h => h.aemeasurable)
    fun p hp => ⟨fixed_integrable hf p, hshift p hp⟩).2

end Phases
end OracleCount.RegularSecond.Aggregate
