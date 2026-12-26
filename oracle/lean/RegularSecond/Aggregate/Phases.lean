module

public import RegularSecond.Aggregate.FreeGain

/-! # Eight phases on the full line -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

theorem domain : (univ : Set ℝ) ∈ lineDomains := by simp [lineDomains]

variable {n : ℕ}

def edge (m : ℕ) (p : Fin 8) : ℝ := (p.val : ℝ) / 8 / m

def score (m : ℕ) (X : Fin n → ℝ) (p : Fin 8) : ℝ :=
  ∑ a ∈ lineMultipliers, cvWeight (lineKernels domain a n) X *
    ∫ x, (hist (1 / m) (edge m p) X x - linePilot (lineKernels domain a n) X x) ^ 2

theorem score_zero (m : ℕ) (X : Fin n → ℝ) :
    score m X 0 = empiricalLine lineMultipliers (lineKernels domain) n m X := by
  simp [score, edge, empiricalLine, mix, lineCrit]

def profile : Score := fun _ m X => Finset.univ.inf' Finset.univ_nonempty (score m X)

theorem attained (m : ℕ) (X : Fin n → ℝ) :
    (Finset.univ.filter fun p => score m X p = profile n m X).Nonempty := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (score m X)
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, he.symm⟩⟩

def phase (m : ℕ) (X : Fin n → ℝ) : Fin 8 := Finset.min' _ (attained m X)

theorem phase_spec (m : ℕ) (X : Fin n → ℝ) :
    score m X (phase m X) = profile n m X ∧
    ∀ p, score m X p = profile n m X → phase m X ≤ p := by
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ (attained m X))).2,
    fun p hp => Finset.min'_le (Finset.univ.filter fun q => score m X q = profile n m X) p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)⟩

def pick (X : Fin n → ℝ) := chooseCount profile X

private theorem positive : 0 < slopeEnergy (fun _ => 1) := by simp [slopeEnergy]

theorem pick_spec :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, pick X ∈ menu n ∧
      ∀ m ∈ menu n, ∀ p, score (pick X) X (phase (pick X) X) ≤ score m X p ∧
        (score m X p = score (pick X) X (phase (pick X) X) → pick X ≤ m) := by
  filter_upwards [count_spec profile positive] with n h X
  obtain ⟨⟨hm, hw⟩, ht⟩ := h X
  refine ⟨hm, fun m hj p => ?_⟩
  rw [(phase_spec _ _).1]
  have hp : profile n m X ≤ score m X p := Finset.inf'_le _ (Finset.mem_univ p)
  refine ⟨(hw m hj).trans hp, fun he => ht m ⟨hj, fun j hq => ?_⟩⟩
  exact hp.trans (he.le.trans (hw j hq))


def fixedScore (p : Fin 8) : Score := fun _ m X => score m X p

def atPhase (f : ℝ → ℝ) (p : Fin 8) (X : Fin n → ℝ) : ℝ :=
  let m := chooseCount (fixedScore p) X
  loss f (1 / m) (edge m p) X

def selected (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  loss f (1 / pick X) (edge (pick X) (phase (pick X) X)) X

theorem at_zero (f : ℝ → ℝ) (X : Fin n → ℝ) :
    atPhase f 0 X = lossAt f (frozenLinePick domain X) X := by
  have he : fixedScore 0 = empiricalLine lineMultipliers (lineKernels domain) := by
    funext n m X
    exact score_zero m X
  simp [atPhase, he, edge, frozenLinePick, linePick, lossAt]

/-- The global winner is the smallest minimizing count within its phase,
even if different phases or counts have tied scores. -/
theorem within_phase :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      pick X = chooseCount (fixedScore (phase (pick X) X)) X := by
  filter_upwards [pick_spec, eventually_all.mpr (fun p : Fin 8 =>
    count_spec (fixedScore p) positive)] with n h hw X
  let p := phase (pick X) X
  obtain ⟨⟨hm, hu⟩, ht⟩ := hw p X
  have hc := (h X).2 _ hm p
  exact le_antisymm (hc.2 (le_antisymm (hu _ (h X).1) hc.1))
    (ht _ ⟨(h X).1, fun j hj => ((h X).2 j hj p).1⟩)

theorem regret_le_sum (f : ℝ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ,
      selected f X - bestLoss freeGrids f X ∈ Icc 0
        (∑ p : Fin 8, (atPhase f p X - bestLoss freeGrids f X)) := by
  filter_upwards [within_phase, menu_pos, eventually_all.mpr (fun p : Fin 8 =>
    count_spec (fixedScore p) positive)] with n h hp hw X
  have hn (p : Fin 8) : 0 ≤ atPhase f p X - bestLoss freeGrids f X := by
    have hm := hp _ (hw p X).1.1
    apply sub_nonneg.mpr
    exact bestLoss_le f X (G := (1 / (chooseCount (fixedScore p) X : ℝ),
      edge (chooseCount (fixedScore p) X) p)) (show 0 < 1 / (chooseCount (fixedScore p) X : ℝ) by positivity)
  have he : selected f X = atPhase f (phase (pick X) X) X := by
    simp only [selected, atPhase, ← h X]
  rw [he]
  exact ⟨hn _, Finset.single_le_sum (fun p _ => hn p) (Finset.mem_univ _)⟩


/-- No independence between selection and the sample is needed. It remains
to control the seven shifted fixed-phase fits and show measurability. -/
theorem regret_of_fixed {f f' : ℝ → ℝ} (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (hm : LogMoment f (1/4))
    (hmeas : ∀ᶠ n : ℕ in atTop, AEMeasurable (selected f (n := n)) (sampleLaw f n))
    (hshift : ∀ p : Fin 8, p ≠ 0 →
      (∀ᶠ n : ℕ in atTop, Integrable (atPhase f p (n := n)) (sampleLaw f n)) ∧
      Tendsto (fun n => (∫ X, atPhase f p X - bestLoss freeGrids f X ∂sampleLaw f n) /
        lineScale f f' n) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, Integrable (selected f (n := n)) (sampleLaw f n)) ∧
    Tendsto (fun n => (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl, rfl⟩
  let R := fun (p : Fin 8) (n : ℕ) (X : Fin n → ℝ) => atPhase f p X - bestLoss freeGrids f X
  have hall (p : Fin 8) :
      (∀ᶠ n : ℕ in atTop, Integrable (atPhase f p (n := n)) (sampleLaw f n)) ∧
      Tendsto (fun n => (∫ X, R p n X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 0) := by
    by_cases hp : p = 0
    · subst p
      constructor
      · filter_upwards [empirical_line_bound domain hf hs lineMultipliers_nonempty
          (lineKernels_valid domain) one_pos] with n h
        rw [show atPhase f 0 (n := n) = _ from funext (at_zero f)]
        exact h.1
      · simp only [R, at_zero]
        exact frozen_line_family_regret domain hf hs hG hm
    exact hshift p hp
  have ht := tendsto_finsetSum Finset.univ fun p _ => (hall p).2
  simp only [Finset.sum_const_zero] at ht
  have hb : ∀ᶠ n : ℕ in atTop, Integrable (selected f (n := n)) (sampleLaw f n) ∧
      (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) / lineScale f f' n ∈
        Icc 0 (∑ p : Fin 8, (∫ X, R p n X ∂sampleLaw f n) / lineScale f f' n) := by
    filter_upwards [hmeas, regret_le_sum f, eventually_all.mpr (fun p => (hall p).1),
      hf.scale_facts domain 1] with n h1 h2 h3 ⟨_,_,_,_,hg⟩
    have hi := hf.integrable_best domain hG n
    have hr (p) : Integrable (R p n) (sampleLaw f n) := (h3 p).sub hi
    have hu := integrable_finsetSum Finset.univ fun p _ => hr p
    have hl : Integrable (fun X => selected f X - bestLoss freeGrids f X) (sampleLaw f n) := by
      refine hu.mono' (h1.aestronglyMeasurable.sub hi.aestronglyMeasurable) (ae_of_all _ fun X => ?_)
      rw [Real.norm_of_nonneg (h2 X).1]
      exact (h2 X).2
    refine ⟨?_, div_nonneg (integral_nonneg fun X => (h2 X).1) hg.le, ?_⟩
    · simpa only [Pi.add_def, sub_add_cancel] using hl.add hi
    · rw [← Finset.sum_div, ← integral_finsetSum _ fun p _ => hr p]
      exact div_le_div_of_nonneg_right (integral_mono hl hu fun X => (h2 X).2) hg.le
  exact ⟨hb.mono fun _ h => h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (hb.mono fun _ h => h.2.1) (hb.mono fun _ h => h.2.2)⟩

end Phases
end OracleCount.RegularSecond.Aggregate
