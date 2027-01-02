module

public import PseudoRegular.Rational
public import GeneralPilot.Rule
import Mathlib.Tactic

/-! Countable reduction and measurable fitting under a run cap.
The selector follows BudgetPilot.Rule. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

variable {n K : ℕ} {g : (Fin n → ℝ) → ℝ → ℝ} {τ : ℝ} {f : ℝ → ℝ}

theorem run_lt (hf : Continuous f) (hK : 0 < K) (X : Fin n → ℝ) {y : ℝ} :
    runLoss f X K < y ↔ ∃ P ∈ rationalBins,
      (FreePartition P ∧ runs P ≤ K) ∧ histLoss f X P < y := by
  have := feasible hK
  constructor
  · intro h
    obtain ⟨⟨P,hP,hk⟩,hp⟩ := exists_lt_of_ciInf_lt h
    obtain ⟨D,hd,hD,hr,hv⟩ := rational_approx hP hf X hp
    exact ⟨D,hd,⟨hD,hr.trans hk⟩,hv⟩
  · rintro ⟨P,_,⟨hP,hk⟩,hp⟩
    exact (runLoss_le f X hP hk).trans_lt hp

theorem runLoss_eq_rational (hf : Continuous f) (hK : 0 < K) (X : Fin n → ℝ) :
    runLoss f X K =
      ⨅ P : {P : Bins // P ∈ rationalBins ∧ FreePartition P ∧ runs P ≤ K}, histLoss f X P := by
  have h := (run_lt hf hK X).mp (lt_add_one (runLoss f X K))
  obtain ⟨B,hb,hk,_⟩ := h
  have : Nonempty {P : Bins // P ∈ rationalBins ∧ FreePartition P ∧ runs P ≤ K} :=
    ⟨⟨B,hb,hk⟩⟩
  apply le_antisymm (le_ciInf fun P => runLoss_le _ _ P.2.2.1 P.2.2.2)
  by_contra! hlt
  obtain ⟨P,hp,hk',hv⟩ := (run_lt hf hK X).mp hlt
  exact hv.not_ge (ciInf_le (f := fun D : {D : Bins // D ∈ rationalBins ∧ FreePartition D ∧
    runs D ≤ K} => histLoss f X D.1) ⟨0,forall_mem_range.mpr fun D =>
      histLoss_nonneg f X D.1⟩ ⟨P,hp,hk'⟩)

theorem priced_lt (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) (X : Fin n → ℝ) {y : ℝ} :
    runPricedLoss f t X < y ↔ ∃ P ∈ rationalBins, FreePartition P ∧
      n * histLoss f X P + t * runs P < y := by
  obtain ⟨B,hB,_⟩ := feasible (K := 1) one_pos
  have : Nonempty {P : Bins // FreePartition P} := ⟨⟨B,hB⟩⟩
  constructor
  · intro h
    obtain ⟨⟨P,hP⟩,hp⟩ := exists_lt_of_ciInf_lt h
    change (n:ℝ) * histLoss f X P + t * runs P < y at hp
    have hc : Continuous (fun z : ℝ => (n:ℝ)*z + t * runs P) := by fun_prop
    have he : ∀ᶠ z in 𝓝[>] (histLoss f X P), histLoss f X P < z := self_mem_nhdsWithin
    have he' : ∀ᶠ z in 𝓝 (histLoss f X P), (n:ℝ)*z + t * runs P < y :=
      (hc.tendsto _).eventually_lt_const hp
    obtain ⟨v,hv,hv'⟩ := (he.and (he'.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨D,hd,hD,hr,hval⟩ := rational_approx hP hf X hv
    refine ⟨D,hd,hD,lt_of_le_of_lt ?_ hv'⟩
    change (n:ℝ) * histLoss f X D + t * runs D ≤ n * v + t * runs P
    gcongr
  · rintro ⟨P,_,hP,hp⟩
    exact lt_of_le_of_lt (ciInf_le (f := fun D : {D : Bins // FreePartition D} =>
      n * histLoss f X D.1 + t * runs D.1) ⟨0,forall_mem_range.mpr fun D =>
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (histLoss_nonneg _ _ _))
          (by positivity)⟩ ⟨P,hP⟩) hp

structure Near (p : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (K : ℕ) (τ : ℝ) : Prop where
  free : FreePartition B
  cap : runs B ≤ K
  fit : histLoss p X B ≤ runLoss p X K + τ

theorem measurable_pilot_runs (hK : 0 < K) (hg : Measurable (Function.uncurry g))
    (hc : ∀ X, Continuous (g X)) :
    Measurable fun X => runLoss (g X) X K := by
  refine measurable_of_Iio fun y => ?_
  have h : (fun X => runLoss (g X) X K) ⁻¹' Iio y =
      ⋃ B ∈ rationalBins,
        {X | (FreePartition B ∧ runs B ≤ K) ∧ histLoss (g X) X B < y} := by
    ext X
    simp only [mem_preimage, mem_Iio, run_lt (hc X) hK,
      mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [h]
  refine MeasurableSet.biUnion (rationalBins_countable) fun B _ => ?_
  by_cases hB : FreePartition B ∧ runs B ≤ K
  · simp only [hB, and_self, true_and]
    exact measurableSet_lt (GeneralPilot.measurable_histLoss hg B) measurable_const
  · simp only [hB, false_and]
    exact MeasurableSet.empty

/-- Select the first sufficiently good admissible partition in a fixed
enumeration. No selector for a minimizer over real knots is required. -/
theorem exists_fit (hK : 0 < K) (hg : Measurable (Function.uncurry g))
    (hc : ∀ X, Continuous (g X)) (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ ∀ X, Near (g X) X (B X) K τ := by
  classical
  let S := {B ∈ rationalBins | FreePartition B ∧ runs B ≤ K}
  have hS : S.Countable := (rationalBins_countable).mono fun _ h => h.1
  have h (X : Fin n → ℝ) : ∃ B ∈ S, histLoss (g X) X B < runLoss (g X) X K + τ := by
    obtain ⟨B,hB,hcap,hlt⟩ := (run_lt (hc X) hK X).mp (lt_add_of_pos_right _ hτ)
    exact ⟨B, ⟨hB,hcap⟩, hlt⟩
  have hne : S.Nonempty := by
    obtain ⟨B,hB,_⟩ := h 0
    exact ⟨B,hB⟩
  have : Nonempty S := hne.to_subtype
  have : Countable S := hS.to_subtype
  obtain ⟨u,hu⟩ := exists_surjective_nat S
  have hex (X : Fin n → ℝ) : ∃ k, histLoss (g X) X (u k).val < runLoss (g X) X K + τ := by
    obtain ⟨B,hB,hlt⟩ := h X
    obtain ⟨k,hk⟩ := hu ⟨B,hB⟩
    exact ⟨k, by rw [hk]; exact hlt⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    measurableSet_lt (GeneralPilot.measurable_histLoss hg _)
      ((measurable_pilot_runs hK hg hc).add_const τ)
  let B := fun X => (u (Nat.find (hex X))).val
  refine ⟨B, ⟨hS.mono ?_, fun b => ?_⟩, fun X => ?_⟩
  · rintro _ ⟨X,rfl⟩
    exact (u (Nat.find (hex X))).property
  · exact hN (MeasurableSet.of_discrete (s := {k | (u k).val = b}))
  · exact ⟨(u (Nat.find (hex X))).property.2.1, (u (Nat.find (hex X))).property.2.2, (Nat.find_spec (hex X)).le⟩

theorem measurable_runLoss (hf : Continuous f) (hK : 0 < K) :
    Measurable fun X : Fin n → ℝ => runLoss f X K :=
  measurable_pilot_runs (g := fun _ => f) hK (hf.measurable.comp measurable_snd) (fun _ => hf)


theorem measurable_runPricedLoss (hg : Measurable (Function.uncurry g))
    (hc : ∀ X, Continuous (g X)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun X => runPricedLoss (g X) t X := by
  refine measurable_of_Iio fun y => ?_
  have h : (fun X => runPricedLoss (g X) t X) ⁻¹' Iio y =
      ⋃ B ∈ rationalBins,
        {X | FreePartition B ∧ n * histLoss (g X) X B + t * runs B < y} := by
    ext X
    simp only [mem_preimage, mem_Iio, priced_lt (hc X) ht,
      mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [h]
  refine MeasurableSet.biUnion rationalBins_countable fun B _ => ?_
  by_cases hB : FreePartition B
  · simp only [hB, true_and]
    exact measurableSet_lt ((measurable_const.mul
      (GeneralPilot.measurable_histLoss hg B)).add_const _) measurable_const
  · simp [hB]

end OracleCount.PseudoRegular
