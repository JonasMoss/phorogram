module

public import RegularSecond.Aggregate.PhaseGain
public import RegularSecond.Aggregate.PhaseFinite

/-! # Hindsight over all positive integer counts and eight phases -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open Anchored

variable {f f' : ℝ → ℝ}

def eightGrids := ⋃ p : Fin 8, phaseGrids (fun m => edge m p)

theorem eight_covers : Covers eightGrids :=
  fun m hm p => mem_iUnion.mpr ⟨p, m, hm, rfl⟩

theorem eight_integrable (hf : LineH1 univ f f') (n : ℕ) :
    Integrable (bestLoss eightGrids f (n := n)) (sampleLaw f n) := by
  have hw := hf.weak domain
  have hc : eightGrids.Countable := by
    refine countable_iUnion fun p => ?_
    refine (countable_range fun m : ℕ => ((1 / (m:ℝ), edge m p) : ℝ × ℝ)).mono ?_
    rintro _ ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  have hp : ∀ G ∈ eightGrids, 0 < G.1 := by
    intro G h
    obtain ⟨p,hp⟩ := mem_iUnion.mp h
    exact phase_subset (fun m => edge m p) hp
  refine (integrable_loss_weak hw (h := 1) (a := edge 1 0) zero_lt_one n).mono'
    (measurable_bestLoss_weak hw hc hp n).aestronglyMeasurable (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (bestLoss_nonneg _ _ _)]
  exact bestLoss_le f X (G := (1, edge 1 0)) (by simpa using eight_covers 1 one_pos 0)

private def excess (f f' : ℝ → ℝ) (p : Fin 8) {n : ℕ} (X : Fin n → ℝ) :=
  max ((bestRisk freeGrids f n - bestLoss (phaseGrids fun m => edge m p) f X) /
    lineScale f f' n - 1) 0

private theorem union_bound {n : ℕ} (hγ : 0 < lineScale f f' n) (X : Fin n → ℝ) :
    (bestRisk freeGrids f n - bestLoss eightGrids f X) / lineScale f f' n ≤
      1 + ∑ p : Fin 8, excess f f' p X := by
  have : Nonempty eightGrids := ⟨⟨_,eight_covers 1 one_pos 0⟩⟩
  rw [div_le_iff₀ hγ, sub_le_comm]
  apply le_ciInf
  rintro ⟨G,hG⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hG
  apply le_trans _ (bestLoss_le f X hp)
  rw [sub_le_comm, ← div_le_iff₀ hγ]
  have hs : excess f f' p X ≤ ∑ q : Fin 8, excess f f' q X :=
    Finset.single_le_sum (fun q _ => show 0 ≤ excess f f' q X from le_max_right _ _)
      (Finset.mem_univ p)
  exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans hs)

/-- The anchored selector already incurs negligible expected regret
against hindsight over eight phases, without a moment assumption. -/
theorem anchor_eight_regret (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    Tendsto (fun n => (∫ X, atPhase f 0 X - bestLoss eightGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl,rfl⟩
  have ha : Tendsto (fun n => (bestRisk freeGrids f n -
      ∫ X, atPhase f 0 X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 1) := by
    simp only [at_zero]
    exact frozen_line_family_gain domain hf hs hG
  have hsum := tendsto_finsetSum Finset.univ fun p _ => phase_upper hf hs (fun m => edge m p)
  have ht := (hsum.const_add 1).sub ha
  simp only [Finset.sum_const_zero, add_zero, sub_self] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · have hpos : 0 < slopeEnergy (fun _ => 1) := by simp [slopeEnergy]
    filter_upwards [menu_pos, count_spec (empiricalLine lineMultipliers (lineKernels domain)) hpos,
      hf.scale_facts domain 1] with n hp hc ⟨_,_,_,_,hg⟩
    refine div_nonneg (integral_nonneg fun X => sub_nonneg.mpr ?_) hg.le
    have hj : 0 < anchor X := hp _ (hc X).1.1
    have h := bestLoss_le f X (G := (1/(anchor X:ℝ),edge (anchor X) 0)) (eight_covers _ hj 0)
    rw [at_zero]
    simpa only [anchor,edge,Fin.val_zero,Nat.cast_zero,zero_div,lossAt] using h
  filter_upwards [fixed_integrable hf 0,hf.scale_facts domain 1] with n hi ⟨_,_,_,_,hg⟩
  have := (hf.weak domain).isProbability_sample n
  have hb := eight_integrable hf n
  have he (p) : Integrable (excess f f' p (n := n)) (sampleLaw f n) :=
    ((((integrable_const _).sub (phase_integrable hf (fun m => edge m p) n)).div_const _).sub
      (integrable_const _)).sup (integrable_const _)
  have hsum' := integrable_finsetSum Finset.univ fun p _ => he p
  have hu := integral_mono (((integrable_const (bestRisk freeGrids f n)).sub hb).div_const
    (lineScale f f' n)) ((integrable_const 1).add hsum') (union_bound hg)
  simp only [Pi.sub_apply,Pi.add_apply] at hu
  erw [integral_div, integral_sub (integrable_const _) hb, integral_const, probReal_univ,
    one_smul, integral_add (integrable_const _) hsum', integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun p _ => he p] at hu
  rw [integral_sub hi hb]
  unfold excess at hu
  rw [le_sub_iff_add_le, add_comm, ← add_div, sub_add_sub_cancel]
  exact hu

end OracleCount.RegularSecond.Aggregate.Phases
