module
public import GridCounts.StableSlideObserved
public import GridCounts.StableSlideSum
public import GridCounts.StableCellCount
public import GridCounts.StableTurnMeas
import Mathlib.Tactic

/-! # A profitable slide forces a visit to its interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A near optimizer avoiding the interval would give the lower bound
for every move on the exterior grid. On a regular partition every
forced interval therefore contributes a distinct occupied cell.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slideHit (T : Set ℝ) (r b c η : ℝ) (w : Path × Path) : Prop :=
  ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear T 0 r η (linePath w) y m →
    ∃ i ≤ m, b < y i ∧ y i < c

variable {T : Set ℝ} {r b c z D η : ℝ} {w : Path × Path}

theorem slideGain_hit (hf : (T ∩ Icc 0 r).Finite) (hbc : b < c) (hz : z ∈ T ∩ Icc 0 r)
    (h : w ∈ slideSample b c z (slideGain (T \ Ioo b c) 0 r η z)) :
    slideHit T r b c η w := by
  intro y m hy
  by_contra hmiss
  have hys : Route (T \ Ioo b c) 0 r y m := by
    refine ⟨hy.1.left,hy.1.right,?_,hy.1.inc⟩
    exact fun i hi => ⟨hy.1.mem i hi,fun he => hmiss ⟨i,hi,he⟩⟩
  have hfloor := hy.slide_floor hf sdiff_subset hys hz
  apply h
  refine hfloor.trace hbc fun v hv => ?_
  exact or_iff_not_imp_left.mpr fun hb => le_of_not_gt fun hc => hv.1.2 ⟨not_le.mp hb,hc⟩

theorem slideHit_card {y : ℕ → ℝ} {m : ℕ} (hy : turnNear T 0 r η (linePath w) y m)
    (hD : 0 < D) (I : Finset ℕ) :
    (I.filter fun i : ℕ => slideHit T r (i*D) (i*D+D) η w).card ≤ (occupiedCells D y m).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨n,hn,h₀,h₁⟩ := (Finset.mem_filter.mp hi).2 hy
  refine Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),Nat.floor_eq_on_Ico i _
    ⟨(le_div_iff₀ hD).mpr h₀.le,(div_lt_iff₀ hD).mpr ?_⟩⟩
  rwa [add_mul,one_mul]

theorem measurableSet_slideHit (hf : (T ∩ Icc 0 r).Finite) (b c η : ℝ) :
    MeasurableSet {w | slideHit T r b c η w} := by
  let skips (y : ℕ → ℝ) (m : ℕ) := ¬ ∃ i ≤ m, b < y i ∧ y i < c
  have he := measurableSet_near_pred (Y := linePath) hf
    (fun _ _ => by unfold linePath; fun_prop) skips η
  refine he.compl.congr ?_
  ext w
  simp only [mem_compl_iff,mem_ofPred_eq]
  constructor
  · intro h y m hy
    exact by_contra fun hn => h ⟨y,m,hy,hn⟩
  · rintro h ⟨y,m,hy,hn⟩
    exact hn (h hy)

end OracleCount.GridCone
