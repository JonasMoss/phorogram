module
public import GridCounts.ConeLattice
public import GridCounts.ConeLocal
public import Count.Grid
public import H1Counts.Density
import Mathlib.Tactic

/-! # Counting occupied bins of a grid path

For oracle/notes/ratio-one-general.md, §§1–3. The two conventions for
including bin endpoints agree off the lattice. On the event that every
positive grid interval has observations the edge count of every fit
equals its number of occupied bins.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def pathBins (x : ℕ → ℝ) (j : ℕ) : Bins :=
  (Finset.range j).image fun i => (x i,x (i+1))

theorem long_miss_meas (n : ℕ) (a h : ℝ) :
    MeasurableSet {z : Fin n → ℝ | ∀ i, z i ∉ latticeSites a h} := by
  have hgrid : MeasurableSet (latticeSites a h) := (countable_range _).measurableSet
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable (fun z : Fin n → ℝ => z i) := measurable_pi_apply i
  exact hm hgrid.compl

theorem long_miss_ae {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] (n : ℕ) (a h : ℝ) :
    ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ i, z i ∉ latticeSites a h := by
  have : NullSingletonClass (densLaw f) := by unfold densLaw; infer_instance
  have hs : (densLaw f) (latticeSites a h) = 0 := (countable_range _).measure_zero _
  have hgrid : ∀ᵐ x ∂densLaw f, x ∉ latticeSites a h :=
    ae_iff.mpr (by simpa using hs)
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae hgrid

variable {n j : ℕ} {a h l u : ℝ} {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {z : Fin n → ℝ}

theorem long_sampleMass (hmiss : ∀ i, z i ∉ latticeSites a h)
    (hl : l ∈ latticeSites a h) (hu : u ∈ latticeSites a h) :
    sampleMass z l u = (countIn (Ioc l u) (draw n z):ℝ) / n := by
  have he (i : Fin n) : l ≤ z i ∧ z i < u ↔ z i ∈ Ioc l u := by
    have h₁ : l ≠ z i := fun h => hmiss i (h ▸ hl)
    have h₂ : z i ≠ u := fun h => hmiss i (h.symm ▸ hu)
    rw [mem_Ioc,le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left h₁,or_iff_left h₂]
  unfold sampleMass countIn draw
  simp only [he,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem BestPath.long_occupied
    (hx : BestPath (latticeSites a h) F x j) (hl : x 0 = 0) (hr : x j = 1) (hn : 0 < n)
    (hmiss : ∀ i, z i ∉ latticeSites a h)
    (hpos : ∀ l ∈ latticeSites a h, ∀ u ∈ latticeSites a h, 0 ≤ l → u ≤ 1 → l < u →
      0 < countIn (Ioc l u) (draw n z)) :
    occupied z (pathBins x j) = j := by
  have hp (e : ℝ × ℝ) (he : e ∈ pathBins x j) : 0 < sampleMass z e.1 e.2 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hi' := Finset.mem_range.mp hi
    have h₁ := hx.mem i hi'.le
    have h₂ := hx.mem (i+1) hi'
    have h₃ : 0 ≤ x i := hl.ge.trans (hx.ordered (Nat.zero_le _) hi'.le)
    have h₄ : x (i+1) ≤ 1 := (hx.ordered hi' le_rfl).trans hr.le
    rw [long_sampleMass hmiss h₁ h₂]
    exact div_pos (Nat.cast_pos.mpr (hpos _ h₁ _ h₂ h₃ h₄ (hx.inc i hi'))) (Nat.cast_pos.mpr hn)
  rw [occupied,Finset.filter_eq_self.mpr hp,pathBins,Finset.card_image_of_injOn,Finset.card_range]
  intro i hi k hk he
  have hm : StrictMonoOn x (Iic j) := fun _ _ _ hj hij => hx.mono hij hj
  exact hm.injOn (Finset.mem_range.mp hi).le (Finset.mem_range.mp hk).le (congrArg Prod.fst he)

end OracleCount.GridCone
