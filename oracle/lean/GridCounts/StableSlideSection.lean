module
public import GridCounts.StableSlideReady
import Mathlib.Tactic

/-! # A conditional count of near ties before a cheaper insertion

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep the exterior trace fixed. Transport candidate heights to a later site along rounded slopes, then sum their masses using the overlap bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {W : ℝ → ℝ} {l r D γ η b c h z u : ℝ}

def slideGain (S : Set ℝ) (l r η z : ℝ) :=
  {w : (ℝ → ℝ) × ℝ | ¬ slideFloor S l r η w.1 z w.2}

def slideFactor (D γ u : ℝ) :=
  2*exp 1 * ↑(803*(⌊32*γ/(D^2*u)⌋₊+1) : ℕ)

theorem slide_section (hf : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (hD : 0 < D) (hu : 0 < u) (hh : 0 < h) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hz : z-b ≤ (c-b)/4) (I : Finset ℝ)
    (hsep : ∀ p ∈ I, ∀ q ∈ I, p < q → u ≤ q-p)
    (hs : ∀ p ∈ I, b < p ∧ p < z ∧ z-b ≤ 4*(p-b) ∧ z-p ≤ h ∧
      z-p ≤ D/4 ∧ 16*(γ+η) < D^2*(z-p)) (W : ℝ → ℝ) :
    ∑ p ∈ I, (slideLaw W b c p).real {y | (W,y) ∈ slideReady S l r D γ b c h p} ≤
      slideFactor D γ u * (slideLaw W b c z).real {Y | (W,Y) ∈ slideGain S l r η z} := by
  obtain ⟨J,hJ⟩ := slide_labels hD hh (edgeSlope W b c)
  let F (p : ℝ) (i : ℤ) := {y | (W,y) ∈ slideEvent S l r D γ p (slideBand D i)}
  have hc (p : ℝ) (hp : p ∈ I) :
      (slideLaw W b c p).real {y | (W,y) ∈ slideReady S l r D γ b c h p} ≤
        2*exp 1 * ∑ i ∈ J, (slideLaw W b c z).real (slideLand S l r D γ z W p i) := by
    have he : {y | (W,y) ∈ slideReady S l r D γ b c h p} = ⋃ i ∈ J, F p i := by
      ext y
      simp only [Set.mem_ofPred_eq,slideReady,Set.mem_iUnion,exists_prop,hJ,F]
    rw [he,mul_sum]
    refine (measureReal_biUnion_finset_le J (F p)).trans (sum_le_sum fun i hi => ?_)
    obtain ⟨hbp,hpz,hne,hph,_⟩ := hs p hp
    have hv := (mul_le_mul_of_nonneg_right hph (sq_nonneg _)).trans ((hJ i).mp hi)
    exact slideLaw_move hbp hpz hz hne hv
      ((measurableSet_slideEvent hf _ _ _ hD (measurableSet_slideBand D i)).preimage
        (measurable_prodMk_left (x := W)))
  refine (sum_le_sum hc).trans ?_
  rw [← mul_sum,slideFactor,mul_assoc (2*exp 1)]
  let : IsFiniteMeasure (slideLaw W b c z) := by unfold slideLaw; infer_instance
  exact mul_le_mul_of_nonneg_left (slideLand_mass (W := W) (z := z) hf hl hr hD hu hγ hη I J (slideLaw W b c z) hsep
    (fun p hp => ⟨(hs p hp).2.1,(hs p hp).2.2.2.2⟩)) (by positivity : 0 ≤ 2*exp 1)

end OracleCount.GridCone
