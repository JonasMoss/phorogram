module
public import Penalised.BoundaryMany
public import Penalised.BoundaryHeight
public import Penalised.BoundaryTilt
import Mathlib.Tactic

/-! Deterministic insertion for arbitrary input partitions. The energy
released by a common refinement pays for its entire squared displacement. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {w M p δ q : ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {Z : Finset ℝ}
  {v L f U : ℝ → ℝ}

theorem boundary_insert (hw : 0 < w) (hm : 0 ≤ M) (hM : HeightCap X w M)
    (hb : Valid w B) (hs : SeparatedCuts w Z)
    (hl : ∀ z ∈ Z, LocalHeights X w z (v z) (L z)) :
    ∃ D, Valid w D ∧ HasCuts Z D ∧ ∀ p : ℝ, 0 ≤ p →
      lsScore X p B - lsScore X p D + (n:ℝ)/2 * fitDistSq X D B ≤
        12*p*M*Z.card + 30*n*w*(∑ z ∈ Z, L z ^ 2) := by
  obtain ⟨C,hc,hcb,hk,hf⟩ := refine_at_cuts hb hw Z
  obtain ⟨D,hd,ht,_,_,hwt,hen,hdi⟩ := repair_many hw hm hM hc hs hf hl
  refine ⟨D,hd,ht,fun p hp => ?_⟩
  have href : fitDistSq X C B = energy X C - energy X B :=
    refinement_distance hcb hc.1 hb.1 X
  have hdist := fitDistSq_tri hb.1 hc.1 hd.1 X
  rw [href] at hdist
  have hcard : (C.card:ℝ) ≤ B.card + 5*(Z.card:ℝ) := by exact_mod_cast hk
  have hfee : weight X D - weight X B ≤ 12*M*Z.card := by
    linarith [weight_refinement hw hm hM hb hc hcb,mul_le_mul_of_nonneg_left hcard hm]
  unfold lsScore
  have hn : 0 ≤ (n:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hfee hp,mul_le_mul_of_nonneg_left hen hn,
    mul_le_mul_of_nonneg_left hdi hn,mul_le_mul_of_nonneg_left hdist hn]

theorem SeparatedCuts.mem (hs : SeparatedCuts w Z) (hw : 0 < w) {z} (hz : z ∈ Z) :
    z ∈ Icc (0:ℝ) 1 :=
  ⟨hw.le.trans (hs.1 z hz).1, (hs.1 z hz).2.trans (sub_le_self _ hw.le)⟩

theorem boundary_insert_h1 (hf : H1Density f) (hw : 0 < w) (hm : 0 ≤ M)
    (hM : HeightCap X w M) (hb : Valid w B) (hs : SeparatedCuts w Z)
    (hu : ∀ z ∈ Z, BoundaryNoise X f w z (U z)) :
    ∃ D, Valid w D ∧ HasCuts Z D ∧ ∀ p : ℝ, 0 ≤ p →
      w * (lsScore X p B - lsScore X p D + (n:ℝ)/2 * fitDistSq X D B) ≤
        12*p*M*(w*Z.card) + 360*n*w^3*(∑ z ∈ Z, boundaryEnergy f w z) +
        60*n*(∑ z ∈ Z, U z ^ 2) := by
  let L := fun z => √(6*w*boundaryEnergy f w z) + U z / w
  obtain ⟨D,hd,ht,hsco⟩ := boundary_insert (v := f) (L := L) hw hm hM hb hs
    (fun z hz => boundary_heights hf hw (hs.mem hw hz) (hu z hz))
  refine ⟨D,hd,ht,fun p hp => (mul_le_mul_of_nonneg_left (hsco p hp) hw.le).trans ?_⟩
  have hsum := Finset.sum_le_sum (s := Z) fun z hz =>
    boundary_height_sq f n hw (hs.mem hw hz) (U z)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hh := mul_le_mul_of_nonneg_left hsum hw.le
  rw [mul_add,← mul_assoc w (2*n/w),mul_div_cancel₀ _ hw.ne'] at hh
  unfold L
  linarith only [hh]

end OracleCount.Penalised
