module
public import WidthPower.Divergence
public import Penalised.EdgeAssemble
import Mathlib.Tactic

/-! Splitting a selected family of bins. Every subfamily may be split on its own, so the net
gains may be weighted by any bounded nonnegative function of the bin. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised
open Penalised.Extreme.Fast Penalised.Extreme.Fast.Bias

variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {a p w Δ W : ℝ}

theorem height_nonneg (hw : 0 < w) (hB : Valid w B) {e : ℝ × ℝ} (he : e ∈ B) :
    0 ≤ sampleHeight X e.1 e.2 :=
  div_nonneg (mass_bounds X _ _).1 (hw.le.trans (hB.2 _ he))

/-- Replace a subfamily S of the bins of B by their children in a refinement C. -/
theorem split_some (hB : Valid w B) (hC : Valid w C) (hr : Refines C B) (S : Bins)
    (hS : S ⊆ B) : ∃ A, Valid w A ∧ ∀ F : ℝ × ℝ → ℝ, (∑ e ∈ A, F e) =
      (∑ e ∈ B, F e) + ∑ b ∈ S, ((∑ e ∈ children C b, F e) - F b) := by
  classical
  let T := S.biUnion (children C)
  have hT {e} (he : e ∈ T) : ∃ b ∈ S, e ∈ C ∧ b.1 ≤ e.1 ∧ e.2 ≤ b.2 := by
    obtain ⟨b,hb,h⟩ := Finset.mem_biUnion.mp he
    exact ⟨b,hb,Finset.mem_filter.mp h⟩
  have hcross : ∀ e ∈ B \ S, ∀ d ∈ T, e.2 ≤ d.1 ∨ d.2 ≤ e.1 := by
    intro e he d hd
    obtain ⟨b,hb,-,h1,h2⟩ := hT hd
    obtain ⟨heB,heS⟩ := Finset.mem_sdiff.mp he
    rcases hB.1.sep e heB b (hS hb) with h|h|h
    · exact absurd (h ▸ hb) heS
    · exact .inl (h.trans h1)
    · exact .inr (h2.trans h)
  have hdis : Disjoint (B \ S) T := by
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    exact (hB.1.proper e (Finset.mem_sdiff.mp he).1).2.1.not_ge ((hcross e he e hf).elim id id)
  have hpd : (S : Set (ℝ × ℝ)).PairwiseDisjoint (children C) := by
    intro b hb d hd hne
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    obtain ⟨hec,h1,h2⟩ := Finset.mem_filter.mp he
    obtain ⟨-,h3,h4⟩ := Finset.mem_filter.mp hf
    have hlt := (hC.1.proper e hec).2.1
    exact Set.disjoint_left.mp (hB.1.disjoint (hS hb) (hS hd) hne)
      (show e.1 ∈ Ico b.1 b.2 from ⟨h1,hlt.trans_le h2⟩) ⟨h3,hlt.trans_le h4⟩
  refine ⟨B \ S ∪ T,⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hB.1.proper e (Finset.mem_sdiff.mp h).1
    · obtain ⟨_,_,h,_⟩ := hT h; exact hC.1.proper e h
  · intro e he d hd
    rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hd with hd|hd
    · exact hB.1.sep e (Finset.mem_sdiff.mp he).1 d (Finset.mem_sdiff.mp hd).1
    · exact .inr (hcross e he d hd)
    · exact .inr (hcross d hd e he).symm
    · obtain ⟨_,_,h,_⟩ := hT he
      obtain ⟨_,_,h',_⟩ := hT hd
      exact hC.1.sep e h d h'
  · intro t ht
    obtain ⟨b,hb,hbt⟩ := hB.1.covers t ht
    by_cases hbS : b ∈ S
    · obtain ⟨e,he,het⟩ := hC.1.covers t ht
      obtain ⟨d,hd,h1,h2⟩ := hr e he
      have : d = b := by
        by_contra hne
        exact Set.disjoint_left.mp (hB.1.disjoint hd hb hne)
          ⟨h1.trans het.1,het.2.trans_le h2⟩ hbt
      subst this
      exact ⟨e,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d,hbS,Finset.mem_filter.mpr ⟨he,h1,h2⟩⟩),het⟩
    · exact ⟨b,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,hbS⟩),hbt⟩
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hB.2 e (Finset.mem_sdiff.mp h).1
    · obtain ⟨_,_,h,_⟩ := hT h; exact hC.2 e h
  · intro F
    rw [Finset.sum_union hdis,Finset.sum_sdiff_eq_sub hS,Finset.sum_biUnion hpd,
      Finset.sum_sub_distrib]
    ring

/-- The gain from splitting b into its children, after an upper bound on the new price. -/
def netGain (a p w : ℝ) (X : Fin n → ℝ) (C : Bins) (b : ℝ × ℝ) :=
  ∑ e ∈ children C b, (e.2-e.1)*(n*dev a (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2) -
    p/w*sampleHeight X e.1 e.2^a)

theorem child_dev (hr : Refines C B) (hb : FreePartition B) (hc : FreePartition C)
    {b : ℝ × ℝ} (hm : b ∈ B) (X : Fin n → ℝ) (a : ℝ) :
    (∑ e ∈ children C b, (e.2-e.1)*dev a (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2)) =
      (∑ e ∈ children C b, (e.2-e.1)*phi a (sampleHeight X e.1 e.2)) -
        (b.2-b.1)*phi a (sampleHeight X b.1 b.2) := by
  have h1 := hr.sum_width hb hc hm
  have h2 := hr.sum_sampleMass hb hc hm X
  have h3 : (∑ e ∈ children C b, (e.2-e.1)*sampleHeight X e.1 e.2) =
      (b.2-b.1)*sampleHeight X b.1 b.2 := by
    rw [height_mass X (hb.proper b hm).2.1,← h2]
    exact Finset.sum_congr rfl fun e he =>
      height_mass X (hc.proper e (Finset.mem_filter.mp he).1).2.1
  have he (e : ℝ × ℝ) : (e.2-e.1)*dev a (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2) =
      (e.2-e.1)*phi a (sampleHeight X e.1 e.2) -
      (e.2-e.1)*(phi a (sampleHeight X b.1 b.2)-
        psi a (sampleHeight X b.1 b.2)*sampleHeight X b.1 b.2) -
      psi a (sampleHeight X b.1 b.2)*((e.2-e.1)*sampleHeight X e.1 e.2) := by
    unfold dev Penalised.Extreme.Fast.Bias.residual; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,h1,h3]
  ring

theorem criterion_sum (a p : ℝ) (X : Fin n → ℝ) (B : Bins) :
    criterion a p X B = ∑ e ∈ B, (n*((e.2-e.1)*phi a (sampleHeight X e.1 e.2)) -
      p*(sampleHeight X e.1 e.2^a*(1-sampleMass X e.1 e.2))) := by
  unfold criterion penalty
  rw [Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]

theorem gain_sum (hp : 0 ≤ p) (hw : 0 < w) (hB : NearMax w Δ (criterion a p X) B)
    (hC : Valid w C) (hr : Refines C B) (S : Bins) (hS : S ⊆ B) :
    ∑ b ∈ S, netGain a p w X C b ≤ Δ := by
  obtain ⟨A,hA,hs⟩ := split_some hB.valid hC hr S hS
  have h := hB.bound A hA
  rw [criterion_sum,criterion_sum,hs] at h
  refine le_trans (Finset.sum_le_sum fun b hb => ?_) (by linarith : _ ≤ Δ)
  have hbB := hS hb
  have hd := child_dev hr hB.valid.1 hC.1 hbB X a
  have hfee : ∑ e ∈ children C b, sampleHeight X e.1 e.2^a*(1-sampleMass X e.1 e.2) ≤
      ∑ e ∈ children C b, (e.2-e.1)/w*sampleHeight X e.1 e.2^a := by
    refine Finset.sum_le_sum fun e he => ?_
    have hec := (Finset.mem_filter.mp he).1
    have h0 : 0 ≤ sampleHeight X e.1 e.2^a := rpow_nonneg (height_nonneg hw hC hec) _
    have h1 : 1 ≤ (e.2-e.1)/w := (one_le_div hw).mpr (hC.2 e hec)
    nlinarith [(mass_bounds X e.1 e.2).1]
  have hb0 : 0 ≤ sampleHeight X b.1 b.2^a*(1-sampleMass X b.1 b.2) :=
    mul_nonneg (rpow_nonneg (height_nonneg hw hB.valid hbB) _)
      (sub_nonneg.mpr (mass_bounds X _ _).2)
  unfold netGain
  have e1 (e : ℝ × ℝ) : (e.2-e.1)*(n*dev a (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2) -
      p/w*sampleHeight X e.1 e.2^a) =
      n*((e.2-e.1)*dev a (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2)) -
      p*((e.2-e.1)/w*sampleHeight X e.1 e.2^a) := by ring
  simp_rw [e1]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,hd]
  nlinarith [mul_le_mul_of_nonneg_left hfee hp,mul_nonneg hp hb0]

/-- Weighted form. The weight may depend on the bin. -/
theorem gain_weighted (hp : 0 ≤ p) (hw : 0 < w) (hB : NearMax w Δ (criterion a p X) B)
    (hC : Valid w C) (hr : Refines C B) (ω : ℝ × ℝ → ℝ) (hW : 0 ≤ W)
    (hω : ∀ b ∈ B, 0 ≤ ω b ∧ ω b ≤ W) :
    ∑ b ∈ B, ω b * netGain a p w X C b ≤ W*Δ := by
  classical
  let S := B.filter (fun b => 0 ≤ netGain a p w X C b)
  calc
    _ ≤ ∑ b ∈ B, W*(if 0 ≤ netGain a p w X C b then netGain a p w X C b else 0) := by
      refine Finset.sum_le_sum fun b hb => ?_
      split_ifs with h
      · exact mul_le_mul_of_nonneg_right (hω b hb).2 h
      · rw [mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hω b hb).1 (not_le.mp h).le
    _ = W*∑ b ∈ S, netGain a p w X C b := by rw [← Finset.mul_sum,Finset.sum_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (gain_sum hp hw hB hC hr S (Finset.filter_subset _ _)) hW

end OracleCount.WidthPower
