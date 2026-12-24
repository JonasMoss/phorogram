module
public import HaarRisk.Test
public import HaarRisk.Merge
public import AlmostSure.Sequence
import Mathlib.Tactic

/-! On a common typical set near-optimal loss forces high local occupancy.
A fixed partition has exponentially small probability of both. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk AlmostSure
variable {f : ℝ → ℝ} {A d u v s k C r : ℝ}

private theorem many_occupied (hf : H1Density f) {n : ℕ} (X : Fin n → ℝ)
    (hs : 0 < s) (hm : 0 < widthScale n) (hlarge : 4 ≤ k*widthScale n)
    (hprice : ∀ Q, FreePartition Q →
      (C+4*k*s-k*s/4)*widthScale n ≤ n*lossOf f X Q +
        s*(Q.filter fun e => u ≤ e.1 ∧ e.1 < v).card)
    {B : Bins} (hb : FreePartition B) (hgood : widthScale n^2 * lossOf f X B < C+k*s) :
    k*widthScale n ≤ occupied X B u v := by
  have hcont := hf.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hcont
  obtain ⟨Q,hQ,eq,hcnt⟩ := merge_local hcont X hb u v
  have h := hprice Q hQ
  rw [eq,← scale_cube] at h
  have hcnt' : ((Q.filter fun e => u ≤ e.1 ∧ e.1 < v).card : ℝ) ≤
      2*(occupied X B u v : ℝ)+3 := by exact_mod_cast hcnt
  by_contra! hlt
  linarith only [h,mul_le_mul_of_nonneg_left hcnt' hs.le,mul_lt_mul_of_pos_left hlt hs,
    mul_lt_mul_of_pos_right hgood hm,mul_le_mul_of_nonneg_left hlarge hs.le]

theorem typical_sets (hf : H1Density f) (hC : 0 ≤ C) (hd : 0 < d)
    (hfd : ∀ x ∈ Icc u v, d ≤ f x) (hk : 0 < k) (hs : 0 < s)
    (ht : C+k*s+4*(r+1)+1 ≤ occTime d*k)
    (hzero : Sure f fun n X => ∀ B, FreePartition B →
      (C-k*s/4)*widthScale n ≤ n*lossOf f X B)
    (hprice : Sure f fun n X => ∀ B, FreePartition B →
      (C+4*k*s-k*s/4)*widthScale n ≤ n*lossOf f X B +
        s*(B.filter fun e => u ≤ e.1 ∧ e.1 < v).card) :
    GoodSets f r C (k*s) := by
  have hz := (hzero.and hprice).mostly (show 0 < k*s/(10*(C+k*s)) by positivity)
  filter_upwards [hz,rare_occupied hf hd hfd ht,scale_top.eventually (eventually_gt_atTop 0),
    scale_top.eventually (eventually_ge_atTop (4/k))] with n h hn hm hl
  obtain ⟨S,hS,hprob,H⟩ := h
  have := sampleLaw_prob hf n
  rw [measureReal_compl hS,probReal_univ] at hprob
  refine ⟨S,hS,by linarith,?_,?_⟩
  · intro X hx B hb
    have h := (H X hx).1 B hb
    rw [← scale_cube] at h
    apply le_of_mul_le_mul_right _ hm
    linarith
  · intro B hb
    apply hn B hb
    intro X hx
    have hg : widthScale n^2 * lossOf f X B < C+k*s := hx.2
    have hlarge : 4 ≤ k * widthScale n := by simpa [mul_comm] using (div_le_iff₀ hk).mp hl
    exact ⟨many_occupied hf X hs hm hlarge (H X hx.1).2 hb hg,hg.le⟩
end OracleCount.HaarRisk
