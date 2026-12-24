module

public import Information.SharpLowVar
public import Information.Cells
import Mathlib.Tactic

@[expose] public section

/-! # The cost of a block

A free partition restricted to a block [a,b). `block_fine` compares the exponential moment of its
loss minus the average over the shifted grids of window noise with an explicit deterministic
cost, uniformly over all partitions. The optimal bin has scaled length t₀, and the cost there is
3/2 - φ/3 per bin in units of the density, where φ is the tilt times the density. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open OracleCount.CLT

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n p : ℕ} {B : Bins} {a b : ℝ}

/-- Loss of the partition B in the block, in units of 1/n. Bins inside the block carry noise and
bias. Bins that meet the block without lying inside carry only the bias of the common part. -/
def bias1 (β : ℝ → ℝ → ℝ) (n : ℕ) (B : Bins) (a b : ℝ) : ℝ :=
  ∑ e ∈ B, if max e.1 a < min e.2 b then n*β (max e.1 a) (min e.2 b) else 0

def ins (B : Bins) (a b : ℝ) : Bins := B.filter fun e => a ≤ e.1 ∧ e.2 ≤ b

def bl (μ : Measure ℝ) (β : ℝ → ℝ → ℝ) (n : ℕ) (B : Bins) (a b : ℝ) (w : Batch) : ℝ :=
  qn μ n (ins B a b) w + bias1 β n B a b

theorem ov_vol (e g : ℝ × ℝ) : ov e g = volume.real (Ico e.1 e.2 ∩ Ico g.1 g.2) := by
  rw [Ico_inter_Ico, Real.volume_real_Ico]; exact max_comm _ _

/-- Disjoint bins have total overlap at most the length. -/
theorem ov_sum_le (hb : PartitionOn (fun _ => True) B) {g : ℝ × ℝ} (hg : g.1 ≤ g.2) :
    ∑ e ∈ B, ov e g ≤ g.2-g.1 := by
  simp only [ov_vol]
  rw [← measureReal_biUnion_finset
    (fun e he e' he' hne => (hb.disjoint he he' hne).mono inter_subset_left inter_subset_left)
    (fun e _ => measurableSet_Ico.inter measurableSet_Ico)]
  refine (measureReal_mono (iUnion₂_subset fun e _ => inter_subset_right) (by simp)).trans_eq ?_
  exact Real.volume_real_Ico_of_le hg

theorem ov_sum_eq (hb : PartitionOn (fun _ => True) B) (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∑ e ∈ B, ov e (a,b) = b-a := by
  simp only [ov_vol]
  rw [← measureReal_biUnion_finset
    (fun e he e' he' hne => (hb.disjoint he he' hne).mono inter_subset_left inter_subset_left)
    (fun e _ => measurableSet_Ico.inter measurableSet_Ico), ← iUnion₂_inter, hb.union_eq,
    inter_eq_right.mpr (Ico_subset_Ico ha hb1)]
  exact Real.volume_real_Ico_of_le hab

/-- At most one bin contains a given point in its interior. -/
theorem cross_one (hb : PartitionOn (fun _ => True) B) (c : ℝ) :
    ∑ e ∈ B, (if e.1 < c ∧ c < e.2 then (1:ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : (B.filter fun e => e.1 < c ∧ c < e.2).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e he g hg => ?_
    simp only [Finset.mem_filter] at he hg
    rcases hb.sep e he.1 g hg.1 with h | h | h
    · exact h
    · linarith [he.2.2, hg.2.1]
    · linarith [he.2.1, hg.2.2]
  exact_mod_cast this

/-- Cost of a good bin of nearly the optimal length. -/
theorem good_near {x σ φ δ q v : ℝ} (hσ : 0 ≤ σ) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1/4) (hq : 0 ≤ q)
    (hσ1 : σ ≤ 1/4) (hδ1 : δ ≤ 1/4) (hδ : 0 ≤ δ) (h1 : 1-δ ≤ x) (h2 : x ≤ 1+δ)
    (hv : 1/x*(2/3-4*δ-8*q) ≤ v) :
    x*(3/2+φ/3-(10*σ+φ*(20*δ+30*q))) ≤
      (1-σ) + x^3/2 - σ*x - φ*((1+σ)^2+σ/2) + 2*φ*(1-σ)^2*v := by
  have hx : 0 < x := by linarith
  set y := 2/3-4*δ-8*q
  have hy : y ≤ 1 := by unfold y; linarith
  have e1 : 2*φ*(1-σ)^2*(1/x*y) ≤ 2*φ*(1-σ)^2*v := by gcongr
  have e2 : 2*φ/x*(y-2*σ) ≤ 2*φ*(1-σ)^2*(1/x*y) := by
    have : y-2*σ ≤ (1-σ)^2*y := by
      nlinarith [mul_nonneg hσ (sub_nonneg.mpr hy), mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr hy),
        mul_nonneg hσ (show 0 ≤ 1-σ by linarith), sq_nonneg σ]
    calc _ ≤ 2*φ/x*((1-σ)^2*y) := by gcongr
      _ = _ := by ring
  have e3 : 3/2*x ≤ 1+x^3/2 := by nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)]
  have e4 : 2*φ/x*(y-2*σ) ≥ φ*(1+x/3) + 3*φ*σ - 8*σ*x + σ + σ*x- φ*(20*δ+30*q)*x - σ*x := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hx]
    have hx2 : 9/16 ≤ x^2 := by nlinarith
    have a1 : 4/3 - x - x^2/3 ≥ -(2*δ) := by nlinarith
    have a2 := mul_le_mul_of_nonneg_left a1 hφ
    have a3 := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ φ*(20*δ+30*q) by positivity)
    have a4 : 0 ≤ φ*σ := by positivity
    have a5 : φ*σ ≤ 1/4*σ := by gcongr
    have a6 : 0 ≤ φ*δ := by positivity
    have a7 : 0 ≤ φ*q := by positivity
    have a8 := mul_le_mul_of_nonneg_left hx2 hσ
    have a9 : φ*σ*x ≤ 1/4*σ*x := by gcongr
    have b1 : σ*x ≤ 4/3*(σ*x^2) := by nlinarith [mul_nonneg hσ hx.le]
    unfold y
    nlinarith
  have e5 : (1+σ)^2+σ/2 ≤ 1+3*σ := by nlinarith
  have e6 := mul_le_mul_of_nonneg_left e5 hφ
  have : 0 ≤ σ*x := by positivity
  nlinarith

theorem good_far {x σ φ δ v ε : ℝ} (hσ : 0 ≤ σ) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1/4) (hσ1 : σ ≤ 1/4)
    (hφδ : φ ≤ δ^2) (hδ : 0 ≤ δ) (hx : 1/5 ≤ x) (h : x ≤ 1-δ ∨ 1+δ ≤ x) (hv : 0 ≤ v)
    (hε : 10*σ ≤ ε) :
    x*(3/2+φ/3-ε) ≤ (1-σ) + x^3/2 - σ*x - φ*((1+σ)^2+σ/2) + 2*φ*(1-σ)^2*v := by
  have h0 : 0 ≤ 2*φ*(1-σ)^2*v := by positivity
  have h1 : δ^2 ≤ (x-1)^2 := by rcases h with h | h <;> nlinarith
  have h2 : (x-1)^2*(x+2)/2 = 1+x^3/2-3/2*x := by ring
  have h3 : φ*(1+x/3) ≤ (x-1)^2*(x+2)/2 := by
    calc _ ≤ (x-1)^2*(1+x/2) := by
          gcongr; · exact hφδ.trans h1
          · linarith
      _ = _ := by ring
  have h4 : (1+σ)^2+σ/2 ≤ 1+3*σ := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hφ
  have h6 : φ*σ ≤ 1/4*σ := by gcongr
  have h7 : 10*σ*x ≤ ε*x := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left hx hσ]

theorem good_edge {x σ φ v ε : ℝ} (hσ : 0 ≤ σ) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1/4) (hσ1 : σ ≤ 1/4)
    (hx : 3/4 ≤ x) (hv : 0 ≤ v) (hε : 10*σ ≤ ε) :
    x*(3/2+φ/3-ε) - 3*φ*x ≤ (1-σ) + x^3/2 - σ*x - φ*((1+σ)^2+σ/2) + 2*φ*(1-σ)^2*v := by
  have h0 : 0 ≤ 2*φ*(1-σ)^2*v := by positivity
  have e3 : 3/2*x ≤ 1+x^3/2 := by nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)]
  have h4 : (1+σ)^2+σ/2 ≤ 1+3*σ := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hφ
  have h6 : φ*σ ≤ 1/4*σ := by gcongr
  have h7 : 10*σ*x ≤ ε*x := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left hx hσ, mul_le_mul_of_nonneg_left hx hφ]

theorem cross_cost {x σ φ ε : ℝ} (hx : 0 ≤ x) (hφ1 : φ ≤ 1/4) (hε : 10*σ ≤ ε) (hσ : 0 ≤ σ) :
    x*(3/2+φ/3-ε) - 2 ≤ x^3/2 - σ*x := by
  have h7 : 10*σ*x ≤ ε*x := by gcongr
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith), mul_nonneg hσ hx,
    mul_le_mul_of_nonneg_left hφ1 hx, mul_nonneg hx (sq_nonneg (x-1)), sq_nonneg (x-1)]

end OracleCount.Information
