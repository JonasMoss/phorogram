module

public import TameBins.SparseStepCount
public import TameBins.FiniteSample
public import TameBins.GreedyNumbers
import Mathlib.Tactic

/-!
# One good sample

The laws of the regions add up. If few bins meet the rest, the number and the shares of the bins of
all best histograms are close to the limits.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Step
open OracleCount (Bins LineFit sampleMass occupied sizeCount meets)

variable {n N : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ} {D : Set ℝ} {q a : ℕ → ℝ}
  {b : Fin N → ℕ → ℝ} {Y : Fin N → ℝ} {γ ε ε₀ M T O F : ℝ} {K : ℕ}

/-- The laws of the parts give the law of the whole. -/
theorem sum_parts (hq : Summable q) (ha : ∀ k, K ≤ k → a k = 0) (hb : ∀ i k, K ≤ k → b i k = 0)
    (h1 : ∑ k ∈ Finset.range K, |a k - ∑ i, b i k| ≤ M)
    (h2 : ∀ i, ∑' k, |b i k - γ * q k * Y i| ≤ ε * Y i) :
    (Summable fun k => |a k - γ * q k * ∑ i, Y i|) ∧
      ∑' k, |a k - γ * q k * ∑ i, Y i| ≤ M + ε * ∑ i, Y i := by
  have hfin {c : ℕ → ℝ} (hc : ∀ k, K ≤ k → c k = 0) : Summable c :=
    summable_of_ne_finset_zero (s := Finset.range K) fun k hk =>
      hc k (not_lt.1 fun h => hk (Finset.mem_range.2 h))
  have hq' (y : ℝ) : Summable fun k => γ * q k * y := (hq.mul_left γ).mul_right y
  have s1 (i) : Summable fun k => |b i k - γ * q k * Y i| := ((hfin (hb i)).sub (hq' _)).abs
  have h0 : ∀ k, K ≤ k → |a k - ∑ i, b i k| = 0 := fun k hk => by
    simp [ha k hk, fun i => hb i k hk]
  have s2 : Summable fun k => |a k - γ * q k * ∑ i, Y i| := ((hfin ha).sub (hq' _)).abs
  have s3 : Summable fun k => ∑ i, |b i k - γ * q k * Y i| := summable_sum fun i _ => s1 i
  refine ⟨s2, ?_⟩
  calc _ ≤ ∑' k, (|a k - ∑ i, b i k| + ∑ i, |b i k - γ * q k * Y i|) := by
        refine s2.tsum_le_tsum (fun k => ?_) ((hfin h0).add s3)
        have e : a k - γ * q k * ∑ i, Y i =
            (a k - ∑ i, b i k) + ∑ i, (b i k - γ * q k * Y i) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]; ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ = ∑ k ∈ Finset.range K, |a k - ∑ i, b i k| + ∑ i, ∑' k, |b i k - γ * q k * Y i| := by
        rw [(hfin h0).tsum_add s3, Summable.tsum_finsetSum fun i _ => s1 i,
          tsum_eq_sum (s := Finset.range K) fun k hk =>
            h0 k (not_lt.1 fun h => hk (Finset.mem_range.2 h))]
    _ ≤ _ := by
        rw [Finset.mul_sum]
        exact add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)

theorem gamma_bounds : 4 / 5 ≤ √(Real.exp 1) / 2 ∧ √(Real.exp 1) / 2 ≤ 1 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : (8 / 5 : ℝ) ≤ √(Real.exp 1) := Real.le_sqrt_of_sq_le (by linarith)
  have h4 : √(Real.exp 1) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  constructor <;> linarith

/-- From the counts to the number and the shares. `T` is the expected number of observations in the
regions, and `F` is `n` times the far mass. -/
theorem shares (hq : HasSum q 1) (hq0 : ∀ k, 0 ≤ q k) (hγ : 4 / 5 ≤ γ ∧ γ ≤ 1) (hT : 0 < T)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hε0 : 12 * ε ≤ ε₀) (hO : 0 < O)
    (hs : HasSum (fun k => a k / O) 1) (h : Summable fun k => |a k - γ * q k * T|)
    (h' : ∑' k, |a k - γ * q k * T| ≤ 3 * ε * T) (hF : |F / T - 1| ≤ ε) :
    |O / F - γ| ≤ ε₀ ∧ ∑' k, |a k / O - q k| ≤ ε₀ := by
  have ha : HasSum a O := by
    have h1 := hs.mul_left O
    simp only [mul_div_cancel₀ _ hO.ne', mul_one] at h1
    exact h1
  have hg : HasSum (fun k => γ * q k * T) (γ * T) := by
    simpa using (hq.mul_left γ).mul_right T
  have h1 : |O - γ * T| ≤ 3 * ε * T := by
    rw [← (ha.sub hg).tsum_eq]
    have h2 := norm_tsum_le_tsum_norm (f := fun k => a k - γ * q k * T) h
    exact h2.trans h'
  have h2 := abs_le.1 h1
  have hεT : ε * T ≤ 1 / 10 * T := mul_le_mul_of_nonneg_right hε1 hT.le
  have hγT : 4 / 5 * T ≤ γ * T := mul_le_mul_of_nonneg_right hγ.1 hT.le
  have hOT : T / 2 ≤ O := by linarith [h2.1]
  constructor
  · have h3 : |F - T| ≤ ε * T := by
      have e : F - T = (F / T - 1) * T := by field_simp
      rw [e, abs_mul, abs_of_pos hT]
      exact mul_le_mul_of_nonneg_right hF hT.le
    have hF0 : 9 / 10 * T ≤ F := by linarith [(abs_le.1 h3).1]
    have hFp : 0 < F := by linarith
    have e : O / F - γ = ((O - γ * T) + γ * (T - F)) / F := by field_simp; ring
    rw [e, abs_div, abs_of_pos hFp, div_le_iff₀ hFp]
    have h4 : |γ * (T - F)| ≤ ε * T := by
      rw [abs_mul, abs_of_nonneg (by linarith [hγ.1]), abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) hγ.2).trans h3
    calc _ ≤ 3 * ε * T + ε * T := (abs_add_le _ _).trans (add_le_add h1 h4)
      _ ≤ 12 * ε * F := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hε0 hFp.le
  · have s1 : Summable fun k => |a k / O - q k| := (hs.summable.sub hq.summable).abs
    have hb (k) : |a k / O - q k| ≤ O⁻¹ * (|a k - γ * q k * T| + q k * (3 * ε * T)) := by
      have e : a k / O - q k = O⁻¹ * ((a k - γ * q k * T) + q k * (γ * T - O)) := by
        field_simp; ring
      rw [e, abs_mul, abs_of_pos (inv_pos.2 hO)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        (inv_pos.2 hO).le
      rw [abs_mul, abs_of_nonneg (hq0 k), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h1 (hq0 k)
    have s2 := hq.mul_right (3 * ε * T)
    refine (s1.tsum_le_tsum hb ((h.add s2.summable).mul_left _)).trans ?_
    rw [tsum_mul_left, h.tsum_add s2.summable, s2.tsum_eq, inv_mul_le_iff₀ hO]
    nlinarith

theorem size_zero (X : Fin n → ℝ) (e : ℝ × ℝ) {k : ℕ} (hk : n ≤ k) :
    (n : ℝ) * sampleMass X e.1 e.2 ≠ (k + 1 : ℕ) := by
  have h : (n : ℝ) * sampleMass X e.1 e.2 ≤ n := by
    rw [OracleCount.sampleMass_card]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [mul_div_cancel₀ _ (by positivity)]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  intro h1
  rw [h1] at h
  have : k + 1 ≤ n := by exact_mod_cast h
  omega

/-- **One good sample.** -/
theorem good {s r₀ : Fin N → ℝ} {r₁ : Fin N → EReal} (hn : 0 < n) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hd : Pairwise fun i j => Disjoint (side (s i) (r₀ i) (r₁ i)) (side (s j) (r₀ j) (r₁ j)))
    (hT : 0 < ∑ i, Y i) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hε0 : 12 * ε ≤ ε₀)
    (hF : |F / ∑ i, Y i - 1| ≤ ε) (hN : (N : ℝ) * N ≤ ε * ∑ i, Y i)
    (hR : ∀ i, ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      ∑' k, |(endIn (s i) (r₀ i) (r₁ i) X P (k + 1) : ℝ) -
        √(Real.exp 1) / 2 * sparse (k + 1) * Y i| ≤ ε * Y i)
    (hW : ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
      (meets X P (⋃ i, side (s i) (r₀ i) (r₁ i))ᶜ : ℝ) ≤ ε * ∑ i, Y i)
    {c : List ℕ} (hbest : ∀ τ : ℝ, 0 < τ → ∃ B, NearD D f X τ B ∧ occupied X B = c.length ∧
      ∀ k, 1 ≤ k → sizeCount X B k = c.count k) :
    |(c.length : ℝ) / F - √(Real.exp 1) / 2| ≤ ε₀ ∧
      ∑' k, |share c (k + 1) - sparse (k + 1)| ≤ ε₀ := by
  classical
  obtain ⟨τ₁, t1, w1⟩ := Finite.common_tol Finset.univ fun i _ => hR i
  obtain ⟨τ₂, t2, w2⟩ := hW
  obtain ⟨B, hB, hocc, hsize⟩ := hbest (min τ₁ τ₂) (lt_min t1 t2)
  have w1 := fun i => w1 B (hB.mono (min_le_left _ _)) i (Finset.mem_univ i)
  have w2 := w2 B (hB.mono (min_le_right _ _))
  have hq := Greedy.hasSum_sparse
  have h1 := region_count hB.1.1 hs hd n
  obtain ⟨h2, h3⟩ := sum_parts (K := n) (a := fun k => (sizeCount X B (k + 1) : ℝ))
    (b := fun i k => (endIn (s i) (r₀ i) (r₁ i) X B (k + 1) : ℝ)) hq.summable
    (fun k hk => by
      rw [Nat.cast_eq_zero, sizeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e _ => size_zero X e hk)
    (fun i k hk => by
      rw [Nat.cast_eq_zero, endIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e _ h => size_zero X e hk h.1) h1 w1
  have hO : 0 < occupied X B := by
    obtain ⟨e, he, h⟩ := hB.1.1.covers ⟨0, hn⟩
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, OracleCount.sampleMass_pos.2 ⟨_, h⟩⟩⟩
  have h4 := shares hq (fun k => Greedy.sparse_nonneg _) gamma_bounds hT hε hε1 hε0
    (by exact_mod_cast hO) (OracleCount.SharpCount.hasSum_shares hn X B hO) h2 (by linarith) hF
  rw [hocc] at h4
  refine ⟨h4.1, le_of_eq_of_le (tsum_congr fun k => ?_) h4.2⟩
  rw [hsize (k + 1) (by omega), share]

end TameBins.Sparse.Step
