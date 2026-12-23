module

public import AlmostSure.FinalUps
public import SharpCount.Contents
import Mathlib.Tactic

/-! # The contents of the bins along almost every sequence

For full partitions of small excess the number of bins with k observations is close to the Borel
share. A partition with few contacts has nearly the contents of its completion. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {n k : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- The sum of the content weights over the occupied bins. -/
theorem size_sum (hn : 0 < n) (X : Fin n → ℝ) (B : Bins) (hk : 1 ≤ k) (σ p : ℝ) :
    ∑ e ∈ occ (draw n X) B, σ * ((if cnt (draw n X) e.1 e.2 = k then 1 else 0) - p) =
      σ * (sizeCount X B k - p * occupied X B) := by
  classical
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, ← occupied_eq hn, nsmul_eq_mul,
    mul_comm (occupied X B : ℝ), occ, Finset.sum_filter, sizeCount, Finset.card_filter]
  push_cast
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← cnt_draw]
  by_cases h : cnt (draw n X) e.1 e.2 = k
  · simp [h, show 0 < k by omega]
  · simp [h]

/-- **The contents of full partitions.** -/
theorem size_ae (h : H1Density f) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, ∀ B, Excess f (first n ω) B e →
      (∀ b ∈ B, Full (draw n (first n ω)) b.1 b.2) →
      |(sizeCount (first n ω) B k : ℝ) - borelMass k * occupied (first n ω) B| ≤
        ε * (n:ℝ)^(2/3:ℝ) := by
  have hp : borelMass k ∈ Icc (0:ℝ) 1 := ⟨borelMass_nonneg k, borelMass_le_one hk⟩
  have h1 : Mostly f (1/2) fun n X => ∀ B, Excess f X B 1 → (∀ b ∈ B, Full (draw n X) b.1 b.2) →
      |(sizeCount X B k : ℝ) - borelMass k * occupied X B| ≤ ε/2*(n:ℝ)^(2/3:ℝ) :=
    (mostly_ae ((completed_borel h hk (half_pos hε)).mostly (show (0:ℝ) < 1/2 by norm_num))
      fun n => (sample_regular h n).mono fun _ hX =>
        show _ ∧ _ from ⟨hX.1.mem, reg_injective hX.1⟩).transfer le_rfl
      (Eventually.of_forall fun n X ⟨h2, h3, h4⟩ B hB hF =>
        h2 B B hB hB.1 (fun _ _ => rfl) (full_ups hB.1 h3 h4 hF))
  have key (σ : ℝ) (hσ : |σ| = 1) := weight_ae h (s := ε/2)
    (φ := fun _ w e => σ * ((if cnt w e.1 e.2 = k then 1 else 0) - borelMass k))
    (fun n w e => by
      rw [abs_mul, hσ, one_mul, abs_le]
      split_ifs <;> constructor <;> linarith [hp.1, hp.2])
    (fun n a b => isCount_size k hσ.le hp) one_pos
    (h1.transfer le_rfl ((eventually_gt_atTop 0).mono fun n hn X hX B hB hF => by
      rw [size_sum hn X B hk]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul]
      exact hX B hB hF)) (half_pos hε)
  obtain ⟨e₁, p1, q1⟩ := key 1 (by norm_num)
  obtain ⟨e₂, p2, q2⟩ := key (-1) (by norm_num)
  refine ⟨min e₁ e₂, lt_min p1 p2, ?_⟩
  filter_upwards [q1, q2] with ω q1 q2
  filter_upwards [q1, q2, eventually_gt_atTop 0] with n q1 q2 hn B hB hF
  have h3 := q1 B (hB.mono (min_le_left _ _)) hF
  have h4 := q2 B (hB.mono (min_le_right _ _)) hF
  rw [size_sum hn _ B hk] at h3 h4
  rw [abs_le]
  constructor <;> linarith

/-- The shares of the contents always have a finite sum, also if no bin is occupied. -/
theorem shares_summable (X : Fin n → ℝ) (B : Bins) :
    Summable fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| := by
  have h1 : Summable fun k : ℕ => borelMass (k+1) :=
    (summable_nat_add_iff 1).mpr hasSum_borelMass.summable
  rcases Nat.eq_zero_or_pos (occupied X B) with h0 | h0
  · simpa [h0] using h1.abs
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [occupied, sampleMass] at h0
      · exact hn
    exact ((hasSum_shares hn X B h0).summable.sub h1).abs

/-- For all sizes at once: small errors for K sizes, few contacts and a lower bound for the number
of up-crossings give close shares. -/
theorem shares_of_completion {K : ℕ} {ε c R η : ℝ} (hn : 0 < n) (hB : FreePartition B)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X) (hε : 0 < ε) (hc : 0 < c) (hR : 0 < R)
    (hη : 4*η ≤ ε/(4*(K+1))*(c/2)) (hηc : η ≤ c/2)
    (hK : 1 - ε/4 ≤ ∑ k ∈ Finset.range K, borelMass (k+1))
    (hS : c*R ≤ ups X B univ) (hm : (ups X B univ : ℝ) ≤ occupied X B + η*R)
    (hsize : ∀ k < K, ∀ C, FreePartition C → histLoss f X C = histLoss f X B →
      (∀ b ∈ C, Full (draw n X) b.1 b.2) →
      |(sizeCount X C (k+1) : ℝ) - borelMass (k+1) * occupied X C| ≤ η*R) :
    0 < occupied X B ∧
      ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε := by
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  have hm3 : c/2*R ≤ occupied X B := by
    have := mul_le_mul_of_nonneg_right hηc hR.le
    linarith
  have hB0 : 0 < occupied X B := by
    have : 0 < c/2*R := by positivity
    exact_mod_cast this.trans_le hm3
  refine ⟨hB0, (shares_close hn hB0 hε.le hK fun k hk => ?_).2⟩
  obtain ⟨C, hC, hh, hCo, -, hCs⟩ := exists_completion hB hX hi
  have hF := noContact_full hC hX0 (noContact_of_card hC hX hi hh hCo)
  have h6 := hsize k hk C hC (histLoss_congr hh) hF
  have h7 := hCs (k+1) (by omega)
  have hd : (occupied X C : ℝ) - occupied X B ≤ η*R := by rw [hCo]; linarith
  have hd0 : (occupied X B : ℝ) ≤ occupied X C := by
    have := (abs_nonneg _).trans h7
    linarith
  have hp1 := mul_le_mul_of_nonneg_right (borelMass_le_one (k := k+1) (by omega))
    (sub_nonneg.mpr hd0)
  have hp2 := mul_nonneg (borelMass_nonneg (k+1)) (sub_nonneg.mpr hd0)
  have h8 : 4*(η*R) ≤ ε/(4*(K+1)) * occupied X B := by
    calc 4*(η*R) = 4*η*R := by ring
      _ ≤ ε/(4*(K+1))*(c/2)*R := mul_le_mul_of_nonneg_right hη hR.le
      _ = ε/(4*(K+1))*(c/2*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm3 (by positivity)
  refine le_trans ?_ h8
  rw [abs_le] at h6 h7 ⊢
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

end OracleCount.AlmostSure
