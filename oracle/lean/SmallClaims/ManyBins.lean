import AlmostSure.FinalMain
import HaarRisk.Merge
import Budget.LimitMeas
import Mathlib.Tactic

/-! # With enough bins the limit on their number does not bind

Let κ be the constant of `oracle_count_ae`, so that the best partition has about
κ ∫ (f|f'|)^(1/3) n^(2/3) bins with observations. If K exceeds twice this number by ε n^(2/3), then the
least loss with at most K bins equals the least loss over all partitions. This holds almost surely
for all large n (`enough_bins`). The factor two allows for the empty bins. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.SmallClaims
open GeneralPilot Budget AlmostSure SharpCount
variable {n : ℕ} {f : ℝ → ℝ} {B : Bins}

/-- Every partition can be replaced by one with the same loss and few empty bins. -/
theorem few_empty (h : H1Density f) (X : Fin n → ℝ) (hB : FreePartition B) :
    ∃ Q, FreePartition Q ∧ histLoss f X Q = histLoss f X B ∧
      Q.card ≤ 2 * occupied X B + 3 := by
  have hf := h.dens.cont
  obtain ⟨Q, hQ, hL, hc⟩ := HaarRisk.merge_local hf.continuousOn X hB 0 1
  refine ⟨Q, hQ, ?_, ?_⟩
  · rw [← histLoss_ext f X Q, ← histLoss_ext f X B, hQ.histLoss_cont X hf, hB.histLoss_cont X hf, hL]
  · have h1 : (Q.filter fun e => e.1 ∈ Ico (0:ℝ) 1) = Q := Finset.filter_true_of_mem fun e he =>
      ⟨(hQ.proper e he).1, (hQ.proper e he).2.1.trans_le (hQ.proper e he).2.2⟩
    have h2 : HaarRisk.occupied X B 0 1 ≤ occupied X B := Finset.card_le_card fun e he => by
      obtain ⟨h3, -, -, h4⟩ := Finset.mem_filter.1 he
      refine Finset.mem_filter.2 ⟨h3, lt_of_le_of_ne ?_ h4.symm⟩
      unfold sampleMass; positivity
    rw [h1] at hc
    omega

/-- **Enough bins.** For every density f in H¹[0,1] and every ε > 0, almost surely, for all large n
and all K ≥ (2 κ ∫ (f|f'|)^(1/3) + ε) n^(2/3), the least loss with at most K bins is the least loss
over all finite partitions. -/
theorem enough_bins (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂seqLaw f, ∀ᶠ n : ℕ in atTop, ∀ K : ℕ,
      (2 * (countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)) + ε) * (n:ℝ)^(2/3:ℝ) ≤ K →
      budgetLoss f (first n ω) K = oracleLoss f (first n ω) := by
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * (n:ℝ)^(-3:ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(2/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_add hn']; norm_num
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [oracle_count_uniform h hτ] with ω hω
  filter_upwards [hω (ε/4) (by positivity), ht.eventually_ge_atTop (6/ε), eventually_gt_atTop 0]
    with n h1 h2 hn K hK
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set X := first n ω
  set L := countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)
  have hs : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  have fit {t : ℝ} (ht : 0 < t) (ht' : t ≤ (n:ℝ)^(-3:ℝ)) :
      ∃ Q, FreePartition Q ∧ Q.card ≤ K ∧ histLoss f X Q ≤ oracleLoss f X + t := by
    obtain ⟨B, hB, hB'⟩ := exists_near f X ht
    obtain ⟨Q, hQ, hL, hc⟩ := few_empty h X hB
    have h3 := (abs_le.1 (h1 B ⟨hB, fun C hC => (hB' C hC).trans (by linarith)⟩)).2
    rw [sub_le_iff_le_add, div_le_iff₀ hs] at h3
    refine ⟨Q, hQ, ?_, ?_⟩
    · have h4 : (Q.card:ℝ) ≤ 2 * occupied X B + 3 := by exact_mod_cast hc
      rw [div_le_iff₀ hε] at h2
      have h5 : (Q.card:ℝ) ≤ K := by nlinarith
      exact_mod_cast h5
    · have : Nonempty {C : Bins // FreePartition C} := ⟨⟨B, hB⟩⟩
      rw [hL, ← sub_le_iff_le_add]
      exact le_ciInf fun C => by linarith [hB' C.1 C.2]
  have hbdd : BddBelow (range fun B : {B : Bins // FreePartition B ∧ B.card ≤ K} =>
      histLoss f X B.1) := ⟨0, by rintro _ ⟨B, rfl⟩; exact histLoss_nonneg f X _⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun t ht => ?_
    have hp : (0:ℝ) < (n:ℝ)^(-3:ℝ) := by positivity
    obtain ⟨Q, hQ, hc, hL⟩ := fit (lt_min ht hp) (min_le_right _ _)
    exact ((budgetLoss_le f X hQ hc).trans hL).trans (by linarith [min_le_left t ((n:ℝ)^(-3:ℝ))])
  · obtain ⟨Q, hQ, hc, -⟩ := fit (t := (n:ℝ)^(-3:ℝ)) (by positivity) le_rfl
    have : Nonempty {B : Bins // FreePartition B ∧ B.card ≤ K} := ⟨⟨Q, hQ, hc⟩⟩
    exact le_ciInf fun C => oracleLoss_le f X C.2.1

end OracleCount.SmallClaims
