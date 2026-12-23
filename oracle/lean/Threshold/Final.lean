module

public import Threshold.Enough
public import Threshold.FewBins
public import Threshold.PinCut
public import AlmostSure.Upgrade
import Mathlib.Tactic

/-! # n^{1/3} is the exact threshold for the number of bins

`bins_not_enough`: for a density that is not uniform and for every l there is η > 0 such that, with
probability tending to one, all histograms with at most l n^{1/3} bins have loss at least (1+η)
times the least loss of all histograms. The exceptional events have probability at most C/n²
(`bins_not_enough_sure`), so the same holds almost surely for all large n along one sequence of
observations (`bins_not_enough_ae`). `bin_threshold` puts this together with `bins_enough` and
`count_many`, and `threshold_iff` is the resulting equivalence.

Proof: `few_bins_excess` gives the claim with probability 1/2. A price per bin turns it into a gap
between two numbers, the centres of the least loss and of the least loss with the price. Both
quantities concentrate, so the gap holds outside events of probability C/n². -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount AlmostSure
variable {f : ℝ → ℝ}

/-- The least loss is at most M n^{-2/3} outside events of probability C/n². -/
theorem oracle_ceiling (h : H1Density f) :
    ∃ M : ℝ, 0 < M ∧ Sure f fun n X => n * oracleLoss f X ≤ M * (n:ℝ)^(1/3:ℝ) := by
  have ht := oracle_tendsto h
  set L := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  obtain ⟨c, hc⟩ := oracle_near h
  refine ⟨|L|+4, by positivity, (hc 1 one_pos).mono ?_⟩
  filter_upwards [mean_near h hc one_pos, eventually_gt_atTop 0,
    ht.eventually_le_const (lt_add_one L)] with n h1 hn h2 X h3
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 hT
  have h5 : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by
    rw [← Real.rpow_add hn']; norm_num
  rw [mul_right_comm, h5] at h4
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self L) hT
  linarith [(abs_le.mp h1).1, (abs_le.mp h3).2]

/-- Step 7 of the note: the price of a bin separates the two centres. -/
theorem centre_gap (h : H1Density f) {e L : ℝ} (he : 0 < e) (hL : 0 < L)
    (hA : Mostly f (1/2) fun n X => ∀ B, Excess f X B e → L*(n:ℝ)^(1/3:ℝ) < B.card)
    {c c' : ℕ → ℝ}
    (hc : Sure f fun n X => |∑ J ∈ Finset.range (blockNum n), pinBlock f (e/L) n J (draw n X) -
      c n| ≤ e/16 * (n:ℝ)^(1/3:ℝ))
    (hc' : Sure f fun n X => |n * oracleLoss f X - c' n| ≤ e/16 * (n:ℝ)^(1/3:ℝ)) :
    ∀ᶠ n : ℕ in atTop, 7*e/8 * (n:ℝ)^(1/3:ℝ) ≤ c n - c' n := by
  have hev := AlmostSure.Mostly.exists_mem h (hA.and ((hc.mostly (show (0:ℝ) < 1/8 by norm_num)).and
    (hc'.mostly (show (0:ℝ) < 1/8 by norm_num)))) (by norm_num)
  filter_upwards [hev, eventually_gt_atTop 0] with n ⟨X, h1, h2, h3⟩ hn
  have ht : 0 < e/L := by positivity
  have h4 := pin_paste h (e/L) hn X (m := n*oracleLoss f X + e*(n:ℝ)^(1/3:ℝ)) fun B hB => by
    have h5 : n*oracleLoss f X ≤ n*histLoss f X B :=
      mul_le_mul_of_nonneg_left (oracleLoss_le f X hB) (Nat.cast_nonneg n)
    by_cases h6 : Excess f X B e
    · have h7 := mul_le_mul_of_nonneg_left (h1 B h6).le ht.le
      have h8 : e/L*(L*(n:ℝ)^(1/3:ℝ)) = e*(n:ℝ)^(1/3:ℝ) := by field_simp
      linarith
    · have h7 : n*oracleLoss f X + e*(n:ℝ)^(1/3:ℝ) < n*histLoss f X B := by
        by_contra! h8; exact h6 ⟨hB, h8⟩
      have : 0 ≤ e/L*B.card := by positivity
      linarith
  linarith [(abs_le.mp h2).2, (abs_le.mp h3).1]

/-- **Proposition B of the note.** Partitions with at most l n^{1/3} bins have a large excess. -/
theorem few_bins_sure (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (l : ℝ) :
    ∃ e : ℝ, 0 < e ∧ Sure f fun n X => ∀ B : Bins, FreePartition B →
      (B.card:ℝ) ≤ l*(n:ℝ)^(1/3:ℝ) → n*oracleLoss f X + e*(n:ℝ)^(1/3:ℝ) ≤ n*histLoss f X B := by
  have hL : 0 < 2*max l 1 := by positivity
  obtain ⟨e, he, hA⟩ := few_bins_excess h hne hL.le
  have ht : 0 ≤ e/(2*max l 1) := by positivity
  obtain ⟨c, hc⟩ := pin_concentrate h ht
  obtain ⟨c', hc'⟩ := oracle_near h
  obtain ⟨r, hr, hcut⟩ := pin_cut h ht
  have he16 : 0 < e/16 := by positivity
  refine ⟨3*e/16, by positivity,
    (((hc _ he16).and (hc' _ he16)).and (reg_sample h)).mono ?_⟩
  filter_upwards [centre_gap h he hL hA (hc _ he16) (hc' _ he16), hcut,
    hr.eventually_le_const he16, eventually_gt_atTop 0] with n h1 h2 h3 hn X ⟨⟨h4, h5⟩, h6⟩ B hB hl
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rw [div_le_iff₀ hT] at h3
  have h7 := h2 X h6 B hB
  have h8 : e/(2*max l 1)*B.card ≤ e/2*(n:ℝ)^(1/3:ℝ) := by
    have h9 : (B.card:ℝ) ≤ max l 1*(n:ℝ)^(1/3:ℝ) :=
      hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT.le)
    refine (mul_le_mul_of_nonneg_left h9 ht).trans (le_of_eq ?_)
    have : max l 1 ≠ 0 := by positivity
    field_simp
  linarith [(abs_le.mp h4).1, (abs_le.mp h5).2]

/-- **A fixed multiple of n^{1/3} bins is not enough**, outside events of probability C/n². -/
theorem bins_not_enough_sure (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (l : ℝ) :
    ∃ η : ℝ, 0 < η ∧ Sure f fun n X => ∀ C : Bins, FreePartition C →
      (C.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * oracleLoss f X ≤ histLoss f X C := by
  obtain ⟨e, he, h1⟩ := few_bins_sure h hne l
  obtain ⟨M, hM, h2⟩ := oracle_ceiling h
  refine ⟨e/M, by positivity, (h1.and h2).mono ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h3, h4⟩ C hC hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h5 := h3 C hC hl
  have h6 : e/M*(n*oracleLoss f X) ≤ e*(n:ℝ)^(1/3:ℝ) := by
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine le_of_mul_le_mul_left ?_ hn'
  linarith

/-- **A fixed multiple of n^{1/3} bins is not enough.** -/
theorem bins_not_enough (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (l : ℝ) :
    ∃ η : ℝ, 0 < η ∧ WHP f fun n X => ∀ C : Bins, FreePartition C →
      (C.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * oracleLoss f X ≤ histLoss f X C := by
  obtain ⟨η, hη, h1⟩ := bins_not_enough_sure h hne l
  exact ⟨η, hη, WHP.of_mostly fun δ hδ => h1.mostly hδ⟩

/-- The almost sure form for the first n observations of one sequence. -/
theorem bins_not_enough_ae (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (l : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n : ℕ in atTop, ∀ C : Bins, FreePartition C →
      (C.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
        (1 + η) * oracleLoss f (first n ω) ≤ histLoss f (first n ω) C := by
  obtain ⟨η, hη, h1⟩ := bins_not_enough_sure h hne l
  exact ⟨η, hη, h1.ae h⟩

/-- **The threshold for the number of bins.** Any number of bins of larger order than n^{1/3} is
enough for the least loss up to a factor 1+δ. A fixed multiple of n^{1/3} is not enough. Yet close
to the least loss there are at least c n^{2/3} occupied bins. -/
theorem bin_threshold (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    (∀ K : ℕ → ℕ, Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop → ∀ δ : ℝ, 0 < δ →
      WHP f fun n X => ∃ C : Bins, FreePartition C ∧ C.card ≤ K n ∧
        histLoss f X C ≤ (1 + δ) * oracleLoss f X) ∧
    (∀ l : ℝ, ∃ η : ℝ, 0 < η ∧ WHP f fun n X => ∀ C : Bins, FreePartition C →
      (C.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * oracleLoss f X ≤ histLoss f X C) ∧
    ∃ c : ℝ, 0 < c ∧ WHP f fun n X => c * (n:ℝ)^(2/3:ℝ) ≤ loCount f X :=
  ⟨fun _ hK _ hδ => bins_enough h hne hK hδ, bins_not_enough h hne, count_many h hne⟩

/-- **The equivalence.** Histograms with at most K_n bins reach the least loss up to every factor
1+δ, with probability tending to one, if and only if K_n / n^{1/3} → ∞. -/
theorem threshold_iff (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → WHP f fun n X => ∃ C : Bins, FreePartition C ∧ C.card ≤ K n ∧
      histLoss f X C ≤ (1 + δ) * oracleLoss f X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop := by
  refine ⟨fun H => tendsto_atTop.mpr fun l => ?_, fun hK δ hδ => bins_enough h hne hK hδ⟩
  obtain ⟨η, hη, h1⟩ := bins_not_enough_sure h hne l
  obtain ⟨a, ha, h2⟩ := oracle_floor h hne
  have h3 := AlmostSure.Mostly.exists_mem h
    (((H (η/2) (half_pos hη)).mostly (show (0:ℝ) < 1/4 by norm_num)).and
      ((h1.and h2).mostly (show (0:ℝ) < 1/4 by norm_num))) (by norm_num)
  filter_upwards [h3, eventually_gt_atTop 0] with n ⟨X, ⟨C, hC, hCK, h4⟩, h5, h6⟩ hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [le_div_iff₀ hT]
  by_contra! hlt
  have h7 := h5 C hC ((Nat.cast_le.mpr hCK).trans hlt.le)
  have h8 : 0 < oracleLoss f X :=
    pos_of_mul_pos_right ((mul_pos ha hT).trans_le h6) hn'.le
  nlinarith

end OracleCount.Threshold
