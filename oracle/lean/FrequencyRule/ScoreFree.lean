module

public import FrequencyRule.Flat
public import FrequencyRule.Score

/-! # The least squares term without a loss in the length of the bins

`score_free`: the least squares criterion is at most twice the loss plus an error whose mean is of
order n^{-2/3}, whatever the bound on the length of the bins. The count errors are taken at the
scale of each bin, for the scales ε, 2ε, 4ε, … -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {e : ℝ × ℝ}

/-- The derivative of f on [0,1], zero elsewhere. -/
def slopeF (f : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (deriv f)

theorem slopeF_dens (h : H1Density f) : Dens (ext f) (slopeF f) := h.dens

theorem slopeF_int (φ : ℝ → ℝ → ℝ) (h0 : 0 ≤ e.1) (h1 : e.1 < e.2) (h2 : e.2 ≤ 1) :
    ∫ x in e.1..e.2, φ (slopeF f x) x = ∫ x in e.1..e.2, φ (deriv f x) x := by
  rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [slopeF, indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from
    ⟨h0.trans_lt hx.1, hx.2.trans h2⟩)]

/-- The error of the least squares term. -/
def scoreErr (f : ℝ → ℝ) (ε : ℝ) (J : ℕ) (κ : ℝ) (V : ℕ → ℝ) : ℝ :=
  ε ^ 2 * (∫ x in (0:ℝ)..1, slopeF f x ^ 2) + 2 * (2 ^ J * ε) ^ 2 * κ +
    768 * ∑ j ∈ Finset.range (J+1), V j / (2 ^ j * ε) ^ 2

/-- One bin, at its own scale. -/
theorem bin_scale (h : H1Density f) {ε : ℝ} (hε : 0 < ε) {J : ℕ} {D : ℕ → ℝ → ℝ}
    (hD2 : ∀ j ≤ J, MemLp (D j) 2 unitVol) (h0 : 0 ≤ e.1) (h1 : e.1 < e.2) (h2 : e.2 ≤ 1)
    (hw : e.2 - e.1 ≤ 2 ^ J * ε) (a : ℝ) :
    ∃ j ≤ J, e.2 - e.1 ≤ 2 ^ j * ε ∧ 2 * (2 * ∫ t in e.1..e.2, |deriv f t| * D j t) ≤
      binLossOf (ext f) X e.1 e.2 + ε ^ 2 * (∫ x in e.1..e.2, slopeF f x ^ 2) +
        2 * (2 ^ J * ε) ^ 2 * (∫ x in e.1..e.2, (slopeF f x - a) ^ 2) +
          768 * ∑ j ∈ Finset.range (J+1), (∫ x in e.1..e.2, D j x ^ 2) / (2 ^ j * ε) ^ 2 := by
  classical
  have hex : ∃ j, e.2 - e.1 ≤ 2 ^ j * ε := ⟨J, hw⟩
  have hj := Nat.find_spec hex
  have hjJ : Nat.find hex ≤ J := Nat.find_min' hex hw
  have hmin := fun i => Nat.find_min hex (m := i)
  refine ⟨Nat.find hex, hjJ, hj, ?_⟩
  set j := Nat.find hex
  have hs : uIcc e.1 e.2 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le h1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h2
  have hl := sub_pos.mpr h1
  have hgd := slopeF_dens h
  set ℓ : ℝ := 2 ^ j * ε
  have hℓ : 0 < ℓ := by positivity
  have hd2 := (memLp_sq_int (hD2 j hjJ)).mono_set hs
  have hg2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume e.1 e.2 :=
    (memLp_sq_int (deriv_memLp h)).mono_set hs
  have hq : IntervalIntegrable (fun t => |deriv f t| * D j t) volume e.1 e.2 :=
    (mul_int (deriv_memLp h).abs (hD2 j hjJ)).mono_set hs
  have k1 : 2 * (2 * ∫ t in e.1..e.2, |deriv f t| * D j t) ≤
      ℓ ^ 2 / 192 * (∫ x in e.1..e.2, slopeF f x ^ 2) +
        768 * ((∫ x in e.1..e.2, D j x ^ 2) / ℓ ^ 2) := by
    rw [slopeF_int (fun y _ => y ^ 2) h0 h1 h2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, mul_div_assoc', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_add (hg2.const_mul _) ((hd2.const_mul _).div_const _)]
    refine intervalIntegral.integral_mono_on h1.le ((hq.const_mul 2).const_mul 2)
      ((hg2.const_mul _).add ((hd2.const_mul _).div_const _)) fun x _ => ?_
    have e1 : ℓ ^ 2 / 192 * deriv f x ^ 2 + 768 * D j x ^ 2 / ℓ ^ 2 -
        2 * (2 * (|deriv f x| * D j x)) = (ℓ ^ 2 * |deriv f x| - 384 * D j x) ^ 2 / (192 * ℓ ^ 2) := by
      rw [← sq_abs (deriv f x)]; field_simp; ring
    have : 0 ≤ (ℓ ^ 2 * |deriv f x| - 384 * D j x) ^ 2 / (192 * ℓ ^ 2) := by positivity
    linarith
  set G := ∫ x in e.1..e.2, slopeF f x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg h1.le fun _ _ => sq_nonneg _
  set W := ∫ x in e.1..e.2, (slopeF f x - a) ^ 2
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg h1.le fun _ _ => sq_nonneg _
  have hL : 0 ≤ binLossOf (ext f) X e.1 e.2 :=
    intervalIntegral.integral_nonneg h1.le fun _ _ => sq_nonneg _
  have k2 : (∫ x in e.1..e.2, D j x ^ 2) / ℓ ^ 2 ≤
      ∑ j ∈ Finset.range (J+1), (∫ x in e.1..e.2, D j x ^ 2) / (2 ^ j * ε) ^ 2 :=
    Finset.single_le_sum (f := fun j => (∫ x in e.1..e.2, D j x ^ 2) / (2 ^ j * ε) ^ 2)
      (fun i _ => div_nonneg (intervalIntegral.integral_nonneg h1.le fun _ _ => sq_nonneg _)
        (sq_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjJ))
  have k3 : ℓ ^ 2 / 192 * G ≤ binLossOf (ext f) X e.1 e.2 + ε ^ 2 * G +
      2 * (2 ^ J * ε) ^ 2 * W := by
    have h5 : 0 ≤ 2 * (2 ^ J * ε) ^ 2 * W := by positivity
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · have : ℓ = ε := by simp only [ℓ, hj0, pow_zero, one_mul]
      rw [this]
      have : 0 ≤ ε ^ 2 * G := by positivity
      linarith
    · have h3 := not_le.mp (hmin (j-1) (Nat.sub_lt hj0 one_pos))
      have h4 : ℓ = 2 * (2 ^ (j-1) * ε) := by
        simp only [ℓ]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj0]
      have h6 : ℓ ^ 2 ≤ 4 * (e.2 - e.1) ^ 2 := by
        rw [h4]; nlinarith [mul_pos (pow_pos two_pos (j-1) : (0:ℝ) < 2 ^ (j-1)) hε]
      have h7 := slope_le_loss hgd h1 a (sampleHeight X e.1 e.2)
      change (e.2 - e.1) ^ 2 * G ≤ 48 * binLossOf (ext f) X e.1 e.2 + 50 * ((e.2 - e.1) ^ 2 * W) at h7
      have h8 : (e.2 - e.1) ^ 2 * W ≤ (2 ^ J * ε) ^ 2 * W :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hw 2) hW
      have h9 := mul_le_mul_of_nonneg_right h6 hG
      have : 0 ≤ ε ^ 2 * G := by positivity
      linarith
  linarith

/-- **The least squares term** for bins of any length up to 2^J ε. -/
theorem score_free (h : H1Density f) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) {J : ℕ}
    {D : ℕ → ℝ → ℝ} {V : ℕ → ℝ} (hD : ∀ j ≤ J, ErrBound f X (2 ^ j * ε) (D j))
    (hD2 : ∀ j ≤ J, MemLp (D j) 2 unitVol) (hV : ∀ j ≤ J, ∫ x in (0:ℝ)..1, D j x ^ 2 ≤ V j)
    (hB : Short (2 ^ J * ε) B) {a : ℝ → ℝ} {κ : ℝ}
    (hκ : ∑ e ∈ B, ∫ x in e.1..e.2, (slopeF f x - a e.1) ^ 2 ≤ κ) :
    |score X B + scoreBase f X| ≤ 2 * histLoss f X B + scoreErr f ε J κ V := by
  have hgd := slopeF_dens h
  have hs : histLoss f X B = ∑ e ∈ B, binLossOf (ext f) X e.1 e.2 := by
    rw [← histLoss_ext, hB.1.histLoss_cont X h.dens.cont, lossOf]
  have key (e : ℝ × ℝ) (he : e ∈ B) : |-(sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) -
      (∫ t in e.1..e.2, ext f t ^ 2) + 2 * binSum (ext f) X e| ≤
      2 * binLossOf (ext f) X e.1 e.2 + ε ^ 2 * (∫ x in e.1..e.2, slopeF f x ^ 2) +
        2 * (2 ^ J * ε) ^ 2 * (∫ x in e.1..e.2, (slopeF f x - a e.1) ^ 2) +
          768 * ∑ j ∈ Finset.range (J+1), (∫ x in e.1..e.2, D j x ^ 2) / (2 ^ j * ε) ^ 2 := by
    obtain ⟨h0, h1, h2⟩ := hB.1.proper e he
    have hw := hB.2 e he
    obtain ⟨j, hj, hj', k2⟩ := bin_scale (X := X) h hε hD2 h0 h1 h2 hw (a e.1)
    have k1 := bin_score h h0 h1 h2 hj' (hD j hj) (hD2 j hj)
    linarith
  rw [score_bins hX h hB.1, hs]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum key)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
    bins_sum hB.1 (φ := fun x => slopeF f x ^ 2) (hgd.sq 0 1), scoreErr]
  have k1 : ∑ j ∈ Finset.range (J+1), ∑ e ∈ B, (∫ x in e.1..e.2, D j x ^ 2) / (2 ^ j * ε) ^ 2 ≤
      ∑ j ∈ Finset.range (J+1), V j / (2 ^ j * ε) ^ 2 := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_div, bins_sum hB.1 (φ := fun x => D j x ^ 2) (memLp_sq_int (hD2 j hj'))]
    exact div_le_div_of_nonneg_right (hV j hj') (sq_nonneg _)
  have k2 := mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ 2 * (2 ^ J * ε) ^ 2)
  linarith

end OracleCount.FrequencyRule
