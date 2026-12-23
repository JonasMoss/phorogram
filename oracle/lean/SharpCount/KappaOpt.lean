module

public import SharpCount.TwoBlocksModel
public import Mathlib.Analysis.Convex.Slope

/-! # Difference quotients of the tilted optimum

The optimum is concave in the tilt. So the gain per unit of tilt decreases in the tilt, for each
sample and in the mean. A tube mass that is at most K per cell gives a gain between 0 and K m. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {m : ℕ} {a a₁ b δ η θ : ℝ}

/-- Optima add up to at most the optimum of the sum. -/
theorem opt_super (c c' : ℕ → ℕ → ℝ) (m : ℕ) :
    opt c m + opt c' m ≤ opt (fun i j => c i j + c' i j) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c i j + c' i j) hm
      rw [he]
      linarith [opt_le c hi, opt_le c' hi, ih i hi]

/-- A price per cell is paid in full by every chain. -/
theorem opt_price (c : ℕ → ℕ → ℝ) (K : ℝ) (m : ℕ) :
    opt (fun i j => c i j + K*((j:ℝ)-i)) m = opt c m + K*m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · refine le_antisymm ?_ ?_
      · obtain ⟨i, hi, he⟩ := opt_eq c hm
        have h := opt_le (fun i j => c i j + K*((j:ℝ)-i)) hi
        rw [ih i hi] at h
        rw [he]; linarith
      · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c i j + K*((j:ℝ)-i)) hm
        rw [he, ih i hi]
        linarith [opt_le c hi]

/-- The optimum is concave in the tilt. -/
theorem opt_concave (c r : ℕ → ℕ → ℝ) (m : ℕ) :
    ConcaveOn ℝ univ fun θ : ℝ => opt (fun i j => c i j + θ * r i j) m := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  rw [← opt_smul _ hs, ← opt_smul _ ht]
  refine (opt_super _ _ m).trans (opt_mono fun i j _ _ => le_of_eq ?_)
  have : t = 1-s := by linarith
  subst this; ring

/-- The gain decreases in the tilt. -/
theorem gain_anti (c r : ℕ → ℕ → ℝ) (m : ℕ) (hη : η ≠ 0) (hθ : θ ≠ 0) (h : η ≤ θ) :
    gain θ c r m ≤ gain η c r m := by
  have h1 := (opt_concave c r m).neg.secant_mono (a := 0) (x := η) (y := θ) (mem_univ _)
    (mem_univ _) (mem_univ _) hη hθ h
  simp only [Pi.neg_apply, zero_mul, add_zero, sub_zero, neg_sub_neg] at h1
  unfold gain
  rw [← neg_le_neg_iff, ← neg_div, ← neg_div, neg_sub, neg_sub]
  exact h1

theorem gain_nonneg {c r : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → j ≤ m → 0 ≤ r i j) (θ : ℝ) :
    0 ≤ gain θ c r m := by
  unfold gain
  rcases le_total 0 θ with h0 | h0
  · refine div_nonneg (sub_nonneg.mpr (opt_mono fun i j hij hj => ?_)) h0
    linarith [mul_nonneg h0 (h i j hij hj)]
  · refine div_nonneg_of_nonpos (sub_nonpos.mpr (opt_mono fun i j hij hj => ?_)) h0
    linarith [mul_nonpos_of_nonpos_of_nonneg h0 (h i j hij hj)]

theorem gain_le {c r : ℕ → ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, i < j → j ≤ m → r i j ≤ K*((j:ℝ)-i)) (θ : ℝ) : gain θ c r m ≤ K*m := by
  unfold gain
  rcases lt_trichotomy θ 0 with h0 | h0 | h0
  · rw [div_le_iff_of_neg h0]
    have h1 : opt (fun i j => c i j + θ*K*((j:ℝ)-i)) m ≤ opt (fun i j => c i j + θ*r i j) m :=
      opt_mono fun i j hij hj => by nlinarith [mul_le_mul_of_nonpos_left (h i j hij hj) h0.le]
    rw [opt_price] at h1; linarith
  · subst h0; simp; positivity
  · rw [div_le_iff₀ h0]
    have h1 : opt (fun i j => c i j + θ*r i j) m ≤ opt (fun i j => c i j + θ*K*((j:ℝ)-i)) m :=
      opt_mono fun i j hij hj => by nlinarith [mul_le_mul_of_nonneg_left (h i j hij hj) h0.le]
    rw [opt_price] at h1; linarith

/-! ### In the model -/

theorem tubeStep_nonneg (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (g : ℕ → ℝ) (i j : ℕ) :
    0 ≤ tubeStep a a₁ b δ g i j :=
  mul_nonneg (mul_nonneg hb hδ) (Finset.sum_nonneg fun _ _ => tri_pos' ha _)

theorem tubeStep_le (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (g : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    tubeStep a a₁ b δ g i j ≤ b*δ/a*((j:ℝ)-i) := by
  unfold tubeStep
  have h1 : ∑ l ∈ Finset.Ico i j, tri a
      (√(b*δ) * ((∑ p ∈ Finset.Ico i l, g p) -
        ((l:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j, g p) -
      a₁/2 * (((l:ℝ)-i)*δ) * (((j:ℝ)-l)*δ)) ≤ ((j:ℝ)-i)*(1/a) := by
    refine (Finset.sum_le_card_nsmul _ _ (1/a) fun l _ => tri_top ha _).trans_eq ?_
    rw [nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub h.le]
  calc _ ≤ b*δ*(((j:ℝ)-i)*(1/a)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem gain_model_integrable (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (η : ℝ) :
    Integrable (fun g => gain η (modelCost a₁ b δ g) (tubeStep a a₁ b δ g) m) gaussLaw := by
  have hc : Continuous fun g => gain η (modelCost a₁ b δ g) (tubeStep a a₁ b δ g) m := by
    have h1 (i j) : Continuous fun g : ℕ → ℝ => modelCost a₁ b δ g i j := by
      unfold modelCost; fun_prop
    exact ((opt_continuous (fun i j => (h1 i j).add
      ((tubeStep_continuous a a₁ b δ i j).const_mul η)) m).sub (opt_continuous h1 m)).div_const η
  refine (integrable_const (b*δ/a*m)).mono' hc.measurable.aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (gain_nonneg (fun i j _ _ => tubeStep_nonneg ha hb hδ g i j) _)]
  exact gain_le (by positivity) (fun i j h _ => tubeStep_le ha hb hδ g h) _

/-- The mean gain decreases in the tilt. -/
theorem gainRisk_anti (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hη : η ≠ 0) (hθ : θ ≠ 0)
    (h : η ≤ θ) (a₁ : ℝ) (m : ℕ) : gainRisk a a₁ b δ θ m ≤ gainRisk a a₁ b δ η m := by
  rw [← gain_mean ha hb hδ hη, ← gain_mean ha hb hδ hθ]
  exact integral_mono (gain_model_integrable ha hb hδ _) (gain_model_integrable ha hb hδ _)
    fun g => gain_anti _ _ _ hη hθ h

theorem gainRisk_nonneg (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hη : η ≠ 0) (a₁ : ℝ) (m : ℕ) :
    0 ≤ gainRisk a a₁ b δ η m := by
  rw [← gain_mean ha hb hδ hη]
  exact integral_nonneg fun g => gain_nonneg (fun i j _ _ => tubeStep_nonneg ha hb hδ g i j) _

theorem gainRisk_le (ha : 0 < a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hη : η ≠ 0) (a₁ : ℝ) (m : ℕ) :
    gainRisk a a₁ b δ η m ≤ b*(m*δ)/a := by
  rw [← gain_mean ha hb hδ hη]
  calc _ ≤ ∫ _, b*δ/a*m ∂gaussLaw := integral_mono (gain_model_integrable ha hb hδ _)
        (integrable_const _) fun g =>
          gain_le (by positivity) (fun i j h _ => tubeStep_le ha hb hδ g h) _
    _ = _ := by rw [integral_const, probReal_univ, one_smul]; ring

end OracleCount.SharpCount
