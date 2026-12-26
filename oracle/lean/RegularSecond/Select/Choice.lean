module

public import RegularSecond.Select.Scales

/-! # The ellipse argument, for numbers, and linear combinations of local forms -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem sqrt_add_le {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ σ ^ 2 + x) : √(σ ^ 2 + x) ≤ σ + x / (2 * σ) := by
  have e : σ + x / (2 * σ) = (σ ^ 2 + (σ ^ 2 + x)) / (2 * σ) := by field_simp; ring
  refine Real.sqrt_le_iff.mpr ⟨by rw [e]; positivity, ?_⟩
  have : (σ + x / (2 * σ)) ^ 2 = σ ^ 2 + x + (x / (2 * σ)) ^ 2 := by field_simp; ring
  rw [this]; linarith [sq_nonneg (x / (2 * σ))]

/-- **The ellipse argument.** z = -Z at the chosen grid, zs = -Z at the best competitor, d = D at
the chosen grid, G = the risk given up there. If z nearly attains its maximum σγ, and z ± td stay
below the maxima of -Z ± tD, then d is close to -(c/σ)γ. -/
theorem ellipse {σ c t ε γ z zs d G : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hc : c ^ 2 ≤ σ ^ 2)
    (hG : 0 ≤ G) (h1 : G ≤ z - zs + ε * γ) (h2 : (σ - ε) * γ ≤ zs)
    (h3 : z ≤ (σ + ε) * γ) (h4 : z + t * d ≤ (√(σ ^ 2 + (-(2 * t * c) + t ^ 2)) + ε) * γ)
    (h5 : z - t * d ≤ (√(σ ^ 2 + (2 * t * c + t ^ 2)) + ε) * γ) (hγ : 0 < γ) :
    G ≤ 3 * ε * γ ∧ |d + c / σ * γ| ≤ (t / (2 * σ) + 3 * ε / t) * γ := by
  obtain ⟨c1, c2⟩ := abs_le.mp (abs_le_of_sq_le_sq hc hσ.le)
  have k1 : √(σ ^ 2 + (-(2 * t * c) + t ^ 2)) ≤ σ + (-(2 * t * c) + t ^ 2) / (2 * σ) :=
    sqrt_add_le hσ (by nlinarith [sq_nonneg (t - c)])
  have k2 : √(σ ^ 2 + (2 * t * c + t ^ 2)) ≤ σ + (2 * t * c + t ^ 2) / (2 * σ) :=
    sqrt_add_le hσ (by nlinarith [sq_nonneg (t + c)])
  have h4' := h4.trans (mul_le_mul_of_nonneg_right (add_le_add_left k1 ε) hγ.le)
  have h5' := h5.trans (mul_le_mul_of_nonneg_right (add_le_add_left k2 ε) hγ.le)
  refine ⟨by nlinarith, ?_⟩
  have e1 : t * ((-(c / σ) + t / (2 * σ) + 3 * ε / t) * γ) =
      ((-(2 * t * c) + t ^ 2) / (2 * σ) + 3 * ε) * γ := by field_simp
  have e2 : t * ((c / σ + t / (2 * σ) + 3 * ε / t) * γ) =
      ((2 * t * c + t ^ 2) / (2 * σ) + 3 * ε) * γ := by field_simp
  have a1 : d ≤ (-(c / σ) + t / (2 * σ) + 3 * ε / t) * γ := by
    refine le_of_mul_le_mul_left ?_ ht
    rw [e1]; nlinarith
  have a2 : -d ≤ (c / σ + t / (2 * σ) + 3 * ε / t) * γ := by
    refine le_of_mul_le_mul_left ?_ ht
    rw [e2]; nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- Weights of $uZ+wD$. -/
def mixWeights (u w : ℝ) (a : ℕ → ℝ) (l : ℕ) : ℝ := u * a l + w * lossWeights l

theorem mixWeights_zero {K : ℕ} {a : ℕ → ℝ} (ha : ∀ l, K < l → a l = 0) (u w : ℝ) :
    ∀ l, K < l → mixWeights u w a l = 0 := fun l hl => by
  simp [mixWeights, ha l hl, lossWeights, show l ≠ 0 by omega]

/-- $uZ+wD$ is a local form. -/
theorem form_mix (K : ℕ) (a : ℕ → ℝ) (u w v : ℝ) (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :
    form K (mixWeights u w a) (u * v) f m X =
      u * form K a v f m X + w * quadPart 0 lossWeights f m X := by
  have h1 (l : ℕ) (hl : l ∈ Finset.Icc 1 K) : mixWeights u w a l = u * a l := by
    have := (Finset.mem_Icc.mp hl).1
    simp [mixWeights, lossWeights, show l ≠ 0 by omega]
  have h2 : lagTotal K (mixWeights u w a) = u * lagTotal K a + w := by
    rw [lagTotal, lagTotal, Finset.sum_congr rfl h1, ← Finset.mul_sum]
    simp [mixWeights, lossWeights]; ring
  have h3 (y : ℕ → ℝ) : ∑ l ∈ Finset.Icc 1 K, mixWeights u w a l * y l =
      u * ∑ l ∈ Finset.Icc 1 K, a l * y l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => by rw [h1 l hl, mul_assoc]
  rw [form, form, quadPart, quadPart, quadPart, h2, lagTotal_loss, h3]
  simp only [Nat.lt_one_iff, pos_of_gt, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, sub_zero]
  ring

theorem windowMean_mix (f' : ℝ → ℝ) (η : ℝ) (n : ℕ) (u w : ℝ) (Z D : ℕ → ℝ) :
    windowMean f' η n (fun k => u * Z k + w * D k) =
      u * windowMean f' η n Z + w * windowMean f' η n D := by
  rw [windowMean, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, windowMean, windowMean]
  ring

theorem slopeRatio_nonneg (hf : UnitDensity f f') : 0 ≤ slopeRatio f f' := by
  have h (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) : 0 ≤ ∫ x in (0:ℝ)..1, g x :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => hg x
  exact div_nonneg (h _ fun x => mul_nonneg (sq_nonneg _) (hf.nonneg x))
    (mul_nonneg (h _ fun _ => sq_nonneg _) (h _ fun _ => sq_nonneg _))

theorem formSize_sq (hf : UnitDensity f f') (K : ℕ) (a : ℕ → ℝ) (v : ℝ) :
    formSize f f' K a v ^ 2 =
      ∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2 + 3 / 4 * slopeRatio f f' * v ^ 2 := by
  have := slopeRatio_nonneg hf
  exact Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

theorem formSize_mix (hf : UnitDensity f f') (K : ℕ) (a : ℕ → ℝ) (u w v : ℝ) :
    formSize f f' K (mixWeights u w a) (u * v) =
      √(u ^ 2 * formSize f f' K a v ^ 2 + (2 * u * w * (a 0 - a 1) + w ^ 2)) := by
  rw [formSize_sq hf, formSize]
  congr 1
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∑ l ∈ Finset.range K, (mixWeights u w a (l + 1) - mixWeights u w a (l + 1 + 1)) ^ 2 =
      u ^ 2 * ∑ l ∈ Finset.range K, (a (l + 1) - a (l + 1 + 1)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [mixWeights, lossWeights]; ring
  rw [this]
  simp [mixWeights, lossWeights]
  ring

theorem first_le_formSize (hf : UnitDensity f f') (K : ℕ) (a : ℕ → ℝ) (v : ℝ) :
    (a 0 - a 1) ^ 2 ≤ formSize f f' K a v ^ 2 := by
  have h0 := slopeRatio_nonneg hf
  rw [formSize_sq hf]
  have := Finset.single_le_sum (f := fun l => (a l - a (l + 1)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr (Nat.succ_pos K))
  have h2 : 0 ≤ 3 / 4 * slopeRatio f f' * v ^ 2 := by positivity
  simp only [zero_add] at this
  linarith

/-- The share is covariance over standard deviation. -/
theorem lagShare_eq (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) :
    lagShare f f' K a = (a 0 - a 1) / formSize f f' K a (2 * lagTotal K a) := by
  rw [lagShare, formSize]; congr 3; ring

theorem LagRule.formSize_pos (hf : UnitDensity f f') {K : ℕ} {a : ℕ → ℝ} {β : ℝ}
    (hr : LagRule K a β) (v : ℝ) : 0 < formSize f f' K a v := by
  have h0 := slopeRatio_nonneg hf
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
  have h1 := formSize_sq hf K a v
  rw [← h, zero_pow two_ne_zero] at h1
  have h2 : 0 ≤ 3 / 4 * slopeRatio f f' * v ^ 2 := by positivity
  have h3 : ∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 (l : ℕ) (hl : l < K + 1) : a l = a (l + 1) := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h3 l (Finset.mem_range.mpr hl)
    have := pow_eq_zero_iff two_ne_zero |>.mp this
    linarith
  have h5 (i : ℕ) : a (K + 1 - i) = 0 := by
    induction i with
    | zero => exact hr.lags _ (by omega)
    | succ i ih =>
      rcases le_or_gt (K + 1) i with h | h
      · rw [show K + 1 - (i + 1) = K + 1 - i by omega]; exact ih
      · rw [h4 _ (by omega), show K + 1 - (i + 1) + 1 = K + 1 - i by omega]; exact ih
  have h6 (l : ℕ) : a l = 0 := by
    rcases lt_or_ge K l with h | h
    · exact hr.lags l h
    · have := h5 (K + 1 - l); rwa [show K + 1 - (K + 1 - l) = l by omega] at this
  have h7 := hr.mean
  have h8 := hr.pos
  simp [lagTotal, h6] at h7 h8
  linarith

end OracleCount.RegularSecond
