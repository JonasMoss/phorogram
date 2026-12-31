import CountCurve.Envelope
import CountCurve.Penalty

/-! # From settled gaps to the regret of the choice

`Settled δ ε`: with probability at least 1 - ε, all gaps of fits with at least δ/w bins are, up to
one common term, within ε of fixed numbers. Then the mean regret is at most a multiple of δ. -/

open MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ} {w τ C a Λ : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : (Fin n → ℝ) → Numbers w}

/-- The samples on which two gaps differ by a different amount than the numbers γ. -/
def unsettled (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (γ : Numbers w → ℝ) (δ ε : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ k j : Numbers w, δ ≤ k*w ∧ δ ≤ j*w ∧
    ε < |n*w*(gapOf f X (cutBins (c k X)) - gapOf f X (cutBins (c j X))) - (γ k - γ j)|}

def Settled (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (δ ε : ℝ) : Prop :=
  ∃ γ : Numbers w → ℝ, (sampleLaw f n).real (unsettled f c γ δ ε) ≤ ε

theorem unsettled_meas (h : H1Density f) (hw : 0 < w) (hc : Fits w τ c) (γ : Numbers w → ℝ)
    (δ ε : ℝ) : MeasurableSet (unsettled f c γ δ ε) := by
  have := numbers_finite hw
  have hg : ∀ k, Measurable fun X => gapOf f X (cutBins (c k X)) := fun k =>
    ((hc.loss_meas hw h k).sub_const _).sub (hc.score_meas hw k)
  have e : unsettled f c γ δ ε = ⋃ k : Numbers w, ⋃ j : Numbers w, {X | (δ ≤ k*w ∧ δ ≤ j*w) ∧
      ε < |n*w*(gapOf f X (cutBins (c k X)) - gapOf f X (cutBins (c j X))) - (γ k - γ j)|} := by
    ext X; simp only [unsettled, mem_iUnion, mem_ofPred_eq, and_assoc]
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => ?_
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((((hg k).sub (hg j)).const_mul _).sub_const _)))

variable (H : Control f n w C a R Z) (h : H1Density f) (hC : 0 < C) (ha : 0 < a)
  (hs : Scale n w τ Λ) (hc : Fits w τ c)

include H h hC hs hc in
/-- Settled gaps have means close to the same numbers. -/
theorem settled_mean {δ t M : ℝ} (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (ht : 0 < t) (ht2 : t ≤ 1/2)
    (hM : M = 4*(3*C + C*Λ/δ^2 + Λ)) {γ : Numbers w → ℝ}
    (hγ : (sampleLaw f n).real (unsettled f c γ δ (t^2)) ≤ t^2) (k j : Numbers w)
    (hk : δ ≤ k*w) (hj : δ ≤ j*w) :
    |n*w*(meanGap f c k - meanGap f c j) - (γ k - γ j)| ≤ (3 + 2*M*(4*C+6))*t := by
  have := sampleLaw_prob h n
  have hw := hs.pos
  obtain ⟨m1, m2, m3, m4⟩ := env_moments H h hC hs
  set D := γ k - γ j
  let G := fun k X => gapOf f X (cutBins (c k X))
  have hG : ∀ k, Integrable (G k) (sampleLaw f n) := fun k => by
    have e : G k = fun X => 2*R X + 2*dev f R c k X := by funext X; simp only [G, dev]; ring
    rw [e]; exact (H.ref_int.const_mul 2).add ((H.dev_int h hw hC hc k).const_mul 2)
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have iΔ : Integrable (fun X => n*w*(G k X - G j X)) (sampleLaw f n) :=
    ((hG k).sub (hG j)).const_mul _
  have b1 : ∀ᵐ X ∂sampleLaw f n, |n*w*(G k X - G j X)| ≤ M*env w Z X := by
    filter_upwards [dev_env H h hC hs hc hδ hΛ] with X hX
    have hs0 : 0 ≤ n*w := zero_le_one.trans hs.one
    have h0 : ∀ k : Numbers w, δ ≤ k*w →
        |n*w*dev f R c k X| ≤ (3*C + C*Λ/δ^2 + Λ)*env w Z X := fun k hk => by
      rw [abs_mul, abs_of_nonneg hs0]; exact hX k hk
    have h1 := h0 k hk
    have h2 := h0 j hj
    have e : n*w*(G k X - G j X) = 2*(n*w*dev f R c k X) - 2*(n*w*dev f R c j X) := by
      simp only [G, dev]; ring
    rw [e, hM, abs_le]
    have e0 := env_ge H hs X
    rw [abs_le] at h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set U := unsettled f c γ δ (t^2) with hU
  have hUm : MeasurableSet U := unsettled_meas h hw hc γ δ _
  have b2 : ∀ᵐ X ∂sampleLaw f n, |n*w*(G k X - G j X) - D| ≤
      t^2 + (M*U.indicator (env w Z) X + |D| * U.indicator (fun _ => (1:ℝ)) X) := by
    filter_upwards [b1] with X hX
    by_cases hXU : X ∈ U
    · rw [indicator_of_mem hXU, indicator_of_mem hXU, mul_one]
      have := abs_sub (n*w*(G k X - G j X)) D
      nlinarith [sq_nonneg t]
    · rw [indicator_of_notMem hXU, indicator_of_notMem hXU, mul_zero, mul_zero, add_zero, add_zero]
      by_contra hlt
      exact hXU ⟨k, j, hk, hj, not_le.mp hlt⟩
  have i1 : Integrable (U.indicator (env w Z)) (sampleLaw f n) := m1.indicator hUm
  have i2 : Integrable (U.indicator fun _ => (1:ℝ)) (sampleLaw f n) :=
    (integrable_const _).indicator hUm
  have i3 : Integrable (fun X => M*U.indicator (env w Z) X + |D| * U.indicator (fun _ => (1:ℝ)) X)
      (sampleLaw f n) := (i1.const_mul M).add (i2.const_mul |D|)
  have h3 := integral_mono_ae (iΔ.sub (integrable_const D)).abs ((integrable_const (t^2)).add i3) b2
  have h4 := (abs_integral_le_integral_abs (μ := sampleLaw f n)
    (f := fun X => n*w*(G k X - G j X) - D)).trans h3
  simp only [Pi.add_apply] at h4
  rw [integral_sub iΔ (integrable_const D), integral_const_mul, integral_sub (hG k) (hG j),
    integral_add (integrable_const _) i3, integral_add (i1.const_mul M) (i2.const_mul |D|),
    integral_const_mul, integral_const_mul, integral_indicator_const (1:ℝ) hUm] at h4
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h4
  have h5 := cut_mean hUm m2 ht m1
  have h6 : ∫ X, U.indicator (env w Z) X ∂sampleLaw f n ≤ (2*C+3)*t := by
    have h7 : (sampleLaw f n).real U/t ≤ t := by
      rw [div_le_iff₀ ht]; exact hγ.trans_eq (by ring)
    have h8 : t*(∫ X, env w Z X^2 ∂sampleLaw f n) ≤ t*(2*C+2) := by gcongr
    linarith
  -- the size of D
  have h9 : |n*w*(meanGap f c k - meanGap f c j)| ≤ M*(2*C+2) := by
    have e : n*w*(meanGap f c k - meanGap f c j) = ∫ X, n*w*(G k X - G j X) ∂sampleLaw f n := by
      rw [integral_const_mul, integral_sub (hG k) (hG j)]; rfl
    rw [e]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae iΔ.abs (m1.const_mul M) b1).trans ?_)
    rw [integral_const_mul]; gcongr
  change |n*w*(meanGap f c k - meanGap f c j) - D| ≤ _ at h4
  set x := n*w*(meanGap f c k - meanGap f c j)
  have h10 : |D| ≤ |x - D| + |x| := by
    have := abs_sub (x - D) x
    rwa [show x - D - x = -D by ring, abs_neg] at this
  have h11 : |D| * (sampleLaw f n).real U ≤ |D| * t^2 := by gcongr
  have h12 : M*(∫ X, U.indicator (env w Z) X ∂sampleLaw f n) ≤ M*((2*C+3)*t) := by gcongr
  have h13 : |x - D| ≤ t^2 + M*((2*C+3)*t) + (|x-D| + M*(2*C+2))*t^2 := by nlinarith [sq_nonneg t]
  have t2 : t^2 ≤ t/2 := by nlinarith
  have t3 : t^2 ≤ 1/4 := by nlinarith
  have hMC : 0 ≤ M*(2*C+2) := by positivity
  nlinarith [abs_nonneg (x-D), mul_le_mul_of_nonneg_left t3 (abs_nonneg (x-D)),
    mul_le_mul_of_nonneg_left t2 hMC, mul_nonneg hM0 ht.le]

include H h hC ha hs hc in
/-- **The regret of the choice is small when the gaps settle.** The constant B depends on C, a and
Λ, and t may be chosen from C, Λ and δ. -/
theorem settled_regret (hK : PerfectChoice f c K) (hΛ : 0 ≤ Λ) {l₀ : ℝ} (hl : 0 < l₀)
    (hlow : l₀ ≤ n*w*w^2) {B δ t M : ℝ} (hB : 0 < B)
    (hBX : ∀ᵐ X ∂sampleLaw f n, n*w*listLoss f c (K X) X ≤ B*env w Z X)
    (hδ : 0 < δ) (ht : 0 < t) (ht2 : t ≤ 1/2)
    (hM : M = 4*(3*C + C*Λ/δ^2 + Λ)) (htM : (3 + 2*M*(4*C+6))*t ≤ δ) (htδ : t ≤ δ)
    (hset : Settled f c δ (t^2)) :
    n*w*(∫ X, listLoss f c (K X) X ∂sampleLaw f n - ∫ X, hindsight f c X ∂sampleLaw f n) ≤
      (2 + B*(2*C+3) + B^2*(2*C+2)/(a*l₀))*δ := by
  have := sampleLaw_prob h n
  have := numbers_finite hs.pos
  have hw := hs.pos
  have hs0 : 0 < n*w := zero_lt_one.trans_le hs.one
  obtain ⟨m1, m2, m3, m4⟩ := env_moments H h hC hs
  obtain ⟨γ, hγ⟩ := hset
  obtain ⟨i1, i2⟩ := H.choice_int h hw hC ha hc hK.meas hs.tol
  have t2 : t^2 ≤ δ := by nlinarith
  refine (list_regret (L := fun k => listLoss f c k) (z := fun k : Numbers w => k*w) (δ := δ)
    (g := fun k X => gapOf f X (cutBins (c k X)) - meanGap f c k) (U := unsettled f c γ δ (t^2))
    (t := 2*δ) (A := a*l₀/δ^2) hs0 (by positivity) (by positivity) hB hδ
    (fun k X => histLoss_nonneg _ _ _) i1 i2 (fun X o => ?_) (env_ge H hs)
    ((H.meas.const_mul _).add_const 1) m1 m2 m3 m4 hBX ?_ (hγ.trans (pow_le_pow_left₀ ht.le htδ 2))
    fun X hX k j hk hj => ?_).trans (le_of_eq (by field_simp; ring))
  · have := hK.best X o
    unfold gapOf listLoss; linarith
  · filter_upwards [H.all] with X h2 k hk
    have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
    have h3 := (h2 k (c k X) τ k.2.1 k.2.2 (hc.near k X)).2.1
    have h4 : w^2/δ^2 ≤ 1/((k:ℕ):ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc _ = ((k:ℕ)*w)^2 := by ring
        _ ≤ δ^2 := pow_le_pow_left₀ (by positivity) hk.le 2
    calc a*l₀/δ^2 ≤ a*(n*w*w^2)/δ^2 := by gcongr
      _ = n*w*a*(w^2/δ^2) := by ring
      _ ≤ n*w*a*(1/((k:ℕ):ℝ)^2) := by gcongr
      _ = n*w*(a/((k:ℕ):ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hs0.le
  · have h3 : |n*w*(gapOf f X (cutBins (c k X)) - gapOf f X (cutBins (c j X))) - (γ k - γ j)| ≤
        t^2 := by
      by_contra hlt
      exact hX ⟨k, j, hk, hj, not_le.mp hlt⟩
    have h4 := settled_mean H h hC hs hc hδ hΛ ht ht2 hM hγ k j hk hj
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end OracleCount.CountCurve
