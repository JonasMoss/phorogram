import CountCurve.Envelope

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

private theorem cut_mean {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {Y : (Fin n → ℝ) → ℝ}
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hY : Integrable (fun X => Y X^2) μ) {t : ℝ}
    (ht : 0 < t) (i : Integrable Y μ) :
    ∫ X, A.indicator Y X ∂μ ≤ t*(∫ X, Y X^2 ∂μ) + μ.real A/t := by
  have h1 : Integrable (A.indicator fun _ => 1/t) μ := (integrable_const _).indicator hA
  have := integral_mono (i.indicator hA) ((hY.const_mul t).add h1) fun X => by
    simp only [Pi.add_apply]
    have p0 : 0 ≤ t*Y X^2 := by positivity
    by_cases hX : X ∈ A
    · rw [indicator_of_mem hX, indicator_of_mem hX]
      have : 0 ≤ (t*Y X - 1)^2/t := by positivity
      have e : (t*Y X - 1)^2/t = t*Y X^2 + 1/t - 2*Y X := by field_simp; ring
      linarith [one_div_pos.mpr ht]
    · rw [indicator_of_notMem hX, indicator_of_notMem hX, add_zero]; exact p0
  simp only [Pi.add_apply] at this
  rw [integral_add (hY.const_mul t) h1, integral_const_mul,
    integral_indicator_const (1/t) hA, smul_eq_mul] at this
  exact this.trans_eq (by ring)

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
  have hw := hs.pos
  have hs0 : 0 < n*w := zero_lt_one.trans_le hs.one
  obtain ⟨m1, m2, m3, m4⟩ := env_moments H h hC hs
  obtain ⟨γ, hγ⟩ := hset
  set U := unsettled f c γ δ (t^2) with hU
  have hUm : MeasurableSet U := unsettled_meas h hw hc γ δ _
  -- few bins mean a large loss
  let V := {X | a*l₀/δ^2 ≤ B*env w Z X}
  have hYm : Measurable (env w Z) := (H.meas.const_mul _).add_const 1
  have hVm : MeasurableSet V := measurableSet_le measurable_const (hYm.const_mul B)
  have hV : (sampleLaw f n).real V ≤ B*(2*C+2)*δ^2/(a*l₀) := by
    have p : 0 < a*l₀/δ^2 := by positivity
    have := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw f n) (ae_of_all _ fun X =>
      mul_nonneg hB.le (zero_le_one.trans (env_ge H hs X))) (m1.const_mul B) (a*l₀/δ^2)
    rw [integral_const_mul] at this
    have h2 : a*l₀/δ^2*(sampleLaw f n).real V ≤ B*(2*C+2) := this.trans (by gcongr)
    calc _ = (a*l₀/δ^2*(sampleLaw f n).real V)*(δ^2/(a*l₀)) := by field_simp
      _ ≤ B*(2*C+2)*(δ^2/(a*l₀)) := by gcongr
      _ = _ := by ring
  have hUV : MeasurableSet (U ∪ V) := hUm.union hVm
  obtain ⟨i1, i2⟩ := H.choice_int h hw hC ha hc hK hs.tol
  have main : ∀ᵐ X ∂sampleLaw f n, n*w*(listLoss f c (K X) X - hindsight f c X) ≤
      2*δ + B*(U ∪ V).indicator (env w Z) X := by
    filter_upwards [hBX, H.all] with X h1 h2
    obtain ⟨o, ho⟩ := hindsight_attained (f := f) (c := c) hw X (K X)
    have hle := hindsight_le (f := f) (c := c) X (K X)
    have h0 : 0 ≤ hindsight f c X := by rw [← ho]; exact histLoss_nonneg _ _ _
    by_cases hX : X ∈ U ∪ V
    · rw [indicator_of_mem hX]
      nlinarith
    rw [indicator_of_notMem hX, mul_zero, add_zero]
    have hXU : X ∉ U := fun hx => hX (.inl hx)
    have hXV : B*env w Z X < a*l₀/δ^2 := not_le.mp fun hx => hX (.inr hx)
    have many : ∀ k : Numbers w, listLoss f c k X ≤ listLoss f c (K X) X → δ ≤ k*w := by
      intro k hk
      by_contra hlt
      have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
      have h3 := (h2 k (c k X) τ k.2.1 k.2.2 (hc.near k X)).2.1
      have h4 : w^2/δ^2 ≤ 1/((k:ℕ):ℝ)^2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc _ = ((k:ℕ)*w)^2 := by ring
          _ ≤ δ^2 := pow_le_pow_left₀ (by positivity) (not_le.mp hlt).le 2
      have h5 : a*l₀/δ^2 ≤ n*w*(a/((k:ℕ):ℝ)^2) := by
        calc _ ≤ a*(n*w*w^2)/δ^2 := by gcongr
          _ = n*w*a*(w^2/δ^2) := by ring
          _ ≤ n*w*a*(1/((k:ℕ):ℝ)^2) := by gcongr
          _ = _ := by ring
      have h6 := mul_le_mul_of_nonneg_left (h3.trans hk) hs0.le
      linarith
    have k1 := many (K X) le_rfl
    have k2 := many o (ho.trans_le hle)
    have h3 : |n*w*(gapOf f X (cutBins (c (K X) X)) - gapOf f X (cutBins (c o X))) -
        (γ (K X) - γ o)| ≤ t^2 := by
      by_contra hlt
      exact hXU ⟨K X, o, k1, k2, not_le.mp hlt⟩
    have h4 := settled_mean H h hC hs hc hδ hΛ ht ht2 hM hγ (K X) o k1 k2
    have h5 := mul_le_mul_of_nonneg_left (hK.best X o) hs0.le
    rw [← ho]
    have e : ∀ k, listLoss f c k X = score X (cutBins (c k X)) + (∫ x in (0:ℝ)..1, f x^2) +
        gapOf f X (cutBins (c k X)) := fun k => by unfold gapOf listLoss; ring
    rw [e, e]
    rw [abs_le] at h3 h4
    have t2 : t^2 ≤ δ := by nlinarith
    nlinarith [h3.2, h4.1]
  have i3 : Integrable (fun X => 2*δ + B*(U ∪ V).indicator (env w Z) X) (sampleLaw f n) :=
    (integrable_const _).add ((m1.indicator hUV).const_mul B)
  have h1 := integral_mono_ae ((i1.sub i2).const_mul (n*w)) i3 main
  simp only [Pi.sub_apply] at h1
  rw [integral_const_mul, integral_sub i1 i2, integral_add (integrable_const _)
    ((m1.indicator hUV).const_mul B), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  refine h1.trans ?_
  have h2 := cut_mean hUV m2 hδ m1
  have h3 : (sampleLaw f n).real (U ∪ V)/δ ≤ (1 + B*(2*C+2)/(a*l₀))*δ := by
    rw [div_le_iff₀ hδ]
    have h4 := (measureReal_union_le U V).trans (add_le_add hγ hV)
    have h5 : t^2 ≤ δ^2 := pow_le_pow_left₀ ht.le htδ 2
    refine h4.trans ((add_le_add_left h5 _).trans_eq (by ring))
  have h4 : δ*(∫ X, env w Z X^2 ∂sampleLaw f n) ≤ δ*(2*C+2) := by gcongr
  have h5 : B*(∫ X, (U ∪ V).indicator (env w Z) X ∂sampleLaw f n) ≤
      B*(δ*(2*C+2) + (1 + B*(2*C+2)/(a*l₀))*δ) := by gcongr; linarith
  calc _ ≤ 2*δ + B*(δ*(2*C+2) + (1 + B*(2*C+2)/(a*l₀))*δ) := by
        rw [integral_const_mul]; linarith
    _ = _ := by ring

end OracleCount.CountCurve
