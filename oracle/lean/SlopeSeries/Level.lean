module

public import SlopeSeries.System

/-! # Cross-validation for an orthonormal series

`series_consistent`: for a `System` ψ take the number m̂ of functions with the smallest `crit`, among
all m ≤ K_n, where K_n lies between two fixed multiples of n^{1/3}. Then the slope of the estimate
Σ_{k ≤ m̂} (mean of ψ_k) ψ_k tends to f' in probability, for every density in H¹[0,1]. The proof is that of
`SlopeRule.level_consistent`, with the Bernstein inequality in place of the weights π k. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeSeries
open GeneralPilot SharpRisk FrequencyRule SlopeRule
variable {f : ℝ → ℝ} {ψ : ℕ → ℝ → ℝ} {d n m L a : ℕ} {C F : ℝ}

/-- The mean of ψ_k over the sample. -/
def emp (ψ : ℕ → ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ := (∑ i, ψ k (X i)) / n

/-- The unbiased estimate of the squared error of the series with ψ₁, ..., ψ_m, up to a constant. -/
def crit (ψ : ℕ → ℝ → ℝ) {n : ℕ} (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (1/(n:ℝ) - pairMean (fun x y => ψ k x * ψ k y) X)

/-- The kernel of a sum of degenerate parts. -/
def dker (ψ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (s : Finset ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ s, (ψ k x - sc ψ f k) * (ψ k y - sc ψ f k)

/-- The degenerate part of the estimate of c_k². -/
def dg (ψ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  pairMean (fun x y => (ψ k x - sc ψ f k) * (ψ k y - sc ψ f k)) X

theorem dg_sum (s : Finset ℕ) (X : Fin n → ℝ) : ∑ k ∈ s, dg ψ f X k = pairMean (dker ψ f s) X := by
  simp only [dg, pairMean, dker]
  rw [← Finset.sum_div, Finset.sum_comm]

theorem sq_split (hn : 2 ≤ n) (X : Fin n → ℝ) (k : ℕ) : pairMean (fun x y => ψ k x * ψ k y) X =
    sc ψ f k ^ 2 + 2 * sc ψ f k * (emp ψ X k - sc ψ f k) + dg ψ f X k := by
  have hn1 : (n:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  simp only [dg, pairMean, emp]
  set a := sc ψ f k
  have hc : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, a ^ 2 = ((n:ℝ) - 1) * (n * a ^ 2) := by
    have := sum_pairs_fst fun _ : Fin n => a ^ 2
    simpa using this
  have e (x y : ℝ) : (ψ k x - a) * (ψ k y - a) =
      ψ k x * ψ k y - a * ψ k x - a * ψ k y + a ^ 2 := by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_pairs_fst fun i => a * ψ k (X i), sum_pairs_snd fun i => a * ψ k (X i), hc,
    ← Finset.mul_sum]
  field_simp; ring

/-! ### Moments -/

section moments
variable (hψ : System ψ d C) (h : H1Density f) (hF : ∀ x, ext f x ≤ F)
include hψ h hF

theorem comb_second (s : Finset ℕ) (b : ℕ → ℝ) :
    ∫ x, (∑ k ∈ s, b k * ψ k x) ^ 2 ∂densLaw f ≤ F * ∑ k ∈ s, b k ^ 2 := by
  have := unitVol_isProb
  have := h.prob
  have hc : Continuous fun x => ∑ k ∈ s, b k * ψ k x :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (hψ.cont k)
  have h1 := ((goodKernel_cosKer 0).data h hF).integral_le
    (FrequencyRule.cont_memLp hc).integrable_sq fun _ => sq_nonneg _
  rw [← unit_int, ortho_sq (fun k _ => hψ.cont k) (fun j _ k _ => hψ.ortho j k)] at h1
  exact h1

theorem one_second (k : ℕ) : ∫ x, ψ k x ^ 2 ∂densLaw f ≤ F := by
  simpa using comb_second hψ h hF {k} fun _ => 1

theorem centered (k : ℕ) : ∫ y, (ψ k y - sc ψ f k) ∂densLaw f = 0 ∧
    ∫ y, (ψ k y - sc ψ f k) ^ 2 ∂densLaw f ≤ F := by
  have := h.prob
  have i1 := cont_int_law h (hψ.cont k)
  have i2 : Integrable (fun x => ψ k x ^ 2) (densLaw f) := cont_int_law h ((hψ.cont k).pow 2)
  have e0 : ∫ x, ψ k x ∂densLaw f = sc ψ f k := law_int h
  constructor
  · rw [integral_sub i1 (integrable_const _), e0]; simp
  have : ∀ x, (ψ k x - sc ψ f k) ^ 2 = ψ k x ^ 2 - (2 * sc ψ f k * ψ k x - sc ψ f k ^ 2) :=
    fun x => by ring
  simp_rw [this]
  have i3 : Integrable (fun x => 2 * sc ψ f k * ψ k x) (densLaw f) := i1.const_mul _
  have i4 : Integrable (fun x => 2 * sc ψ f k * ψ k x - sc ψ f k ^ 2) (densLaw f) :=
    i3.sub (integrable_const _)
  rw [integral_sub i2 i4, integral_sub i3 (integrable_const _), integral_const_mul, e0]
  have h3 := one_second hψ h hF k
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg (sc ψ f k)]

theorem dker_second (hF0 : 0 ≤ F) (s : Finset ℕ) :
    MemLp (Function.uncurry (dker ψ f s)) 2 ((densLaw f).prod (densLaw f)) ∧
    (∀ y, ∫ x, dker ψ f s x y ∂densLaw f = 0) ∧
    ∫ z, dker ψ f s z.1 z.2 ^ 2 ∂((densLaw f).prod (densLaw f)) ≤ F ^ 2 * s.card := by
  have := h.prob
  have hc := hψ.cont
  have hcont : Continuous (Function.uncurry (dker ψ f s)) := by
    unfold dker Function.uncurry; fun_prop
  have hu (k : ℕ) : MemLp (fun x => ψ k x - sc ψ f k) 2 (densLaw f) := by
    have hk : Continuous fun x => ψ k x - sc ψ f k := by fun_prop
    exact (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mpr (cont_int_law h (hk.pow 2))
  have hL : MemLp (Function.uncurry (dker ψ f s)) 2 ((densLaw f).prod (densLaw f)) := by
    have hk (k : ℕ) : MemLp (fun z : ℝ × ℝ => (ψ k z.1 - sc ψ f k) * (ψ k z.2 - sc ψ f k)) 2
        ((densLaw f).prod (densLaw f)) := by
      have hz : Continuous fun z : ℝ × ℝ => (ψ k z.1 - sc ψ f k) * (ψ k z.2 - sc ψ f k) := by fun_prop
      refine (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr ?_
      simpa only [mul_pow] using (hu k).integrable_sq.mul_prod (hu k).integrable_sq
    exact memLp_finsetSum s fun k _ => hk k
  have hi (k : ℕ) : Integrable (fun x => ψ k x - sc ψ f k) (densLaw f) :=
    (cont_int_law h (hψ.cont k)).sub (integrable_const _)
  have hz (y : ℝ) : ∫ x, dker ψ f s x y ∂densLaw f = 0 := by
    unfold dker
    rw [integral_finsetSum _ fun k _ => (hi k).mul_const _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_mul_const, (centered hψ h hF k).1, zero_mul]
  refine ⟨hL, hz, ?_⟩
  change ∫ z, Function.uncurry (dker ψ f s) z ^ 2 ∂((densLaw f).prod (densLaw f)) ≤ _
  rw [integral_prod_symm _ hL.integrable_sq]
  have h1 (y : ℝ) : ∫ x, dker ψ f s x y ^ 2 ∂densLaw f ≤
      F * ∑ k ∈ s, (ψ k y - sc ψ f k) ^ 2 := by
    let g (x : ℝ) := ∑ k ∈ s, (ψ k y - sc ψ f k) * ψ k x
    let a := ∑ k ∈ s, (ψ k y - sc ψ f k) * sc ψ f k
    have hg : Continuous g := by unfold g; fun_prop
    have e (x : ℝ) : dker ψ f s x y = g x - a := by
      simp only [dker, g, a, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hz := hz y
    simp_rw [e] at hz ⊢
    have i1 := cont_int_law h hg
    have i2 : Integrable (fun x => g x ^ 2) (densLaw f) := cont_int_law h (hg.pow 2)
    rw [integral_sub i1 (integrable_const _)] at hz
    simp only [integral_const, probReal_univ, one_smul] at hz
    have e2 : ∫ x, (g x - a) ^ 2 ∂densLaw f = ∫ x, g x ^ 2 ∂densLaw f - a ^ 2 := by
      have : ∀ x, (g x - a) ^ 2 = g x ^ 2 - (2 * a * g x - a ^ 2) := fun x => by ring
      simp_rw [this]
      have i3 : Integrable (fun x => 2 * a * g x) (densLaw f) := i1.const_mul _
      have i4 : Integrable (fun x => 2 * a * g x - a ^ 2) (densLaw f) := i3.sub (integrable_const _)
      rw [integral_sub i2 i4, integral_sub i3 (integrable_const _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      rw [show ∫ x, g x ∂densLaw f = a by linarith]; ring
    rw [e2]
    linarith [sq_nonneg a, comb_second hψ h hF s fun k => ψ k y - sc ψ f k]
  have hd (k : ℕ) : Integrable (fun y => (ψ k y - sc ψ f k) ^ 2) (densLaw f) := (hu k).integrable_sq
  have h2 : Integrable (fun y => ∫ x, dker ψ f s x y ^ 2 ∂densLaw f) (densLaw f) :=
    hL.integrable_sq.integral_prod_right
  refine (integral_mono h2 ((integrable_finsetSum _ fun k _ => hd k).const_mul F) h1).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hd k]
  have h4 := Finset.sum_le_card_nsmul s _ F fun k _ => (centered hψ h hF k).2
  rw [nsmul_eq_mul] at h4
  calc _ ≤ F * (s.card * F) := mul_le_mul_of_nonneg_left h4 hF0
    _ = _ := by ring

theorem dg_sq (hF0 : 0 ≤ F) (hn : 2 ≤ n) (s : Finset ℕ) :
    Integrable (fun X : Fin n → ℝ => (∑ k ∈ s, dg ψ f X k) ^ 2) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, (∑ k ∈ s, dg ψ f X k) ^ 2 ∂sampleLaw f n ≤ 4 * F ^ 2 * s.card / (n:ℝ)^2 := by
  have := h.prob
  obtain ⟨h1, h2, h3⟩ := dker_second hψ h hF hF0 s
  have h2' (x : ℝ) : ∫ y, dker ψ f s x y ∂densLaw f = 0 := by
    rw [← h2 x]
    exact integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ => by ring)
  simp only [dg_sum]
  refine ⟨(pairMean_sq_le hn h1 (ae_of_all _ h2) (ae_of_all _ h2')).1,
    (pairMean_sq_le' hn h1 (ae_of_all _ h2) (ae_of_all _ h2')).trans ?_⟩
  calc _ ≤ 4 * (F ^ 2 * s.card) / (n:ℝ)^2 := by gcongr
    _ = _ := by ring

theorem emp_sq (hn : 0 < n) (k : ℕ) :
    Integrable (fun X : Fin n → ℝ => (emp ψ X k - sc ψ f k) ^ 2) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, (emp ψ X k - sc ψ f k) ^ 2 ∂sampleLaw f n ≤ F / n := by
  have := h.prob
  have e (X : Fin n → ℝ) : emp ψ X k - sc ψ f k = devMean (densLaw f) (ψ k) X := by
    rw [devMean, law_int h]; rfl
  simp only [e]
  have hL : MemLp (ψ k) 2 (densLaw f) :=
    (memLp_two_iff_integrable_sq (hψ.cont k).aestronglyMeasurable).mpr
      (cont_int_law h ((hψ.cont k).pow 2))
  obtain ⟨h1, h2⟩ := devMean_sq_le hn hL
  refine ⟨h1, h2.trans ?_⟩
  have := one_second hψ h hF k
  gcongr

theorem emp_sum (hn : 0 < n) (m : ℕ) :
    Integrable (fun X : Fin n → ℝ => ∑ k ∈ Finset.Icc 1 m, (emp ψ X k - sc ψ f k) ^ 2)
      (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, ∑ k ∈ Finset.Icc 1 m, (emp ψ X k - sc ψ f k) ^ 2 ∂sampleLaw f n ≤ m * F / n := by
  refine ⟨integrable_finsetSum _ fun k _ => (emp_sq hψ h hF hn k).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => (emp_sq hψ h hF hn k).1]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => (emp_sq hψ h hF hn k).2).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_assoc]

end moments

/-! ### One sample -/

theorem slope_err (hψ : System ψ d C) {q b : ℕ} (hqb : q ≤ b)
    (hB : ∀ t : ℕ → ℝ, ∫ x in (0:ℝ)..1, slopeOf ψ b t x ^ 2 ≤ C * b ^ 2 * ∑ k ∈ Finset.Icc 1 b, t k ^ 2)
    (X : Fin n → ℝ) : sqDist (slopeOf ψ q (emp ψ X)) (slopeOf ψ b (sc ψ f)) ≤ C * b ^ 2 *
      (∑ k ∈ Finset.Icc 1 b, (emp ψ X k - sc ψ f k) ^ 2 + ∑ k ∈ Finset.Ioc q b, sc ψ f k ^ 2) := by
  have e : slopeOf ψ q (emp ψ X) = slopeOf ψ b fun k => if k ≤ q then emp ψ X k else 0 := by
    funext x
    rw [slopeOf, slopeOf, sum_split _ hqb, Finset.sum_eq_zero (s := Finset.Ioc q b), add_zero]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left (Finset.mem_Icc.mp hk).2]
    · intro k hk
      rw [ite_eq_right (Finset.mem_Ioc.mp hk).1.not_ge, zero_mul]
  rw [e, System.slope_dist]
  refine (hB _).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hψ.nonneg (sq_nonneg _)))
  rw [sum_split _ hqb]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [sum_split _ hqb]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (Finset.mem_Icc.mp hk).2]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (Finset.mem_Ioc.mp hk).1.not_ge]; ring

/-! ### Consistency -/

/-- m minimizes the criterion over the levels up to K_n, or at least does as well as those from j₀ on. -/
def Chosen (ψ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℕ) (m : ∀ n : ℕ, (Fin n → ℝ) → ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ K n ∧
    ∀ j, j₀ ≤ j → j ≤ K n → crit ψ (m n X) X ≤ crit ψ j X

set_option maxHeartbeats 1000000 in
/-- **The slope of an orthonormal series with the level from cross-validation is consistent in
probability**, for every density in H¹[0,1]. -/
theorem series_consistent (hψ : System ψ d C) (h : H1Density f) {j₀ : ℕ} {K : ℕ → ℕ} {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hK : ∀ᶠ n : ℕ in atTop, c₀ * cbrt n ≤ K n ∧ (K n : ℝ) ≤ C₀ * cbrt n)
    {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hm : Chosen ψ f j₀ K m) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < sqDist (slopeOf ψ (m n X) (emp ψ X)) (deriv f)}) atTop (𝓝 0) := by
  have hprob := sampleLaw_prob h
  obtain ⟨F₀, hF₀⟩ := density_bound h
  let F := max F₀ 1
  have hF1 : 1 ≤ F := le_max_right _ _
  have hF0 : 0 ≤ F := by linarith
  have hF : ∀ x, ext f x ≤ F := fun x => (hF₀ x).trans (le_max_left _ _)
  have hC := hψ.nonneg
  let M := |C₀| + 1
  have hM : 1 ≤ M := by simp only [M]; linarith [abs_nonneg C₀]
  have hCM : C₀ ≤ M := by simp only [M]; linarith [le_abs_self C₀]
  obtain ⟨r, hr0, hrt, hr⟩ := hψ.tail_small h
  let ρ (b : ℕ) := sqDist (slopeOf ψ b (sc ψ f)) (deriv f)
  have hρ : Tendsto ρ atTop (𝓝 0) := hψ.slope_lim h
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- The constants.
  let κ := min (min 1 c₀) (δ * η / (8 * (C * F + 1)))
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hκc : κ ≤ c₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hκ2 : 2 * C * F * κ ≤ δ * η / 4 := by
    have h1 : κ ≤ δ * η / (8 * (C * F + 1)) := min_le_right _ _
    calc _ ≤ 2 * (C * F + 1) * κ := by nlinarith
      _ ≤ 2 * (C * F + 1) * (δ * η / (8 * (C * F + 1))) := by gcongr
      _ = _ := by
        have : C * F + 1 ≠ 0 := by positivity
        field_simp; ring
  let D₁ := 5 + F * M
  let D₂ := 44 * C * F ^ 2 + 2
  let G := 4 * F ^ 2 * M * (M + 2)
  have hD₁ : 0 < D₁ := by positivity
  have hD₂ : 0 < D₂ := by positivity
  let ε := min (min (κ/4) (κ * δ / (4 * D₁))) (δ * η / (4 * D₂))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ κ/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε * D₁ ≤ κ * (δ / 4) := by
    have h1 : ε ≤ κ * δ / (4 * D₁) := (min_le_left _ _).trans (min_le_right _ _)
    calc _ ≤ κ * δ / (4 * D₁) * D₁ := by gcongr
      _ = _ := by field_simp [hD₁.ne']
  have hε3 : ε * D₂ ≤ δ * η / 4 := by
    have h1 : ε ≤ δ * η / (4 * D₂) := min_le_right _ _
    calc _ ≤ δ * η / (4 * D₂) * D₂ := by gcongr
      _ = _ := by field_simp [hD₂.ne']
  let a₀ (n : ℕ) : ℕ := ⌈ε * cbrt n⌉₊
  let b₀ (n : ℕ) : ℕ := ⌊κ * cbrt n⌋₊
  have hT := FrequencyRule.cbrt_tendsto
  have hat : Tendsto a₀ atTop atTop := tendsto_nat_ceil_atTop.comp (hT.const_mul_atTop hε)
  have hbt : Tendsto b₀ atTop atTop := tendsto_nat_floor_atTop.comp (hT.const_mul_atTop hκ)
  have hST : Tendsto (fun n : ℕ => G / (ε * √(cbrt n))) atTop (𝓝 0) :=
    ((Real.tendsto_sqrt_atTop.comp hT).const_mul_atTop hε).const_div_atTop _
  have hr1 : Tendsto (fun n => (1 + 1/ε) * (r (a₀ n) / ε^2)) atTop (𝓝 0) := by
    simpa using ((hrt.comp hat).div_const (ε^2)).const_mul (1 + 1/ε)
  have hr2 : Tendsto (fun n => 2 * C * (r (a₀ n) / ε^2)) atTop (𝓝 0) := by
    simpa using ((hrt.comp hat).div_const (ε^2)).const_mul (2 * C)
  have hr3 : Tendsto (fun n => 2 * ρ (b₀ n)) atTop (𝓝 0) := by
    simpa using (hρ.comp hbt).const_mul 2
  refine eventually_atTop.mp ?_
  filter_upwards [hm, hK, hT.eventually_ge_atTop (2/ε), eventually_ge_atTop 2,
    hST.eventually_lt_const hε, hr1.eventually_lt_const hε, hr2.eventually_lt_const hε,
    hr3.eventually_lt_const hε, hat.eventually hr, hbt.eventually hψ.bernstein,
    hat.eventually_ge_atTop j₀] with n hmn hKn hTε hn hs1 hs2 hs3 hs4 hra hB haj
  set μ := sampleLaw f n
  set T := cbrt n with hTd
  set a := a₀ n with ha
  set L := K n with hL
  set b := b₀ n with hb
  have hT1 : 1 ≤ T := cbrt_ge_one (by omega)
  have hT0 : 0 < T := by linarith
  have hnT : (n:ℝ) = T ^ 3 := cbrt_cube n
  have hn0 : (0:ℝ) < n := by rw [hnT]; positivity
  have h2T : 2 ≤ ε * T := by rwa [div_le_iff₀ hε, mul_comm] at hTε
  have ha1 : ε * T ≤ a := Nat.le_ceil _
  have ha2 : (a:ℝ) ≤ 2 * ε * T := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ ε * T)
    change (a:ℝ) < _ at this
    linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hLT : (L:ℝ) ≤ M * T := hKn.2.trans (by gcongr)
  have hab : a ≤ b := by
    refine Nat.le_floor (ha2.trans ?_)
    gcongr; linarith
  have hbT : (b:ℝ) ≤ κ * T := Nat.floor_le (by positivity)
  have hbL : b ≤ L := by
    have h1 : (b:ℝ) ≤ L := hbT.trans (le_trans (by gcongr) hKn.1)
    exact_mod_cast h1
  have haL : a ≤ L := hab.trans hbL
  -- The random terms.
  let e (X : Fin n → ℝ) (k : ℕ) := emp ψ X k - sc ψ f k
  let l := √T
  have hl : 0 < l := Real.sqrt_pos.mpr hT0
  have hl1 : 1 ≤ l := Real.one_le_sqrt.mpr hT1
  have hll : l * l = T := Real.mul_self_sqrt hT0.le
  let A (j : ℕ) (X : Fin n → ℝ) := ∑ k ∈ Finset.Icc 1 j, e X k ^ 2
  let R (X : Fin n → ℝ) := ∑ i ∈ Finset.range L,
    ((∑ k ∈ Finset.Icc 1 i, dg ψ f X k) ^ 2 / l + (l+1) * dg ψ f X (i+1) ^ 2)
  let Q (X : Fin n → ℝ) := ∑ k ∈ Finset.Icc 1 a, (4 * e X k ^ 2 + n * dg ψ f X k ^ 2 + 1/n)
  have iA (j : ℕ) : Integrable (A j) μ ∧ ∫ X, A j X ∂μ ≤ j * F / n :=
    emp_sum hψ h hF (by omega : 0 < n) j
  have d1 (k : ℕ) : Integrable (fun X : Fin n → ℝ => dg ψ f X k ^ 2) μ ∧
      ∫ X : Fin n → ℝ, dg ψ f X k ^ 2 ∂μ ≤ 4 * F ^ 2 / (n:ℝ)^2 := by
    simpa using dg_sq hψ h hF hF0 hn {k}
  have iR : Integrable R μ ∧ ∫ X, R X ∂μ ≤ G * T * l / (n:ℝ)^2 := by
    have j (i : ℕ) := dg_sq hψ h hF hF0 hn (Finset.Icc 1 i)
    have t (i : ℕ) : Integrable (fun X : Fin n → ℝ => (∑ k ∈ Finset.Icc 1 i, dg ψ f X k) ^ 2 / l +
        (l+1) * dg ψ f X (i+1) ^ 2) μ := ((j i).1.div_const _).add ((d1 (i+1)).1.const_mul _)
    refine ⟨integrable_finsetSum _ fun i _ => t i, ?_⟩
    simp only [R]
    rw [integral_finsetSum _ fun i _ => t i]
    have hb (i : ℕ) (hi : i ∈ Finset.range L) : ∫ X : Fin n → ℝ,
        ((∑ k ∈ Finset.Icc 1 i, dg ψ f X k) ^ 2 / l + (l+1) * dg ψ f X (i+1) ^ 2) ∂μ ≤
        4 * F ^ 2 * (M + 2) * l / (n:ℝ)^2 := by
      rw [integral_add ((j i).1.div_const _) ((d1 (i+1)).1.const_mul _), integral_div,
        integral_const_mul]
      have h1 := (j i).2
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      have h2 : (i:ℝ) ≤ M * T := le_trans (by exact_mod_cast (Finset.mem_range.mp hi).le) hLT
      have h3 := (d1 (i+1)).2
      calc _ ≤ 4 * F ^ 2 * (M * T) / (n:ℝ)^2 / l + (l + l) * (4 * F ^ 2 / (n:ℝ)^2) := by
            gcongr
            · exact h1.trans (by gcongr)
        _ = _ := by rw [← hll]; field_simp; ring
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    calc _ ≤ M * T * (4 * F ^ 2 * (M + 2) * l / (n:ℝ)^2) := by gcongr
      _ = _ := by simp only [G]; ring
  have iQ : Integrable Q μ ∧ ∫ X, Q X ∂μ ≤ a * (9 * F ^ 2 / n) := by
    have t (k : ℕ) : Integrable (fun X : Fin n → ℝ => 4 * e X k ^ 2 + n * dg ψ f X k ^ 2) μ :=
      ((emp_sq hψ h hF (by omega) k).1.const_mul 4).add ((d1 k).1.const_mul _)
    have t' (k : ℕ) : Integrable (fun X : Fin n → ℝ =>
        4 * e X k ^ 2 + n * dg ψ f X k ^ 2 + 1/n) μ := (t k).add (integrable_const _)
    refine ⟨integrable_finsetSum _ fun k _ => t' k, ?_⟩
    simp only [Q]
    rw [integral_finsetSum _ fun k _ => t' k]
    have hb (k : ℕ) (_ : k ∈ Finset.Icc 1 a) : ∫ X : Fin n → ℝ,
        (4 * e X k ^ 2 + n * dg ψ f X k ^ 2 + 1/n) ∂μ ≤ 9 * F ^ 2 / n := by
      rw [integral_add (t k) (integrable_const _), integral_add
        ((emp_sq hψ h hF (by omega) k).1.const_mul 4) ((d1 k).1.const_mul _), integral_const_mul,
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      have h1 := (emp_sq hψ h hF (by omega : 0 < n) k).2
      have h2 := (d1 k).2
      calc _ ≤ 4 * (F / (n:ℝ)) + n * (4 * F ^ 2 / (n:ℝ)^2) + 1 / n := by gcongr
        _ = (4 * F + 4 * F ^ 2 + 1) / n := by field_simp
        _ ≤ _ := by gcongr; nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hA0 (j X) : 0 ≤ A j X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR0 (X) : 0 ≤ R X := Finset.sum_nonneg fun _ _ => by positivity
  have hQ0 (X) : 0 ≤ Q X := Finset.sum_nonneg fun _ _ => by positivity
  -- The bounds for the level and for the error.
  let Y (X : Fin n → ℝ) := 4 * ε + ε * (n / T) * A L X + (n:ℝ)^2 / (ε * T^2) * R X
  let W (X : Fin n → ℝ) := 2 * C * (κ * T)^2 * (A b X + (2 * a / n + Q X)) + 2 * ε
  have hW0 (X) : 0 ≤ W X := by
    have := hA0 b X
    have := hQ0 X
    positivity
  have hY0 (X) : 0 ≤ Y X := by
    have := hA0 L X
    have := hR0 X
    positivity
  have iY1 : Integrable (fun X => 4 * ε + ε * (n / T) * A L X) μ :=
    (integrable_const _).add ((iA L).1.const_mul _)
  have iY : Integrable Y μ := iY1.add (iR.1.const_mul _)
  have iW1 : Integrable (fun X => 2 * a / n + Q X) μ := (integrable_const _).add iQ.1
  have iW2 : Integrable (fun X => 2 * C * (κ * T)^2 * (A b X + (2 * a / n + Q X))) μ :=
    ((iA b).1.add iW1).const_mul _
  have iW : Integrable W μ := iW2.add (integrable_const _)
  have mY : ∫ X, Y X ∂μ ≤ ε * D₁ := by
    simp only [Y]
    rw [integral_add iY1 (iR.1.const_mul _),
      integral_add (integrable_const _) ((iA L).1.const_mul _)]
    simp only [integral_const, integral_const_mul, probReal_univ, one_smul]
    have h1 : ε * (n / T) * ∫ X, A L X ∂μ ≤ ε * (F * M) := by
      calc _ ≤ ε * (n / T) * (M * T * F / n) := by
            gcongr; exact (iA L).2.trans (by gcongr)
        _ = _ := by field_simp
    have h2 : (n:ℝ)^2 / (ε * T^2) * ∫ X, R X ∂μ ≤ G / (ε * l) := by
      calc _ ≤ (n:ℝ)^2 / (ε * T^2) * (G * T * l / (n:ℝ)^2) := by gcongr; exact iR.2
        _ = _ := by rw [← hll]; field_simp
    change G / (ε * l) < ε at hs1
    simp only [D₁]
    linarith
  have mW : ∫ X, W X ∂μ ≤ 2 * C * F * κ + ε * D₂ := by
    simp only [W]
    rw [integral_add iW2 (integrable_const _), integral_const_mul, integral_add (iA b).1 iW1,
      integral_add (integrable_const _) iQ.1]
    simp only [integral_const, probReal_univ, one_smul]
    have h1 : 2 * C * (κ * T)^2 * (∫ X, A b X ∂μ + (2 * a / n + ∫ X, Q X ∂μ)) ≤
        2 * C * κ^2 * (κ * F + (4 * ε + 18 * F ^ 2 * ε)) := by
      calc _ ≤ 2 * C * (κ * T)^2 * (κ * T * F / n + (2 * (2 * ε * T) / n +
            2 * ε * T * (9 * F ^ 2 / n))) := by
            gcongr
            · exact (iA b).2.trans (by gcongr)
            · exact iQ.2.trans (by gcongr)
        _ = _ := by rw [hnT]; field_simp; ring
    have h2 : 2 * C * κ^2 * (κ * F + (4 * ε + 18 * F ^ 2 * ε)) ≤
        2 * C * 1 * (κ * F + (4 * F ^ 2 * ε + 18 * F ^ 2 * ε)) := by
      have k1 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ.le hκ1
      have k2 : 4 * ε ≤ 4 * F ^ 2 * ε := by nlinarith [one_le_pow₀ hF1 (n := 2)]
      gcongr
    simp only [D₂]
    linarith
  -- One sample.
  have hsub : ∀ᵐ X ∂μ, η < sqDist (slopeOf ψ (m n X) (emp ψ X)) (deriv f) →
      κ ≤ Y X ∨ η ≤ W X := by
    filter_upwards [hmn] with X hX hlt
    obtain ⟨hmL, hmin⟩ := hX
    have hmin := hmin a haj haL
    set q := m n X
    by_contra hcon
    obtain ⟨hYκ, hWη⟩ := not_or.mp hcon
    rw [not_le] at hYκ hWη
    have hU := sq_split (ψ := ψ) (f := f) hn X
    have hra' : r a / (a:ℝ)^2 ≤ r a / (ε * T)^2 := by have := hr0 a; gcongr
    have hQ' : 0 ≤ 2 * a / n + Q X := by have := hQ0 X; positivity
    have key : q ≤ b ∧ ∑ k ∈ Finset.Ioc q b, sc ψ f k ^ 2 ≤ 2 * a / n + Q X + r a / (ε * T)^2 := by
      rcases le_total q a with hqa | hqa
      · refine ⟨hqa.trans hab, ?_⟩
        have h1 := level_low (d := e X) hn0 hU hqa hmin
        rw [← Finset.sum_Ioc_consecutive _ hqa hab]
        exact add_le_add h1 ((hra b hab).trans hra')
      · have hqb : q ≤ b := by
          have hx : 0 < ε * T / n := by positivity
          have h1 := level_high (d := e X) hε hx hU hqa hmL
            (fun i hi => walk_sq (dg ψ f X) hl hi) hmin
          have h2 := (hra L haL).trans hra'
          have h3 : ((q:ℝ) - a) / T ≤ Y X - 2 * ε := by
            have e1 : ((q:ℝ) - a) / T = (n / T) * ((q - a) / n) := by field_simp
            rw [e1]
            refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n:ℝ) / T)).trans ?_
            have h4 : (n / T) * ((1 + 1/ε) * ∑ k ∈ Finset.Ioc a L, sc ψ f k ^ 2) ≤ ε := by
              calc _ ≤ (n / T) * ((1 + 1/ε) * (r a / (ε * T)^2)) := by gcongr
                _ = (1 + 1/ε) * (r a / ε^2) := by rw [hnT]; field_simp
                _ ≤ ε := hs2.le
            have h5 : (n / T) * (ε * T / n + R X / (ε * T / n)) =
                ε + (n:ℝ)^2 / (ε * T^2) * R X := by field_simp
            change (n / T) * ((1 + 1/ε) * ∑ k ∈ Finset.Ioc a L, sc ψ f k ^ 2 + ε * A L X +
              (ε * T / n + R X / (ε * T / n))) ≤ _
            rw [mul_add, mul_add, h5]
            simp only [Y]
            have h6 : (n:ℝ) / T * (ε * A L X) = ε * (n / T) * A L X := by ring
            linarith
          refine Nat.le_floor ?_
          rw [div_le_iff₀ hT0] at h3
          have h7 : (Y X - 2 * ε) * T ≤ (κ - 2 * ε) * T := by gcongr
          change (q:ℝ) ≤ κ * T
          linarith
        refine ⟨hqb, ?_⟩
        have h1 : ∑ k ∈ Finset.Ioc q b, sc ψ f k ^ 2 ≤ ∑ k ∈ Finset.Ioc a b, sc ψ f k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left hqa)
            fun _ _ _ => sq_nonneg _
        linarith [(hra b hab).trans hra']
    have k1 := slope_err (f := f) hψ key.1 hB X
    have k2 := sqDist_tri (hψ.slope_memLp q (emp ψ X)) (hψ.slope_memLp b (sc ψ f)) (deriv_memLp h)
    have k3 : C * (b:ℝ) ^ 2 * (A b X + ∑ k ∈ Finset.Ioc q b, sc ψ f k ^ 2) ≤
        C * (κ * T) ^ 2 * (A b X + (2 * a / n + Q X + r a / (ε * T)^2)) := by
      have := hA0 b X
      have : 0 ≤ ∑ k ∈ Finset.Ioc q b, sc ψ f k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      gcongr
      exact key.2
    have k4 : 2 * (C * (κ * T) ^ 2 * (r a / (ε * T)^2)) ≤ ε := by
      have e1 : 2 * (C * (κ * T) ^ 2 * (r a / (ε * T)^2)) = κ ^ 2 * (2 * C * (r a / ε^2)) := by
        field_simp
      have e2 : 0 ≤ 2 * C * (r a / ε^2) := by have := hr0 a; positivity
      rw [e1]
      exact (mul_le_of_le_one_left e2 (pow_le_one₀ hκ.le hκ1)).trans hs3.le
    change _ ≤ C * (b:ℝ) ^ 2 * (A b X + _) at k1
    change _ ≤ _ + 2 * ρ b at k2
    have k5 : W X = 2 * (C * (κ * T) ^ 2 * (A b X + (2 * a / n + Q X))) + 2 * ε := by
      simp only [W]; ring
    have k6 : C * (κ * T) ^ 2 * (A b X + (2 * a / n + Q X + r a / (ε * T)^2)) =
        C * (κ * T) ^ 2 * (A b X + (2 * a / n + Q X)) + C * (κ * T) ^ 2 * (r a / (ε * T)^2) := by ring
    linarith
  have m1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hY0) iY κ
  have m2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hW0) iW η
  have m3 : μ.real {X | η < sqDist (slopeOf ψ (m n X) (emp ψ X)) (deriv f)} ≤
      μ.real ({X | κ ≤ Y X} ∪ {X | η ≤ W X}) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have m4 := measureReal_union_le (μ := μ) {X | κ ≤ Y X} {X | η ≤ W X}
  have m5 : μ.real {X | κ ≤ Y X} ≤ δ / 4 := le_of_mul_le_mul_left (m1.trans (mY.trans hε2)) hκ
  have m6 : μ.real {X | η ≤ W X} ≤ δ / 2 := by
    refine le_of_mul_le_mul_left (m2.trans (mW.trans ?_)) hη
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

end OracleCount.SlopeSeries
