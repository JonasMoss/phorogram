module

public import SlopeRule.InProb

/-! # The cosine series with a level from the data

`levelCrit m X` is the unbiased estimate of the squared error of the cosine series with m
frequencies, up to a constant. `level_consistent`: if m̂ minimizes it over 1 ≤ m ≤ n^{1/3}, the slope
of the series with m̂ frequencies is consistent in probability for every density in H¹[0,1]. So
`fit_prob` applies (`level_program`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f : ℝ → ℝ} {n m M K : ℕ}

/-- The estimate of the squared coefficient of frequency k from pairs of distinct observations. -/
def coefSq {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ := pairMean (fun x y => cosB k x * cosB k y) X

/-- **The criterion for the level.** -/
def levelCrit {n : ℕ} (m : ℕ) (X : Fin n → ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 m, (1/(n:ℝ) - coefSq X k)

/-! ### Sums -/

theorem sum_split (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Finset.Icc 1 b, g k = ∑ k ∈ Finset.Icc 1 a, g k + ∑ k ∈ Finset.Ioc a b, g k := by
  have e (c : ℕ) : Finset.Icc 1 c = Finset.Ioc 0 c := by ext; simp; omega
  rw [e, e, Finset.sum_Ioc_consecutive g (Nat.zero_le a) h]

/-- The squares of the partial sums, all at once. -/
theorem walk_sq (V : ℕ → ℝ) {l : ℝ} (hl : 0 < l) (hm : m ≤ K) :
    (∑ k ∈ Finset.Icc 1 m, V k) ^ 2 ≤
      ∑ i ∈ Finset.range K, ((∑ k ∈ Finset.Icc 1 i, V k) ^ 2 / l + (l+1) * V (i+1) ^ 2) := by
  have h : (∑ k ∈ Finset.Icc 1 m, V k) ^ 2 ≤
      ∑ i ∈ Finset.range m, ((∑ k ∈ Finset.Icc 1 i, V k) ^ 2 / l + (l+1) * V (i+1) ^ 2) := by
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
      set S := ∑ k ∈ Finset.Icc 1 m, V k
      have h1 : 0 ≤ (S - l * V (m+1)) ^ 2 / l := by positivity
      have h2 : (S - l * V (m+1)) ^ 2 / l = S ^ 2 / l + l * V (m+1) ^ 2 - 2 * S * V (m+1) := by
        field_simp; ring
      nlinarith
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hm) fun _ _ _ => by positivity)

/-! ### One sample -/

/-- If the level is too low, it misses little. -/
theorem level_low {c d V U : ℕ → ℝ} {N : ℝ} (hN : 0 < N) {m m₀ : ℕ}
    (hU : ∀ k, U k = c k ^ 2 + 2 * c k * d k + V k) (h : m ≤ m₀)
    (hmin : ∑ k ∈ Finset.Icc 1 m, (1/N - U k) ≤ ∑ k ∈ Finset.Icc 1 m₀, (1/N - U k)) :
    ∑ k ∈ Finset.Ioc m m₀, c k ^ 2 ≤ 2 * m₀ / N +
      ∑ k ∈ Finset.Icc 1 m₀, (4 * d k ^ 2 + N * V k ^ 2 + 1/N) := by
  rw [sum_split _ h] at hmin
  have h0 : 0 ≤ ∑ k ∈ Finset.Ioc m m₀, (1/N - U k) := by linarith
  have h1 (k : ℕ) : c k ^ 2 ≤ 2/N - 2 * (1/N - U k) + (4 * d k ^ 2 + N * V k ^ 2 + 1/N) := by
    have k1 : 0 ≤ 1/N * (N * V k + 1) ^ 2 := by positivity
    have k2 : 1/N * (N * V k + 1) ^ 2 = N * V k ^ 2 + 2 * V k + 1/N := by field_simp; ring
    have k3 : (2:ℝ)/N = 2 * (1/N) := by ring
    rw [hU, k3]
    nlinarith [sq_nonneg (c k + 2 * d k)]
  have h2 : 0 ≤ ∑ k ∈ Finset.Icc 1 m, (4 * d k ^ 2 + N * V k ^ 2 + 1/N) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h3 : ∑ k ∈ Finset.Ioc m m₀, (2:ℝ)/N ≤ 2 * m₀ / N := by
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have : ((m₀ - m : ℕ):ℝ) ≤ m₀ := by exact_mod_cast Nat.sub_le _ _
    calc _ ≤ (m₀:ℝ) * (2/N) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_split _ h]
  linarith

/-- The level is not much too high. -/
theorem level_high {c d V U : ℕ → ℝ} {N ε x R : ℝ} (hε : 0 < ε) (hx : 0 < x) {m m₀ : ℕ}
    (hU : ∀ k, U k = c k ^ 2 + 2 * c k * d k + V k) (h : m₀ ≤ m) (hm : m ≤ K)
    (hR : ∀ i ≤ K, (∑ k ∈ Finset.Icc 1 i, V k) ^ 2 ≤ R)
    (hmin : ∑ k ∈ Finset.Icc 1 m, (1/N - U k) ≤ ∑ k ∈ Finset.Icc 1 m₀, (1/N - U k)) :
    (m - m₀) / N ≤ (1 + 1/ε) * ∑ k ∈ Finset.Ioc m₀ K, c k ^ 2 +
      ε * ∑ k ∈ Finset.Icc 1 K, d k ^ 2 + (x + R/x) := by
  rw [sum_split _ h, Finset.sum_sub_distrib (s := Finset.Ioc m₀ m), Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, Nat.cast_sub h] at hmin
  have h1 (k : ℕ) : U k ≤ (1 + 1/ε) * c k ^ 2 + ε * d k ^ 2 + V k := by
    have k1 : 0 ≤ 1/ε * (c k - ε * d k) ^ 2 := by positivity
    have k2 : 1/ε * (c k - ε * d k) ^ 2 = 1/ε * c k ^ 2 + ε * d k ^ 2 - 2 * c k * d k := by
      field_simp; ring
    rw [hU]; linarith
  have h2 := Finset.sum_le_sum (s := Finset.Ioc m₀ m) fun k _ => h1 k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 : ∑ k ∈ Finset.Ioc m₀ m, c k ^ 2 ≤ ∑ k ∈ Finset.Ioc m₀ K, c k ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hm) fun _ _ _ => sq_nonneg _
  have h4 : ∑ k ∈ Finset.Ioc m₀ m, d k ^ 2 ≤ ∑ k ∈ Finset.Icc 1 K, d k ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢; omega
  have h5 := sum_split V h
  have h6 : ∑ k ∈ Finset.Ioc m₀ m, V k ≤ x + R/x := by
    set a := ∑ k ∈ Finset.Icc 1 m, V k
    set b := ∑ k ∈ Finset.Icc 1 m₀, V k
    have ha : a ^ 2 ≤ R := hR m hm
    have hb : b ^ 2 ≤ R := hR m₀ (h.trans hm)
    have k1 : 0 ≤ ((a - x) ^ 2 + (b + x) ^ 2) / (2 * x) := by positivity
    have k2 : ((a - x) ^ 2 + (b + x) ^ 2) / (2 * x) = (a ^ 2 + b ^ 2) / (2 * x) + x - (a - b) := by
      field_simp; ring
    have k3 : (a ^ 2 + b ^ 2) / (2 * x) ≤ R / x := by
      rw [div_le_div_iff₀ (by positivity) hx]; nlinarith
    linarith
  have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + 1/ε)
  have h8 := mul_le_mul_of_nonneg_left h4 hε.le
  have e : ((m:ℝ) - m₀) / N = (m - m₀) * (1/N) := by ring
  rw [e]
  linarith

/-! ### Moments -/

/-- The degenerate part of `coefSq`. -/
def degen (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  pairMean (fun x y => (cosB k x - coef f k) * (cosB k y - coef f k)) X

theorem coefSq_split (hn : 2 ≤ n) (X : Fin n → ℝ) (k : ℕ) : coefSq X k =
    coef f k ^ 2 + 2 * coef f k * (empCoef X k - coef f k) + degen f X k := by
  have hn1 : (n:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  simp only [coefSq, degen, pairMean, empCoef]
  set a := coef f k
  have hc : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, a ^ 2 = ((n:ℝ) - 1) * (n * a ^ 2) := by
    have := sum_pairs_fst fun _ : Fin n => a ^ 2
    simpa using this
  have e (x y : ℝ) : (cosB k x - a) * (cosB k y - a) =
      cosB k x * cosB k y - a * cosB k x - a * cosB k y + a ^ 2 := by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_pairs_fst fun i => a * cosB k (X i), sum_pairs_snd fun i => a * cosB k (X i), hc,
    ← Finset.mul_sum]
  field_simp; ring

/-- The kernel of a sum of degenerate parts. -/
def degKer (f : ℝ → ℝ) (s : Finset ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ s, (cosB k x - coef f k) * (cosB k y - coef f k)

theorem degen_sum (s : Finset ℕ) (X : Fin n → ℝ) :
    ∑ k ∈ s, degen f X k = pairMean (degKer f s) X := by
  simp only [degen, pairMean, degKer]
  rw [← Finset.sum_div, Finset.sum_comm]

theorem dev_law (h : H1Density f) (k : ℕ) :
    ∫ y, (cosB k y - coef f k) ∂densLaw f = 0 ∧ ∫ y, (cosB k y - coef f k) ^ 2 ∂densLaw f ≤ 2 := by
  have := h.prob
  have i1 := cont_int_law h (cosB_cont k)
  have i2 : Integrable (fun x => cosB k x ^ 2) (densLaw f) := cont_int_law h ((cosB_cont k).pow 2)
  have e0 : ∫ x, cosB k x ∂densLaw f = coef f k := law_int h
  constructor
  · rw [integral_sub i1 (integrable_const _), e0]; simp
  have : ∀ x, (cosB k x - coef f k) ^ 2 = cosB k x ^ 2 - (2 * coef f k * cosB k x - coef f k ^ 2) :=
    fun x => by ring
  simp_rw [this]
  have i3 : Integrable (fun x => 2 * coef f k * cosB k x) (densLaw f) := i1.const_mul _
  have i4 : Integrable (fun x => 2 * coef f k * cosB k x - coef f k ^ 2) (densLaw f) :=
    i3.sub (integrable_const _)
  rw [integral_sub i2 i4, integral_sub i3 (integrable_const _), integral_const_mul, e0]
  have h3 := integral_mono i2 (integrable_const 2) (cosB_sq k)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h3 ⊢
  nlinarith [sq_nonneg (coef f k)]

theorem degKer_second (h : H1Density f) {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ x, ext f x ≤ F)
    (s : Finset ℕ) : MemLp (Function.uncurry (degKer f s)) 2 ((densLaw f).prod (densLaw f)) ∧
    (∀ y, ∫ x, degKer f s x y ∂densLaw f = 0) ∧
    ∫ z, degKer f s z.1 z.2 ^ 2 ∂((densLaw f).prod (densLaw f)) ≤ 2 * F * s.card := by
  have := h.prob
  have hb (k : ℕ) (x : ℝ) : |cosB k x - coef f k| ≤ 2 + |coef f k| :=
    (abs_sub _ _).trans (by linarith [cosB_abs k x])
  have hcont : Continuous (Function.uncurry (degKer f s)) := by
    unfold degKer Function.uncurry; fun_prop
  have hL : MemLp (Function.uncurry (degKer f s)) 2 ((densLaw f).prod (densLaw f)) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable
      (∑ k ∈ s, (2 + |coef f k|) * (2 + |coef f k|)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Function.uncurry, degKer]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) (by positivity)
  have hi (k : ℕ) : Integrable (fun x => cosB k x - coef f k) (densLaw f) :=
    (cont_int_law h (cosB_cont k)).sub (integrable_const _)
  have hz (y : ℝ) : ∫ x, degKer f s x y ∂densLaw f = 0 := by
    unfold degKer
    rw [integral_finsetSum _ fun k _ => (hi k).mul_const _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_mul_const, (dev_law h k).1, zero_mul]
  refine ⟨hL, hz, ?_⟩
  change ∫ z, Function.uncurry (degKer f s) z ^ 2 ∂((densLaw f).prod (densLaw f)) ≤ _
  rw [integral_prod_symm _ hL.integrable_sq]
  have h1 (y : ℝ) : ∫ x, degKer f s x y ^ 2 ∂densLaw f ≤
      F * ∑ k ∈ s, (cosB k y - coef f k) ^ 2 := by
    let g (x : ℝ) := ∑ k ∈ s, (cosB k y - coef f k) * cosB k x
    let a := ∑ k ∈ s, (cosB k y - coef f k) * coef f k
    have hg : Continuous g := by unfold g; fun_prop
    have e (x : ℝ) : degKer f s x y = g x - a := by
      simp only [degKer, g, a, ← Finset.sum_sub_distrib]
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
    linarith [sq_nonneg a, cos_second h hF s fun k => cosB k y - coef f k]
  have hd (k : ℕ) : Integrable (fun y => (cosB k y - coef f k) ^ 2) (densLaw f) :=
    cont_int_law h (by fun_prop)
  have h2 : Integrable (fun y => ∫ x, degKer f s x y ^ 2 ∂densLaw f) (densLaw f) :=
    hL.integrable_sq.integral_prod_right
  refine (integral_mono h2 ((integrable_finsetSum _ fun k _ => hd k).const_mul F) h1).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hd k]
  have h4 := Finset.sum_le_card_nsmul s _ 2 fun k _ => (dev_law h k).2
  rw [nsmul_eq_mul] at h4
  calc _ ≤ F * (s.card * 2) := mul_le_mul_of_nonneg_left h4 hF0
    _ = _ := by ring

theorem degen_sq (h : H1Density f) {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ x, ext f x ≤ F) (hn : 2 ≤ n)
    (s : Finset ℕ) :
    Integrable (fun X : Fin n → ℝ => (∑ k ∈ s, degen f X k) ^ 2) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, (∑ k ∈ s, degen f X k) ^ 2 ∂sampleLaw f n ≤ 8 * F * s.card / (n:ℝ)^2 := by
  have := h.prob
  obtain ⟨h1, h2, h3⟩ := degKer_second h hF0 hF s
  have h2' (x : ℝ) : ∫ y, degKer f s x y ∂densLaw f = 0 := by
    rw [← h2 x]
    exact integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ => by ring)
  simp only [degen_sum]
  refine ⟨(pairMean_sq_le hn h1 (ae_of_all _ h2) (ae_of_all _ h2')).1,
    (pairMean_sq_le' hn h1 (ae_of_all _ h2) (ae_of_all _ h2')).trans ?_⟩
  calc _ ≤ 4 * (2 * F * s.card) / (n:ℝ)^2 := by gcongr
    _ = _ := by ring

theorem dev_sq (h : H1Density f) (hn : 0 < n) (k : ℕ) :
    Integrable (fun X : Fin n → ℝ => (empCoef X k - coef f k) ^ 2) (sampleLaw f n) ∧
    ∫ X : Fin n → ℝ, (empCoef X k - coef f k) ^ 2 ∂sampleLaw f n ≤ 2 / n := by
  have := h.prob
  simp only [empCoef_dev h]
  obtain ⟨h1, h2⟩ := devMean_sq_le hn (cosB_law h k)
  refine ⟨h1, h2.trans ?_⟩
  have := integral_mono (cosB_law h k).integrable_sq (integrable_const 2) (cosB_sq k)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  gcongr

theorem midTrue_coef {m M : ℕ} (hm : 0 < m) (f : ℝ → ℝ) :
    ∑ k ∈ Finset.Ioc m M, coef f k ^ 2 ≤ midTrue m M f / (m:ℝ)^2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [midTrue, Finset.sum_div]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1 : (m:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ioc.mp hk).1.le
  have h2 : (m:ℝ) ≤ Real.pi * k := by nlinarith [Real.two_le_pi]
  rw [le_div_iff₀ (by positivity), mul_pow _ (coef f k), mul_comm]
  gcongr

theorem midTrue_split (f : ℝ → ℝ) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    midTrue a c f = midTrue a b f + midTrue b c f :=
  (Finset.sum_Ioc_consecutive _ h1 h2).symm

/-! ### Consistency -/

/-- **The slope of the cosine series with the level from the data is consistent in probability**, for
every density in H¹[0,1]. -/
theorem level_consistent (h : H1Density f) {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hm : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ ⌊cbrt n⌋₊ ∧
      ∀ j, 1 ≤ j → j ≤ ⌊cbrt n⌋₊ → levelCrit (m n X) X ≤ levelCrit j X) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < sqDist (cosSlope (m n X) X) (deriv f)}) atTop (𝓝 0) := by
  have hprob := sampleLaw_prob h
  obtain ⟨F₀, hF₀⟩ := density_bound h
  let F := max F₀ 0
  have hF0 : 0 ≤ F := le_max_right _ _
  have hF : ∀ x, ext f x ≤ F := fun x => (hF₀ x).trans (le_max_left _ _)
  let ρ (m : ℕ) := sqDist (lowSlope m f) (deriv f)
  have hρ0 (m : ℕ) : 0 ≤ ρ m := sqDist_nonneg _ _
  have hρ : Tendsto ρ atTop (𝓝 0) := lowSlope_tendsto h
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- The constants.
  let κ := min 1 (δ * η / 160)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ δ * η / 160 := min_le_right _ _
  let C₁ := 1000 + 1000 * F
  have hC₁ : 0 < C₁ := by positivity
  let ε := min (min (κ/4) (κ * δ / 32)) (δ * η / (4 * C₁))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ κ/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ κ * δ / 32 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε * C₁ ≤ δ * η / 4 := by
    have h1 : ε ≤ δ * η / (4 * C₁) := min_le_right _ _
    calc _ ≤ δ * η / (4 * C₁) * C₁ := by gcongr
      _ = _ := by field_simp
  let m₀ (n : ℕ) : ℕ := ⌈ε * cbrt n⌉₊
  let K (n : ℕ) : ℕ := ⌊cbrt n⌋₊
  let k₁ (n : ℕ) : ℕ := ⌊κ * cbrt n⌋₊
  have hT := FrequencyRule.cbrt_tendsto
  have hm0t : Tendsto m₀ atTop atTop := tendsto_nat_ceil_atTop.comp (hT.const_mul_atTop hε)
  have hKt : Tendsto K atTop atTop := tendsto_nat_floor_atTop.comp hT
  have hST : Tendsto (fun n : ℕ => 24 * F / (ε * √(cbrt n))) atTop (𝓝 0) :=
    ((Real.tendsto_sqrt_atTop.comp hT).const_mul_atTop hε).const_div_atTop _
  have hr1 : Tendsto (fun n => (1 + 1/ε) * (ρ (m₀ n) / ε^2)) atTop (𝓝 0) := by
    simpa using ((hρ.comp hm0t).div_const (ε^2)).const_mul (1 + 1/ε)
  refine eventually_atTop.mp ?_
  filter_upwards [hm, hT.eventually_ge_atTop (2/ε), eventually_ge_atTop 2,
    hST.eventually_lt_const hε, hr1.eventually_lt_const hε,
    (hρ.comp hm0t).eventually_lt_const hε, (hρ.comp hKt).eventually_lt_const hε]
    with n hmn hTε hn hs1 hs2 hs3 hs4
  simp only [Function.comp_apply] at hs3 hs4
  set μ := sampleLaw f n
  set T := cbrt n with hTd
  set a := m₀ n with ha
  set L := K n with hL
  set b := k₁ n with hb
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
  have ha0 : 0 < a := by
    have : (0:ℝ) < a := by linarith
    exact_mod_cast this
  have hLT : (L:ℝ) ≤ T := Nat.floor_le hT0.le
  have hab : a ≤ b := by
    refine Nat.le_floor (ha2.trans ?_)
    gcongr; linarith
  have hbL : b ≤ L := Nat.floor_le_floor (mul_le_of_le_one_left hT0.le hκ1)
  have haL : a ≤ L := hab.trans hbL
  have hbT : (b:ℝ) ≤ κ * T := Nat.floor_le (by positivity)
  -- The random terms.
  let e (X : Fin n → ℝ) (k : ℕ) := empCoef X k - coef f k
  let l := √T
  have hl : 0 < l := Real.sqrt_pos.mpr hT0
  have hl1 : 1 ≤ l := Real.one_le_sqrt.mpr hT1
  have hll : l * l = T := Real.mul_self_sqrt hT0.le
  let A (X : Fin n → ℝ) := ∑ k ∈ Finset.Icc 1 L, e X k ^ 2
  let R (X : Fin n → ℝ) := ∑ i ∈ Finset.range L,
    ((∑ k ∈ Finset.Icc 1 i, degen f X k) ^ 2 / l + (l+1) * degen f X (i+1) ^ 2)
  let Q (X : Fin n → ℝ) := ∑ k ∈ Finset.Icc 1 a, (4 * e X k ^ 2 + n * degen f X k ^ 2 + 1/n)
  have iA : Integrable A μ ∧ ∫ X, A X ∂μ ≤ 2 * T / n := by
    refine ⟨integrable_finsetSum _ fun k _ => (dev_sq h (by omega) k).1, ?_⟩
    simp only [A]
    rw [integral_finsetSum _ fun k _ => (dev_sq h (by omega) k).1]
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => (dev_sq h (by omega) k).2).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc _ ≤ T * (2 / n) := by gcongr
      _ = _ := by ring
  have d1 (k : ℕ) : Integrable (fun X : Fin n → ℝ => degen f X k ^ 2) μ ∧
      ∫ X : Fin n → ℝ, degen f X k ^ 2 ∂μ ≤ 8 * F / (n:ℝ)^2 := by
    simpa using degen_sq h hF0 hF hn {k}
  have iR : Integrable R μ ∧ ∫ X, R X ∂μ ≤ 24 * F * T * l / (n:ℝ)^2 := by
    have j (i : ℕ) := degen_sq h hF0 hF hn (Finset.Icc 1 i)
    have t (i : ℕ) : Integrable (fun X : Fin n → ℝ => (∑ k ∈ Finset.Icc 1 i, degen f X k) ^ 2 / l +
        (l+1) * degen f X (i+1) ^ 2) μ := ((j i).1.div_const _).add ((d1 (i+1)).1.const_mul _)
    refine ⟨integrable_finsetSum _ fun i _ => t i, ?_⟩
    simp only [R]
    rw [integral_finsetSum _ fun i _ => t i]
    have hb (i : ℕ) (hi : i ∈ Finset.range L) : ∫ X : Fin n → ℝ,
        ((∑ k ∈ Finset.Icc 1 i, degen f X k) ^ 2 / l + (l+1) * degen f X (i+1) ^ 2) ∂μ ≤
        24 * F * l / (n:ℝ)^2 := by
      rw [integral_add ((j i).1.div_const _) ((d1 (i+1)).1.const_mul _), integral_div,
        integral_const_mul]
      have h1 := (j i).2
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      have h2 : (i:ℝ) ≤ T := le_trans (by exact_mod_cast (Finset.mem_range.mp hi).le) hLT
      have h3 := (d1 (i+1)).2
      calc _ ≤ 8 * F * T / (n:ℝ)^2 / l + (l + l) * (8 * F / (n:ℝ)^2) := by
            gcongr
            · exact h1.trans (by gcongr)
        _ = _ := by rw [← hll]; field_simp; ring
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    calc _ ≤ T * (24 * F * l / (n:ℝ)^2) := by gcongr
      _ = _ := by ring
  have iQ : Integrable Q μ ∧ ∫ X, Q X ∂μ ≤ a * ((9 + 8 * F) / n) := by
    have t (k : ℕ) : Integrable (fun X : Fin n → ℝ => 4 * e X k ^ 2 + n * degen f X k ^ 2) μ :=
      ((dev_sq h (by omega) k).1.const_mul 4).add ((d1 k).1.const_mul _)
    have t' (k : ℕ) : Integrable (fun X : Fin n → ℝ =>
        4 * e X k ^ 2 + n * degen f X k ^ 2 + 1/n) μ := (t k).add (integrable_const _)
    refine ⟨integrable_finsetSum _ fun k _ => t' k, ?_⟩
    simp only [Q]
    rw [integral_finsetSum _ fun k _ => t' k]
    have hb (k : ℕ) (_ : k ∈ Finset.Icc 1 a) : ∫ X : Fin n → ℝ,
        (4 * e X k ^ 2 + n * degen f X k ^ 2 + 1/n) ∂μ ≤ (9 + 8 * F) / n := by
      rw [integral_add (t k) (integrable_const _), integral_add
        ((dev_sq h (by omega) k).1.const_mul 4) ((d1 k).1.const_mul _), integral_const_mul,
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      have h1 := (dev_sq h (by omega : 0 < n) k).2
      have h2 := (d1 k).2
      calc _ ≤ 4 * (2 / (n:ℝ)) + n * (8 * F / (n:ℝ)^2) + 1 / n := by gcongr
        _ = _ := by field_simp; ring
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hA0 (X) : 0 ≤ A X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR0 (X) : 0 ≤ R X := Finset.sum_nonneg fun _ _ => by positivity
  have hQ0 (X) : 0 ≤ Q X := Finset.sum_nonneg fun _ _ => by positivity
  -- The bounds for the level and for the error.
  let Y (X : Fin n → ℝ) := 4 * ε + ε * (n / T) * A X + (n:ℝ)^2 / (ε * T^2) * R X
  let W (X : Fin n → ℝ) := 2 * slopeNoise b f X + 20 * T^2 * (2 * a / n + Q X) + 4 * ε
  have hW0 (X) : 0 ≤ W X := by
    have := slopeNoise_nonneg b f X
    have := hQ0 X
    positivity
  have hY0 (X) : 0 ≤ Y X := by
    have := hA0 X
    have := hR0 X
    positivity
  have iN := noise_mean h (by omega : 0 < n) b
  have iY1 : Integrable (fun X => 4 * ε + ε * (n / T) * A X) μ :=
    (integrable_const _).add (iA.1.const_mul _)
  have iY : Integrable Y μ := iY1.add (iR.1.const_mul _)
  have iW1 : Integrable (fun X => 20 * T^2 * (2 * a / n + Q X)) μ :=
    ((integrable_const _).add iQ.1).const_mul _
  have iW2 : Integrable (fun X => 2 * slopeNoise b f X + 20 * T^2 * (2 * a / n + Q X)) μ :=
    (iN.1.const_mul 2).add iW1
  have iW : Integrable W μ := iW2.add (integrable_const _)
  have mY : ∫ X, Y X ∂μ ≤ 8 * ε := by
    simp only [Y]
    rw [integral_add iY1 (iR.1.const_mul _),
      integral_add (integrable_const _) (iA.1.const_mul _)]
    simp only [integral_const, integral_const_mul, probReal_univ, one_smul]
    have h1 : ε * (n / T) * ∫ X, A X ∂μ ≤ 2 * ε := by
      calc _ ≤ ε * (n / T) * (2 * T / n) := by gcongr; exact iA.2
        _ = _ := by field_simp
    have h2 : (n:ℝ)^2 / (ε * T^2) * ∫ X, R X ∂μ ≤ 24 * F / (ε * l) := by
      calc _ ≤ (n:ℝ)^2 / (ε * T^2) * (24 * F * T * l / (n:ℝ)^2) := by gcongr; exact iR.2
        _ = _ := by rw [← hll]; field_simp
    change 24 * F / (ε * l) < ε at hs1
    linarith
  have mW : ∫ X, W X ∂μ ≤ 40 * κ + C₁ * ε := by
    simp only [W]
    rw [integral_add iW2 (integrable_const _),
      integral_add (iN.1.const_mul 2) iW1, integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) iQ.1]
    simp only [integral_const, probReal_univ, one_smul]
    have h1 : ∫ X, slopeNoise (n := n) b f X ∂μ ≤ 20 * κ := by
      refine iN.2.trans ?_
      calc _ ≤ 20 * (κ * T) ^ 3 / (n:ℝ) := by gcongr
        _ = 20 * κ ^ 3 := by rw [hnT]; field_simp
        _ ≤ _ := by gcongr; exact pow_le_of_le_one hκ.le hκ1 (by norm_num)
    have h2 : 20 * T^2 * (2 * a / n + ∫ X, Q X ∂μ) ≤ 40 * (11 + 8 * F) * ε := by
      calc _ ≤ 20 * T^2 * (2 * (2 * ε * T) / n + 2 * ε * T * ((9 + 8 * F) / n)) := by
            gcongr
            exact iQ.2.trans (by gcongr)
        _ = _ := by rw [hnT]; field_simp; ring
    have h3 : C₁ * ε = 1000 * ε + 1000 * F * ε := by ring
    have h4 : 0 ≤ F * ε := by positivity
    rw [h3]; nlinarith
  -- One sample.
  have hsub : ∀ᵐ X ∂μ, η < sqDist (cosSlope (m n X) X) (deriv f) → κ ≤ Y X ∨ η ≤ W X := by
    filter_upwards [hmn] with X hX hlt
    obtain ⟨hmL, hmin⟩ := hX
    have hmin := hmin a ha0 haL
    set q := m n X
    by_contra hcon
    obtain ⟨hYκ, hWη⟩ := not_or.mp hcon
    rw [not_le] at hYκ hWη
    have hU := coefSq_split (f := f) hn X
    have key : q ≤ b ∧ midTrue q L f ≤ 10 * T^2 * (2 * a / n + Q X) + ρ a := by
      rcases le_total q a with hqa | hqa
      · refine ⟨hqa.trans hab, ?_⟩
        have h1 := level_low (d := e X) hn0 hU hqa hmin
        rw [midTrue_split f hqa haL]
        refine add_le_add ?_ (midTrue_le h a L)
        have h2 : midTrue q a f ≤ 10 * T^2 * ∑ k ∈ Finset.Ioc q a, coef f k ^ 2 := by
          rw [midTrue, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mul_pow]
          have : (a:ℝ) ≤ T := le_trans (by exact_mod_cast haL) hLT
          have h3 : (Real.pi * k) ^ 2 ≤ 10 * T^2 := (weight_le hk).trans (by gcongr)
          gcongr
        exact h2.trans (by gcongr)
      · constructor
        · have hx : 0 < ε * T / n := by positivity
          have h1 := level_high (d := e X) hε hx hU hqa hmL
            (fun i hi => walk_sq (degen f X) hl hi) hmin
          have h2 : ∑ k ∈ Finset.Ioc a L, coef f k ^ 2 ≤ ρ a / (ε * T)^2 := by
            refine (midTrue_coef ha0 f).trans ?_
            have := midTrue_le h a L
            have := hρ0 a
            gcongr
          have h3 : ((q:ℝ) - a) / T ≤ Y X - 2 * ε := by
            have e1 : ((q:ℝ) - a) / T = (n / T) * ((q - a) / n) := by field_simp
            rw [e1]
            refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n:ℝ) / T)).trans ?_
            have h4 : (n / T) * ((1 + 1/ε) * ∑ k ∈ Finset.Ioc a L, coef f k ^ 2) ≤ ε := by
              calc _ ≤ (n / T) * ((1 + 1/ε) * (ρ a / (ε * T)^2)) := by gcongr
                _ = (1 + 1/ε) * (ρ a / ε^2) := by rw [hnT]; field_simp
                _ ≤ ε := hs2.le
            have h5 : (n / T) * (ε * T / n + R X / (ε * T / n)) =
                ε + (n:ℝ)^2 / (ε * T^2) * R X := by field_simp
            change (n / T) * ((1 + 1/ε) * ∑ k ∈ Finset.Ioc a L, coef f k ^ 2 + ε * A X +
              (ε * T / n + R X / (ε * T / n))) ≤ _
            rw [mul_add, mul_add, h5]
            simp only [Y]
            have h6 : (n:ℝ) / T * (ε * A X) = ε * (n / T) * A X := by ring
            linarith
          refine Nat.le_floor ?_
          rw [div_le_iff₀ hT0] at h3
          have h7 : (Y X - 2 * ε) * T ≤ (κ - 2 * ε) * T := by gcongr
          change (q:ℝ) ≤ κ * T
          linarith
        · have h1 := midTrue_split f hqa hmL
          have h2 := midTrue_nonneg a q f
          have h3 := midTrue_le h a L
          have h4 : 0 ≤ 10 * T^2 * (2 * a / n + Q X) := by
            have := hQ0 X
            positivity
          change _ ≤ _ + ρ a
          change midTrue a L f ≤ ρ a at h3
          linarith
    have k1 : slopeNoise q f X ≤ slopeNoise b f X :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right key.1)
        fun _ _ _ => by positivity
    have k2 := sqDist_tri (u := cosSlope q X) (v := lowSlope L f) (sinePoly_memLp _ _)
      (sinePoly_memLp _ _) (deriv_memLp h)
    rw [cosSlope_dist hmL] at k2
    change _ ≤ _ + 2 * ρ L at k2
    have k3 : W X = 2 * slopeNoise b f X + 2 * (10 * T^2 * (2 * a / n + Q X)) + 4 * ε := by
      simp only [W]; ring
    linarith [key.2]
  have m1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hY0) iY κ
  have m2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hW0) iW η
  have m3 : μ.real {X | η < sqDist (cosSlope (m n X) X) (deriv f)} ≤
      μ.real ({X | κ ≤ Y X} ∪ {X | η ≤ W X}) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have m4 := measureReal_union_le (μ := μ) {X | κ ≤ Y X} {X | η ≤ W X}
  have m5 : μ.real {X | κ ≤ Y X} ≤ δ / 4 := by
    refine le_of_mul_le_mul_left (m1.trans (mY.trans ?_)) hκ
    linarith
  have m6 : μ.real {X | η ≤ W X} ≤ δ / 2 := by
    refine le_of_mul_le_mul_left (m2.trans (mW.trans ?_)) hη
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **The procedure of the program with the cosine series.** The level minimizes `levelCrit` and the
bins have ends on a dyadic grid. The loss is that of the best histogram for the same sample plus
o(n^{-2/3}) in probability. -/
theorem level_program (h : H1Density f) {a : ℝ} (ha : 1 ≤ a) {b : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hm : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ ⌊cbrt n⌋₊ ∧
      ∀ j, 1 ≤ j → j ≤ ⌊cbrt n⌋₊ → levelCrit (m n X) X ≤ levelCrit j X)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, FitOn (PartitionOn (OnGrid (2 ^ b n))) X
      (dataWidth a X (cosSlope (m n X) X)) (cosSlope (m n X) X) (τ n) (B n X))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X)}) atTop (𝓝 0) :=
  fit_prob (Rich.grid h hG) ha h (s := fun n X => cosSlope (m n X) X)
    (fun _ _ => sinePoly_memLp _ _) (fun _ hη => level_consistent h hm hη) hτ hB hη

end OracleCount.SlopeRule
