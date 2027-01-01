import StringEnds.Steep

/-! # The loss near an end where the density falls like u^β

`end_loss`: with a probability as near to one as one likes, the taut string of radius ε has at least the
loss c ε^((1+2β)/(1+β)), if f(1-u) is between two multiples of u^β. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.StringEnds
open OracleCount.TautString OracleCount.GeneralPilot

variable {n : ℕ} {X : Fin n → ℝ} {f T : ℝ → ℝ} {ε a k x p q g β : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}

/-- f is a square integrable density on [0,1], and f(1-u) is between b u^β and A u^β near u = 0. -/
structure PowerEnd (f : ℝ → ℝ) (β b A ρ : ℝ) : Prop where
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  int : IntervalIntegrable f volume 0 1
  sq : IntervalIntegrable (fun x => f x^2) volume 0 1
  mass : ∫ x in (0:ℝ)..1, f x = 1
  beta : 0 < β
  low : 0 < b
  range : 0 < ρ ∧ ρ ≤ 1
  bound : ∀ u ∈ Ioc 0 ρ, b*u^β ≤ f (1-u) ∧ f (1-u) ≤ A*u^β

theorem step_err (hf : IntervalIntegrable f volume 0 1) (hf2 : IntervalIntegrable (fun x => f x^2) volume 0 1)
    (B : Bins) (v : ℝ × ℝ → ℝ) : IntervalIntegrable (fun x => (stepFn B v x - f x)^2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at *
  have h1 : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2
  have h2 : MemLp (stepFn B v) 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
    unfold stepFn
    exact memLp_finsetSum _ fun e _ => (memLp_const (v e)).indicator measurableSet_Ico.nullMeasurableSet
  exact (h2.sub h1).integrable_sq

/-- A lower bound for the error on a part of [0,1] is one for the loss. -/
theorem loss_ge (hi : IntervalIntegrable (fun x => (T x - f x)^2) volume 0 1) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1) (hg : 0 ≤ g) (h : ∀ x ∈ Ico p q, g ≤ |T x - f x|) : g^2*(q-p) ≤ TautString.lossOf f T := by
  have h1 : ∫ _ in p..q, g^2 ≤ ∫ x in p..q, (T x - f x)^2 := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpq intervalIntegrable_const
      (hi.mono_set (by rw [uIcc_of_le hpq, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hp hq))
      fun x hx => ?_
    rw [← sq_abs (T x - f x)]
    exact pow_le_pow_left₀ hg (h x ⟨hx.1.le, hx.2⟩) 2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
  exact h1.trans (intervalIntegral.integral_mono_interval hp hpq hq (ae_of_all _ fun x => sq_nonneg _) hi)

/-- A constant is far from f on [1-k,1]. -/
theorem const_loss {b A ρ : ℝ} (hf : PowerEnd f β b A ρ) : ∃ c > 0, ∀ k ∈ Ioc 0 ρ, ∀ T : ℝ → ℝ, ∀ y,
    IntervalIntegrable (fun x => (T x - f x)^2) volume 0 1 → (∀ x ∈ Ico (1-k) 1, T x = y) →
      c * (k^β)^2 * k ≤ TautString.lossOf f T := by
  obtain ⟨-, -, -, -, hβ, hb, ⟨hρ, hρ1⟩, hbd⟩ := hf
  have hA : 0 < A := by
    have h1 := hbd ρ ⟨hρ, le_rfl⟩
    have : 0 < ρ^β := by positivity
    by_contra hn
    nlinarith [mul_pos hb this]
  let g := b*(1/2)^β
  have hg : 0 < g := by positivity
  obtain ⟨θ, hθ, hθ1, hθg⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ A*θ^β ≤ g/2 := by
    have h1 : Tendsto (fun θ : ℝ => A*θ^β) (𝓝 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 β (.inr hβ.le)).tendsto).const_mul A
      simpa [Real.zero_rpow hβ.ne'] using this
    have h2 : ∀ᶠ θ in 𝓝[>] (0:ℝ), A*θ^β ≤ g/2 :=
      (h1.mono_left nhdsWithin_le_nhds).eventually_le_const (by positivity)
    obtain ⟨θ, h3, h4⟩ := (h2.and (Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))).exists
    exact ⟨θ, h4.1, h4.2, h3⟩
  refine ⟨(g/4)^2*θ, by positivity, fun k hk T y hi hT => ?_⟩
  obtain ⟨hk0, hkρ⟩ := hk
  have hK : 0 < k^β := by positivity
  have hG : 0 ≤ g/4*k^β := by positivity
  rcases le_total (3*g/4*k^β) y with hy | hy
  · have h1 := loss_ge (p := 1-θ*k) (q := 1) hi (by nlinarith) (by nlinarith) le_rfl hG fun x hx => by
      have h2 : 1-θ*k ≤ x := hx.1
      have h3 : x < 1 := hx.2
      have h4 := (hbd (1-x) ⟨by linarith, by nlinarith⟩).2
      rw [sub_sub_cancel] at h4
      have h5 : (1-x)^β ≤ θ^β*k^β := by
        rw [← Real.mul_rpow hθ.le hk0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hβ.le
      have h6 := mul_le_mul_of_nonneg_left h5 hA.le
      have h7 := mul_le_mul_of_nonneg_right hθg hK.le
      rw [hT x ⟨by nlinarith, h3⟩]
      exact le_abs.2 (.inl (by linarith))
    refine le_trans (le_of_eq ?_) h1; ring
  · have h1 := loss_ge (p := 1-k) (q := 1-k/2) hi (by linarith) (by linarith) (by linarith) hG fun x hx => by
      have h2 : 1-k ≤ x := hx.1
      have h3 : x < 1-k/2 := hx.2
      have h4 := (hbd (1-x) ⟨by linarith, by linarith⟩).1
      rw [sub_sub_cancel] at h4
      have h5 : (1/2)^β*k^β ≤ (1-x)^β := by
        rw [← Real.mul_rpow (by norm_num) hk0.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hβ.le
      have h6 := mul_le_mul_of_nonneg_left h5 hb.le
      have h7 : b*((1/2)^β*k^β) = g*k^β := by ring
      rw [hT x ⟨h2, by linarith⟩]
      exact le_abs.2 (.inr (by linarith))
    refine le_trans ?_ h1
    have h8 : 0 ≤ (g/4)^2*(k^β)^2*k := by positivity
    nlinarith

theorem densLaw_prob (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hi : IntervalIntegrable f volume 0 1)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) : IsProbabilityMeasure (densLaw f) := by
  refine ⟨?_⟩
  rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => h0 x (Ioc_subset_Icc_self hx)),
    ← intervalIntegral.integral_of_le zero_le_one, h1, ENNReal.ofReal_one]

theorem dens_ac (f : ℝ → ℝ) : densLaw f ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- Almost every sample is inside (0,1) and has no ties. -/
theorem sample_good [IsProbabilityMeasure (densLaw f)] (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, Good X := by
  have h1 : ∀ᵐ x ∂densLaw f, x ∈ Ioo (0:ℝ) 1 := by
    have h2 : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h2, (dens_ac f).ae_le (Measure.ae_ne volume 1)] with x hx hne
    exact ⟨hx.1, hx.2.lt_of_ne hne⟩
  have h3 : ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Ioo (0:ℝ) 1 := ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h1
  have h4 : ∀ᵐ X ∂sampleLaw f n, ∀ i j, i ≠ j → X i ≠ X j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    have h5 : ∀ᵐ p ∂(densLaw f).prod (densLaw f), p.1 ≠ p.2 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
        (measurableSet_eq_fun measurable_fst measurable_snd).compl
      rw [ae_iff]
      have := (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2) hm
        (μ := densLaw f) (ν := densLaw f)).2 (ae_of_all _ fun x =>
          (show ∀ᵐ y ∂densLaw f, y ≠ x from (dens_ac f).ae_le (Measure.ae_ne volume x)).mono
            fun y hy => hy.symm)
      exact ae_iff.1 this
    have h6 : MeasurePreserving (fun X : Fin n → ℝ => (X i, X j)) (sampleLaw f n)
        ((densLaw f).prod (densLaw f)) := by
      have hi : ProbabilityTheory.iIndepFun (fun (i : Fin n) (X : Fin n → ℝ) => X i) (sampleLaw f n) :=
        ProbabilityTheory.iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
      have h7 (i : Fin n) : (sampleLaw f n).map (fun X => X i) = densLaw f :=
        (measurePreserving_eval (fun _ : Fin n => densLaw f) i).map_eq
      refine ⟨by fun_prop, ?_⟩
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).1 (hi.indepFun hij), h7, h7]
    exact (h6.quasiMeasurePreserving.ae h5).mono fun X hX _ => hX
  filter_upwards [h3, h4] with X h5 h6
  exact ⟨fun i j e => by_contra fun hn => h6 i j hn e, h5⟩

/-- Markov's inequality for the observations to the right of a. -/
theorem few_right [IsProbabilityMeasure (densLaw f)] (hn : 0 < n) (hε : 0 < ε) (a : ℝ) :
    sampleLaw f n {X | ε ≤ 1 - loCdf X a} ≤ densLaw f (Ici a) / ENNReal.ofReal ε := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e (X : Fin n → ℝ) : ENNReal.ofReal (1 - loCdf X a) =
      ∑ i, ENNReal.ofReal (1/n) * (Ici a).indicator 1 (X i) := by
    have h1 : 1 - loCdf X a = ∑ i, (1/n) * (Ici a).indicator (1 : ℝ → ℝ) (X i) := by
      rw [← Finset.mul_sum, loCdf]
      have : ∑ i, (Ici a).indicator (1 : ℝ → ℝ) (X i) = n - ∑ i, if X i < a then (1:ℝ) else 0 := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        calc _ = ∑ _i : Fin n, (1:ℝ) := Finset.sum_congr rfl fun i _ => by
              by_cases h : X i < a <;> simp [h, indicator, not_le.2, not_lt.1]
          _ = n := by simp
      rw [this]; field_simp
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun i _ => by
      by_cases h : X i ∈ Ici a <;> simp [h]]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : X i ∈ Ici a <;> simp [h]
  have hm (i : Fin n) : Measurable fun X : Fin n → ℝ => (Ici a).indicator (1 : ℝ → ℝ≥0∞) (X i) :=
    (measurable_one.indicator measurableSet_Ici).comp (measurable_pi_apply i)
  have h2 : ∫⁻ X, ENNReal.ofReal (1 - loCdf X a) ∂sampleLaw f n = densLaw f (Ici a) := by
    simp only [e]
    rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
    have h3 (i : Fin n) : ∫⁻ X, ENNReal.ofReal (1/n) * (Ici a).indicator 1 (X i) ∂sampleLaw f n =
        ENNReal.ofReal (1/n) * densLaw f (Ici a) := by
      have h4 := (measurePreserving_eval (fun _ : Fin n => densLaw f) i).lintegral_comp
        ((measurable_one (α := ℝ≥0∞)).indicator (measurableSet_Ici (a := a)))
      rw [lintegral_indicator_one measurableSet_Ici] at h4
      rw [lintegral_const_mul _ (hm i)]
      exact congrArg _ h4
    simp only [h3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le, mul_one_div_cancel hn'.ne',
      ENNReal.ofReal_one, one_mul]
  have hme : Measurable fun X : Fin n → ℝ => ENNReal.ofReal (1 - loCdf X a) := by
    simp only [e]; exact Finset.measurable_fun_sum _ fun i _ => (hm i).const_mul _
  rw [← h2, ENNReal.le_div_iff_mul_le (.inl (by simpa using hε)) (.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_lintegral hme (ENNReal.ofReal ε))
  gcongr with X hX
  exact fun hX => ENNReal.ofReal_le_ofReal hX

end OracleCount.StringEnds
