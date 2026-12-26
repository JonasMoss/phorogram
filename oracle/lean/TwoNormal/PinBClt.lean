module

public import TwoNormal.PinBCouple
public import TwoNormal.PinBChar
public import TwoNormal.TieLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-!
# The central limit theorem for binomial numbers

`bin_limit`: the means of functions of a scaled binomial number tend to a normal mean, if the
functions converge along all convergent sequences of values, up to a null set of limits, and their
second moments are bounded. `coin_clt` is the case of fair coins.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw inside)
open TameBins.FlatPiece (uniformLaw)

/-! ### The normal distribution function -/

theorem normal_mono (b : ℝ) {V : ℝ≥0} (hV : V ≠ 0) : StrictMono (cdf (gaussianReal b V)) := by
  intro x y h
  have h1 : 0 < (gaussianReal b V).real (Ioc x y) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, measure_lt_top _ _⟩
    have := gaussianReal_absolutelyContinuous' b hV h0
    simp [h.not_ge] at this
  have h2 : (gaussianReal b V).real (Iic y) = (gaussianReal b V).real (Iic x) +
      (gaussianReal b V).real (Ioc x y) := by
    have hd : Disjoint (Iic x) (Ioc x y) := disjoint_left.2 fun z h1 h2 => h2.1.not_ge h1
    rw [← measureReal_union hd measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic h.le]
  rw [cdf_eq_real, cdf_eq_real]; linarith

theorem normal_cont (b : ℝ) {V : ℝ≥0} (hV : V ≠ 0) : Continuous (cdf (gaussianReal b V)) := by
  have := nullSingletonClass_gaussianReal (μ := b) hV
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := (cdf (gaussianReal b V)).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  refine (monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim.2 ?_
  rw [StieltjesFunction.rightLim_eq]
  exact le_antisymm ((monotone_cdf _).leftLim_le le_rfl) h

/-! ### The law of a function of a binomial number -/

/-- The law of `Z` of a binomial number. -/
def binLaw (q : ℝ) (N : ℕ) (Z : ℕ → ℝ) : Measure ℝ :=
  (iidLaw uniformLaw N).map fun X => Z (inside X (Ico 0 q)).card

theorem measurable_binZ (q : ℝ) (N : ℕ) (Z : ℕ → ℝ) :
    Measurable fun X : Fin N → ℝ => Z (inside X (Ico 0 q)).card :=
  (measurable_of_countable Z).comp (measurable_card measurableSet_Ico)

instance (q : ℝ) (N : ℕ) (Z : ℕ → ℝ) : IsProbabilityMeasure (binLaw q N Z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_binZ q N Z).aemeasurable).2 inferInstance

theorem binLaw_mean {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (N : ℕ) (Z : ℕ → ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) : ∫ x, f x ∂binLaw q N Z = binMean q N fun a => f (Z a) := by
  rw [binLaw, integral_map (measurable_binZ q N Z).aemeasurable hf.aestronglyMeasurable,
    card_mean measurableSet_Ico fun a => f (Z a), uniform_Ico le_rfl h0 h1, sub_zero]

theorem binLaw_char {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (N : ℕ) (Z : ℕ → ℝ) (t : ℝ) :
    charFun (binLaw q N Z) t = binMean q N fun a => Complex.exp ((t * Z a : ℝ) * Complex.I) := by
  classical
  rw [charFun_apply_real, binLaw, integral_map (measurable_binZ q N Z).aemeasurable
    (by fun_prop : Measurable fun x : ℝ => Complex.exp (t * x * Complex.I)).aestronglyMeasurable]
  have h := mark_law (μ := uniformLaw) (S := Ico 0 q) measurableSet_Ico (a := fun _ => 1)
    measurable_const (b := 1) (by simp) (fun a => Complex.exp ((t * Z a : ℝ) * Complex.I)) N
  have h2 : ∫ _ in (Ico 0 q)ᶜ, (1 : ℂ) ∂uniformLaw = ((1 - q : ℝ) : ℂ) := by
    simp [measureReal_compl, uniform_Ico le_rfl h0 h1]
  simp only [ite_self, Finset.prod_const_one, mul_one, h2, uniform_Ico le_rfl h0 h1,
    sub_zero] at h
  rw [binMean_sum]
  refine Eq.trans (by simp only [Complex.ofReal_mul]) (h.trans (Finset.sum_congr rfl fun j _ => ?_))
  rw [Complex.real_smul]; push_cast; ring

theorem binMean_congr {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) {f g : ℕ → ℝ}
    (h : ∀ j ≤ m, f j = g j) : binMean q m f = binMean q m g :=
  le_antisymm (binMean_mono h0 h1 m fun j hj => (h j hj).le)
    (binMean_mono h0 h1 m fun j hj => (h j hj).ge)

/-! ### The theorem -/

/-- **The central limit theorem for binomial numbers.** -/
theorem bin_limit {N : ℕ → ℕ} {q c β : ℕ → ℝ} {V : ℝ≥0} {b K : ℝ} {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    {Z : ℕ → ℕ → ℝ} (hZ : ∀ i a, Z i a = c i * ((a : ℝ) - N i * q i) + β i) (hV0 : V ≠ 0)
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (hc : Tendsto c atTop (𝓝 0))
    (hV : Tendsto (fun i => N i * (q i * (1 - q i)) * c i ^ 2) atTop (𝓝 (V : ℝ)))
    (hβ : Tendsto β atTop (𝓝 b)) (hK : ∀ i, binMean (q i) (N i) (fun a => φ i (Z i a) ^ 2) ≤ K)
    (hφ : ∀ᵐ x ∂gaussianReal b V, ∀ a : ℕ → ℕ, (∀ i, a i ≤ N i) →
      Tendsto (fun i => Z i (a i)) atTop (𝓝 x) →
        Tendsto (fun i => φ i (Z i (a i))) atTop (𝓝 (ψ x))) :
    MemLp ψ 2 (gaussianReal b V) ∧ Tendsto (fun i => binMean (q i) (N i) fun a => φ i (Z i a))
      atTop (𝓝 (∫ x, ψ x ∂gaussianReal b V)) := by
  classical
  set ν := gaussianReal b V
  let P (i : ℕ) : Measure ℝ := binLaw (q i) (N i) (Z i)
  have hs := normal_mono b hV0
  -- the laws converge
  have hP (x : ℝ) : Tendsto (fun i => cdf (P i) x) atTop (𝓝 (cdf ν x)) := by
    have h2 : Tendsto (β := ProbabilityMeasure ℝ) (fun i => ⟨P i, inferInstance⟩) atTop
        (𝓝 ⟨ν, inferInstance⟩) := by
      refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
      have h3 := bin_char h0 h1 hc hV hβ t
      have e : charFun ν t = Complex.exp ((t * b : ℝ) * Complex.I) *
          (Real.exp (-(V * t ^ 2 / 2)) : ℝ) := by
        rw [charFun_gaussianReal, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      change Tendsto (fun i => charFun (P i) t) atTop (𝓝 (charFun ν t))
      rw [e]
      refine h3.congr fun i => ?_
      rw [binLaw_char (h0 i) (h1 i)]; simp only [hZ]
    have := nullSingletonClass_gaussianReal (μ := b) hV0
    have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h2 (E := Iic x)
      (by rw [frontier_Iic]; exact measure_singleton (μ := ν) x)
    have h4 := (ENNReal.tendsto_toReal (measure_ne_top ν (Iic x))).comp h3
    rw [cdf_eq_real]
    exact h4.congr fun i => (cdf_eq_real (P i) x).symm
  let Q (i : ℕ) : ℝ → ℝ := quant ν (P i)
  have mQ (i : ℕ) : Measurable (Q i) := quant_meas hs
  have lQ (i : ℕ) : ν.map (Q i) = P i := quant_law hs (normal_cont b hV0)
  have tQ (x : ℝ) : Tendsto (fun i => Q i x) atTop (𝓝 x) := quant_tendsto hs hP x
  -- the functions on the finite set of values
  let F (i : ℕ) : Finset ℝ := (Finset.range (N i + 1)).image (Z i)
  let g (i : ℕ) (x : ℝ) : ℝ := ∑ z ∈ F i, if x = z then φ i z else 0
  have hF {i a : ℕ} (ha : a ≤ N i) : Z i a ∈ F i :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le ha))
  have hg {i a : ℕ} (ha : a ≤ N i) : g i (Z i a) = φ i (Z i a) := by
    simp only [g, Finset.sum_ite_eq, hF ha, ite_true]
  have mg (i : ℕ) : Measurable (g i) := Finset.measurable_sum _ fun z _ =>
    Measurable.ite (measurableSet_singleton z) measurable_const measurable_const
  have bg (i : ℕ) (x : ℝ) : ‖g i x‖ ≤ ∑ z ∈ F i, ‖φ i z‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have int (i : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
      ∫ x, f (Q i x) ∂ν = binMean (q i) (N i) fun a => f (Z i a) := by
    rw [← binLaw_mean (h0 i) (h1 i) _ _ hf, ← integral_map (mQ i).aemeasurable
      hf.aestronglyMeasurable, lQ]
  have vals : ∀ᵐ x ∂ν, ∀ i, Q i x ∈ F i := by
    refine ae_all_iff.2 fun i => ae_of_ae_map (mQ i).aemeasurable ?_
    rw [lQ]
    refine (ae_map_iff (measurable_binZ _ _ _).aemeasurable (F i).measurableSet).2
      (.of_forall fun X => hF ?_)
    simpa using (inside X (Ico 0 (q i))).card_le_univ
  obtain ⟨h2, h3⟩ := mean_limit (P := ν) (f := fun i x => g i (Q i x)) (ψ := ψ) (K := K)
    (fun i => MemLp.of_bound ((mg i).comp (mQ i)).aestronglyMeasurable _
      (.of_forall fun x => bg i _))
    (fun i => by
      rw [int i ((mg i).pow_const 2), binMean_congr (h0 i) (h1 i) (N i) fun a ha => by rw [hg ha]]
      exact hK i)
    (by
      filter_upwards [hφ, vals] with x h4 h5
      have h6 (i : ℕ) : ∃ a ≤ N i, Z i a = Q i x := by
        obtain ⟨a, ha, h7⟩ := Finset.mem_image.1 (h5 i)
        exact ⟨a, Nat.lt_succ_iff.1 (Finset.mem_range.1 ha), h7⟩
      choose a ha hQ using h6
      have h8 := h4 a ha (by simp only [hQ]; exact tQ x)
      exact h8.congr fun i => by rw [← hg (ha i), hQ])
  refine ⟨h2, h3.congr fun i => ?_⟩
  rw [int i (mg i)]
  exact binMean_congr (h0 i) (h1 i) (N i) fun a ha => hg ha

/-- **Fair coins**, with a small number of trials taken away. -/
theorem coin_clt {m k : ℕ → ℕ} {d : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} {B : ℝ}
    (hm : Tendsto m atTop atTop) (hk : ∀ i, k i ≤ m i)
    (hk0 : Tendsto (fun i => (k i : ℝ) / m i) atTop (𝓝 0))
    (hd : Tendsto (fun i => (((m i : ℝ) - k i) / 2 - d i) / √(m i)) atTop (𝓝 0))
    (hB : ∀ i x, |φ i x| ≤ B * (1 + x ^ 2))
    (hφ : ∀ᵐ x ∂gaussianReal 0 (1 / 4), ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) →
      Tendsto (fun i => φ i (y i)) atTop (𝓝 (ψ x))) :
    Tendsto (fun i => binMean (1 / 2) (m i - k i) fun a => φ i (((a : ℝ) - d i) / √(m i))) atTop
      (𝓝 (∫ x, ψ x ∂gaussianReal 0 (1 / 4))) := by
  set β : ℕ → ℝ := fun i => (((m i : ℝ) - k i) / 2 - d i) / √(m i)
  have hN (i : ℕ) : ((m i - k i : ℕ) : ℝ) = m i - k i := Nat.cast_sub (hk i)
  have hZ (i a : ℕ) : ((a : ℝ) - d i) / √(m i) =
      1 / √(m i) * ((a : ℝ) - (m i - k i : ℕ) * (1 / 2)) + β i := by
    simp only [β, hN]; ring
  have hs : Tendsto (fun i => √(m i : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  obtain ⟨b, hb⟩ := hd.abs.bddAbove_range
  have hb' (i : ℕ) : |β i| ≤ b := hb ⟨i, rfl⟩
  refine (bin_limit (N := fun i => m i - k i) (q := fun _ => 1 / 2) (c := fun i => 1 / √(m i))
    (β := β) (Z := fun i a => ((a : ℝ) - d i) / √(m i)) (V := 1 / 4) (b := 0)
    (K := B ^ 2 * (2 + 16 * (1 + b ^ 4))) (φ := φ) (ψ := ψ) hZ (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (by simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hs) ?_ hd
    (fun i => ?_) (hφ.mono fun x h a _ ha => h _ ha)).2
  · have h2 := (hk0.const_sub 1).div_const 4
    rw [sub_zero] at h2
    refine Tendsto.congr' ?_ (h2.trans (by simp))
    filter_upwards [hm.eventually_gt_atTop 0] with i hi
    have hi' : (0 : ℝ) < m i := by exact_mod_cast hi
    rw [hN, div_pow, Real.sq_sqrt hi'.le]; field_simp; ring
  · -- the second moments
    have h4 := bin_fourth (q := 1 / 2) (by norm_num) (by norm_num) (m i - k i)
    have h5 : binMean (1 / 2) (m i - k i) (fun a : ℕ => (((a : ℝ) - d i) / √(m i)) ^ 4) ≤
        8 * (1 + b ^ 4) := by
      have h6 : ∀ a ≤ m i - k i, (((a : ℝ) - d i) / √(m i)) ^ 4 ≤
          (8 * (1 / √(m i)) ^ 4) • ((a : ℝ) - (m i - k i : ℕ) * (1 / 2)) ^ 4 + 8 * b ^ 4 :=
        fun a _ => by
          rw [hZ, smul_eq_mul]
          set u := 1 / √(m i : ℝ) * ((a : ℝ) - (m i - k i : ℕ) * (1 / 2))
          have e : 8 * (1 / √(m i : ℝ)) ^ 4 * ((a : ℝ) - (m i - k i : ℕ) * (1 / 2)) ^ 4 =
            8 * u ^ 4 := by simp only [u]; ring
          have h7 : β i ^ 4 ≤ b ^ 4 := by
            rw [← abs_of_nonneg (by positivity : 0 ≤ β i ^ 4), abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb' i) 4
          rw [e]
          have h8 : (u + β i) ^ 2 ≤ 2 * (u ^ 2 + β i ^ 2) := by nlinarith [sq_nonneg (u - β i)]
          have h9 := pow_le_pow_left₀ (sq_nonneg _) h8 2
          nlinarith [sq_nonneg (u ^ 2 - β i ^ 2)]
      refine (binMean_mono (by norm_num) (by norm_num) _ h6).trans ?_
      rw [binMean_add, binMean_smul, binMean_const, smul_eq_mul]
      have h7 : 8 * (1 / √(m i : ℝ)) ^ 4 * ((m i - k i : ℕ) : ℝ) ^ 2 ≤ 8 := by
        have e : (1 / √(m i : ℝ)) ^ 4 * ((m i - k i : ℕ) : ℝ) ^ 2 =
            (((m i - k i : ℕ) : ℝ) / m i) ^ 2 := by
          rw [show (1 / √(m i : ℝ)) ^ 4 = (1 / √(m i : ℝ) ^ 2) ^ 2 by ring,
            Real.sq_sqrt (Nat.cast_nonneg _)]; ring
        have h8 : ((m i - k i : ℕ) : ℝ) / m i ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
        rw [mul_assoc, e]
        have := pow_le_one₀ (n := 2) (by positivity) h8
        linarith
      have := (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * (1 / √(m i : ℝ)) ^ 4)).trans h7
      linarith
    have h6 : ∀ a ≤ m i - k i, φ i (((a : ℝ) - d i) / √(m i)) ^ 2 ≤
        (2 * B ^ 2) • (((a : ℝ) - d i) / √(m i)) ^ 4 + 2 * B ^ 2 := fun a _ => by
      set u := ((a : ℝ) - d i) / √(m i)
      have h7 := pow_le_pow_left₀ (abs_nonneg _) (hB i u) 2
      rw [sq_abs] at h7
      rw [smul_eq_mul]
      nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (u ^ 2 - 1))]
    refine (binMean_mono (by norm_num) (by norm_num) _ h6).trans ?_
    rw [binMean_add, binMean_smul, binMean_const, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg B)]

end TwoNormal
