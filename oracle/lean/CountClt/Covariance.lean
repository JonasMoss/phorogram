module

public import Count.Mixture
public import Count.Moments
import Mathlib.Tactic

/-! # A lower bound for a variance from changes of the density

The waves h_a are bounded by one, have integral zero and disjoint supports. For the Poisson sample
with mean size r, the law with the density 1+h_a has the likelihood ratio ρ_a = ∏ (1+h_a(x_i)). The
numbers ρ_a - 1 are uncorrelated, and they are not correlated with the sample size. So the change of
the mean of a statistic under these laws gives a lower bound for its variance, also after a multiple
of the sample size is subtracted: `covariance_bound`. This is (7.1) in
`oracle/notes/clt-lean.md`. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### The likelihood ratio -/

/-- The product of a function over the observations. -/
def likelihood (g : ℝ → ℝ≥0∞) (w : Batch) : ℝ≥0∞ := ∏ i, g (w.2 i)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ≥0∞}

theorem likelihood_meas (hg : Measurable g) : Measurable (likelihood g) :=
  measurable_batch fun n => Finset.measurable_prod (f := fun i (x : Fin n → ℝ) => g (x i))
    Finset.univ fun i _ => hg.comp (measurable_pi_apply i)

theorem iid_prod {n : ℕ} {g : Fin n → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂iidLaw μ n = ∏ i, ∫⁻ x, g i x ∂μ := by
  have h1 : iIndepFun (fun i (x : Fin n → ℝ) => g i (x i)) (iidLaw μ n) :=
    iIndepFun_pi (μ := fun _ : Fin n => μ) (X := g) fun i => (hg i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ h1
    fun i => (hg i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : MeasurePreserving (fun x : Fin n → ℝ => x i) (iidLaw μ n) μ :=
    measurePreserving_eval (fun _ : Fin n => μ) i
  exact h2.lintegral_comp (hg i)

theorem iid_density (hg : Measurable g) [IsProbabilityMeasure (μ.withDensity g)] (n : ℕ) :
    iidLaw (μ.withDensity g) n = (iidLaw μ n).withDensity fun x => likelihood g (draw n x) := by
  change Measure.pi (fun _ => μ.withDensity g) = _
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have e (x : Fin n → ℝ) : (univ.pi s).indicator (fun x => likelihood g (draw n x)) x =
      ∏ i, (s i).indicator g (x i) := by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) g).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi g)).symm
  simp only [e]
  rw [iid_prod fun i => hg.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- **A change of the density in the Poisson model.** -/
theorem poissonSample_density (hg : Measurable g) [IsProbabilityMeasure (μ.withDensity g)]
    (r : ℝ≥0) :
    poissonSample (μ.withDensity g) r = (poissonSample μ r).withDensity (likelihood g) := by
  unfold poissonSample
  rw [withDensity_sum]
  congr 1
  ext1 n
  rw [withDensity_smul_measure, iid_density hg]
  congr 1
  ext s hs
  rw [Measure.map_apply (measurable_draw n) hs, withDensity_apply _ (measurable_draw n hs),
    withDensity_apply _ hs, setLIntegral_map hs (likelihood_meas hg) (measurable_draw n)]

/-- The generating function of the Poisson sample. -/
theorem likelihood_mass (hg : Measurable g) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∫⁻ x, g x ∂μ = ENNReal.ofReal G) (r : ℝ≥0) :
    ∫⁻ w, likelihood g w ∂poissonSample μ r = ENNReal.ofReal (Real.exp (r*(G-1))) := by
  have h1 (n : ℕ) : ∫⁻ w, likelihood g w ∂(poissonMeasure r {n} • (iidLaw μ n).map (draw n)) =
      ENNReal.ofReal (Real.exp (-r) * ((r*G)^n/n.factorial)) := by
    rw [lintegral_smul_measure, lintegral_map (likelihood_meas hg) (measurable_draw n)]
    have h2 : ∫⁻ x, likelihood g (draw n x) ∂iidLaw μ n = ENNReal.ofReal (G^n) := by
      have := iid_prod (μ := μ) (n := n) (g := fun _ => g) fun _ => hg
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hG, ← ENNReal.ofReal_pow hG0]
        at this
      exact this
    have h3 : poissonMeasure r {n} = ENNReal.ofReal (Real.exp (-r) * r^n/n.factorial) := by
      rw [← poissonMeasure_real_singleton, ofReal_measureReal]
    rw [h2, h3, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow]; ring
  have h4 : HasSum (fun n : ℕ => Real.exp (-r) * ((r*G)^n/n.factorial))
      (Real.exp (-r) * Real.exp (r*G)) := by
    have := (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*G)).mul_left (Real.exp (-r))
    rwa [← Real.exp_eq_exp_ℝ] at this
  rw [poissonSample, lintegral_sum_measure]
  simp only [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h4.summable, h4.tsum_eq,
    ← Real.exp_add]
  congr 2; ring

/-! ### Waves -/

/-- The law with density 1+h. -/
def waveLaw (μ : Measure ℝ) (h : ℝ → ℝ) : Measure ℝ :=
  μ.withDensity fun x => ENNReal.ofReal (1 + h x)

/-- The likelihood ratio of the Poisson samples for the densities 1+h and 1. -/
def waveRatio (h : ℝ → ℝ) (w : Batch) : ℝ := ∏ i, (1 + h (w.2 i))

theorem waveLaw_le (μ : Measure ℝ) {h : ℝ → ℝ} (hb : ∀ x, |h x| ≤ 1) : waveLaw μ h ≤ 2 • μ := by
  have h1 : μ.withDensity (fun _ => 2) = 2 • μ := by
    rw [withDensity_const]; ext s; simp [two_smul]
  rw [← h1]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have := (abs_le.mp (hb x)).2
  rw [ENNReal.toReal_ofNat]; linarith

section wave
variable {h h' : ℝ → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ 1) (h0 : ∫ x, h x ∂μ = 0)
include hm hb

omit hm in
theorem waveRatio_eq (w : Batch) :
    waveRatio h w = (likelihood (fun x => ENNReal.ofReal (1 + h x)) w).toReal := by
  rw [likelihood, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => (ENNReal.toReal_ofReal ?_).symm
  linarith [(abs_le.mp (hb (w.2 i))).1]

omit hb in
theorem waveRatio_meas : Measurable (waveRatio h) :=
  measurable_batch fun n => Finset.measurable_prod (f := fun i (x : Fin n → ℝ) => 1 + h (x i))
    Finset.univ fun i _ => measurable_const.add (hm.comp (measurable_pi_apply i))

theorem wave_int : Integrable h μ :=
  .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)

/-- The means of products of likelihood ratios. -/
theorem waveRatio_mul (hm' : Measurable h') (hb' : ∀ x, |h' x| ≤ 1) (h0 : ∫ x, h x ∂μ = 0)
    (h0' : ∫ x, h' x ∂μ = 0) (r : ℝ≥0) :
    Integrable (fun w => waveRatio h w * waveRatio h' w) (poissonSample μ r) ∧
      ∫ w, waveRatio h w * waveRatio h' w ∂poissonSample μ r =
        Real.exp (r*∫ x, h x * h' x ∂μ) := by
  have p1 (x) : 0 ≤ 1 + h x := by linarith [(abs_le.mp (hb x)).1]
  have p2 (x) : 0 ≤ 1 + h' x := by linarith [(abs_le.mp (hb' x)).1]
  let g (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + h x)*(1 + h' x))
  have hg : Measurable g := by unfold g; fun_prop
  have e (w : Batch) : ENNReal.ofReal (waveRatio h w * waveRatio h' w) = likelihood g w := by
    rw [waveRatio, waveRatio, ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (p1 _) (p2 _)]
    rfl
  have hnn (w) : 0 ≤ waveRatio h w * waveRatio h' w :=
    mul_nonneg (Finset.prod_nonneg fun i _ => p1 _) (Finset.prod_nonneg fun i _ => p2 _)
  have hi := wave_int (μ := μ) hm hb
  have hi' := wave_int (μ := μ) hm' hb'
  have hi2 : Integrable (fun x => h x * h' x) μ :=
    .of_bound (hm.mul hm').aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hb x) (hb' x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have e2 : (fun x => (1 + h x)*(1 + h' x)) = fun x => 1 + h x + h' x + h x * h' x := by ext x; ring
  have j1 : Integrable (fun x => 1 + h x) μ := (integrable_const _).add hi
  have j2 : Integrable (fun x => 1 + h x + h' x) μ := j1.add hi'
  have hI : ∫ x, (1 + h x)*(1 + h' x) ∂μ = 1 + ∫ x, h x * h' x ∂μ := by
    rw [e2, integral_add j2 hi2, integral_add j1 hi', integral_add (integrable_const _) hi, h0, h0']
    simp
  have hG : ∫⁻ x, g x ∂μ = ENNReal.ofReal (1 + ∫ x, h x * h' x ∂μ) := by
    rw [← hI, ofReal_integral_eq_lintegral_ofReal (by rw [e2]; exact j2.add hi2)
      (ae_of_all _ fun x => mul_nonneg (p1 x) (p2 x))]
  have hG0 : 0 ≤ 1 + ∫ x, h x * h' x ∂μ := by
    rw [← hI]; exact integral_nonneg fun x => mul_nonneg (p1 x) (p2 x)
  have h1 := likelihood_mass hg hG0 hG r
  rw [add_sub_cancel_left] at h1
  have hmm : AEStronglyMeasurable (fun w => waveRatio h w * waveRatio h' w) (poissonSample μ r) :=
    ((waveRatio_meas hm).mul (waveRatio_meas hm')).aestronglyMeasurable
  constructor
  · refine ⟨hmm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    simp only [e, h1]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmm]
    simp only [e, h1]; exact ENNReal.toReal_ofReal (Real.exp_pos _).le

include h0

theorem waveLaw_prob : IsProbabilityMeasure (waveLaw μ h) := by
  constructor
  have hi : Integrable (fun x => 1 + h x) μ := (integrable_const _).add (wave_int hm hb)
  rw [waveLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => by
        have := (abs_le.mp (hb x)).1
        change 0 ≤ 1 + h x
        linarith),
    integral_add (integrable_const _) (wave_int hm hb), h0]
  simp

theorem waveRatio_one (r : ℝ≥0) : MemLp (waveRatio h) 2 (poissonSample μ r) ∧
    ∫ w, waveRatio h w ∂poissonSample μ r = 1 := by
  refine ⟨(memLp_two_iff_integrable_sq (waveRatio_meas hm).aestronglyMeasurable).mpr
    ((waveRatio_mul hm hb hm hb h0 h0 r).1.congr (ae_of_all _ fun w => (sq _).symm)), ?_⟩
  have := (waveRatio_mul (h' := fun _ => 0) hm hb measurable_const (by simp) h0 (by simp) r).2
  simpa [waveRatio] using this

/-- The mean for the density 1+h. -/
theorem wave_mean (r : ℝ≥0) (X : Batch → ℝ) :
    ∫ w, X w ∂poissonSample (waveLaw μ h) r =
      ∫ w, waveRatio h w * X w ∂poissonSample μ r := by
  have := waveLaw_prob hm hb h0
  have hg : Measurable fun x => ENNReal.ofReal (1 + h x) := by fun_prop
  have h1 : poissonSample (waveLaw μ h) r = (poissonSample μ r).withDensity
      (likelihood fun x => ENNReal.ofReal (1 + h x)) := by
    unfold waveLaw at this ⊢
    exact poissonSample_density hg r
  rw [h1, integral_withDensity_eq_integral_toReal_smul (likelihood_meas hg)
    (ae_of_all _ fun w => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, waveRatio_eq hb]

end wave

/-! ### The bound -/

theorem size_memLp (r : ℝ≥0) : MemLp (fun w : Batch => (w.1:ℝ)) 2 (poissonSample μ r) := by
  have hN : Measurable fun w : Batch => (w.1:ℝ) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp measurable_size
  obtain ⟨-, p2, -⟩ := poisson_centered r
  rw [← poissonSample_size μ r] at p2
  have h1 : MemLp (fun w : Batch => (w.1:ℝ) - r) 2 (poissonSample μ r) :=
    (memLp_two_iff_integrable_sq (hN.sub_const _).aestronglyMeasurable).mpr
      (p2.comp_measurable measurable_size)
  exact (h1.add (memLp_const (r:ℝ))).ae_eq (ae_of_all _ fun w => by simp)

theorem size_mean (r : ℝ≥0) :
    ∫ w : Batch, (w.1:ℝ) ∂poissonSample μ r = ∫ k : ℕ, (k:ℝ) ∂poissonMeasure r := by
  rw [← poissonSample_size μ r, integral_map measurable_size.aemeasurable .of_discrete]

theorem cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ w, X w * Y w ∂P)^2 ≤ (∫ w, X w ^ 2 ∂P) * ∫ w, Y w ^ 2 ∂P := by
  have i1 := hX.integrable_sq
  have i2 := hY.integrable_sq
  have i3 : Integrable (fun w => X w * Y w) P := hX.integrable_mul hY
  have h (s : ℝ) : 0 ≤ (∫ w, Y w ^ 2 ∂P)*(s*s) + (2*∫ w, X w * Y w ∂P)*s + ∫ w, X w ^ 2 ∂P := by
    have h1 : 0 ≤ ∫ w, (X w + s*Y w)^2 ∂P := integral_nonneg fun w => sq_nonneg _
    have e : (fun w => (X w + s*Y w)^2) =
        fun w => X w ^ 2 + 2*s*(X w * Y w) + s*s*Y w ^ 2 := by ext w; ring
    have j1 : Integrable (fun w => X w ^ 2 + 2*s*(X w * Y w)) P := i1.add (i3.const_mul _)
    rw [e, integral_add j1 (i2.const_mul _), integral_add i1 (i3.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  linarith

/-- **The covariance bound (7.1).** The waves h_a are bounded by one, have integral zero and
disjoint supports. The left side has the means of m for the densities 1+h_a, and the mean size r is
the same for all. The bound holds for m minus every multiple of the sample size. -/
theorem covariance_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) {ι : Type*} [Fintype ι]
    {h : ι → ℝ → ℝ} (hm : ∀ a, Measurable (h a)) (hb : ∀ a x, |h a x| ≤ 1)
    (h0 : ∀ a, ∫ x, h a x ∂μ = 0) (hd : Pairwise fun a b => ∀ x, h a x * h b x = 0)
    {m : Batch → ℝ} (hL : MemLp m 2 (poissonSample μ r)) (β : ℝ) :
    (∑ a, ((∫ w, m w ∂poissonSample (waveLaw μ (h a)) r) - ∫ w, m w ∂poissonSample μ r))^2 ≤
      Var[fun w => m w - β*(w.1:ℝ); poissonSample μ r] *
        ∑ a, (Real.exp (r*∫ x, h a x ^ 2 ∂μ) - 1) := by
  classical
  set P := poissonSample μ r
  have hρ (a) := (waveRatio_one (hm a) (hb a) (h0 a) r).1
  have hρ1 (a) := (waveRatio_one (hm a) (hb a) (h0 a) r).2
  have hN : MemLp (fun w : Batch => (w.1:ℝ)) 2 P := size_memLp r
  let X (w : Batch) : ℝ := m w - β*(w.1:ℝ)
  have hX : MemLp X 2 P := hL.sub (hN.const_mul β)
  let ξ (a : ι) (w : Batch) : ℝ := waveRatio (h a) w - 1
  have hξ (a) : MemLp (ξ a) 2 P := (hρ a).sub (memLp_const 1)
  let R (w : Batch) : ℝ := ∑ a, ξ a w
  have hR : MemLp R 2 P := memLp_finsetSum _ fun a _ => hξ a
  have hX' : MemLp (fun w => X w - ∫ w', X w' ∂P) 2 P := hX.sub (memLp_const _)
  -- the covariance with one of the ratios
  have h1 (a) : ∫ w, (X w - ∫ w', X w' ∂P) * ξ a w ∂P =
      (∫ w, m w ∂poissonSample (waveLaw μ (h a)) r) - ∫ w, m w ∂P := by
    have := waveLaw_prob (hm a) (hb a) (h0 a)
    have i1 : Integrable (fun w => waveRatio (h a) w * X w) P := (hρ a).integrable_mul hX
    have i2 : Integrable (fun w => waveRatio (h a) w * m w) P := (hρ a).integrable_mul hL
    have i3 : Integrable (fun w => waveRatio (h a) w * (w.1:ℝ)) P := (hρ a).integrable_mul hN
    have i4 : Integrable (fun w => (∫ w', X w' ∂P)*ξ a w) P :=
      ((hξ a).integrable one_le_two).const_mul _
    have i5 : Integrable X P := hX.integrable one_le_two
    have i8 : Integrable (fun w => waveRatio (h a) w * X w - X w) P := i1.sub i5
    have i6 := hL.integrable one_le_two
    have i7 := (hN.integrable one_le_two).const_mul β
    have e : (fun w => (X w - ∫ w', X w' ∂P) * ξ a w) =
        fun w => waveRatio (h a) w * X w - X w - (∫ w', X w' ∂P)*ξ a w := by
      ext w; simp only [ξ]; ring
    have m1 : ∫ w, ξ a w ∂P = 0 := by
      simp only [ξ]
      rw [integral_sub ((hρ a).integrable one_le_two) (integrable_const _), hρ1]; simp
    have m2 : ∫ w, waveRatio (h a) w * X w ∂P =
        (∫ w, m w ∂poissonSample (waveLaw μ (h a)) r) - β*∫ k : ℕ, (k:ℝ) ∂poissonMeasure r := by
      have e2 : (fun w => waveRatio (h a) w * X w) =
          fun w => waveRatio (h a) w * m w - β*(waveRatio (h a) w * (w.1:ℝ)) := by
        ext w; simp only [X]; ring
      rw [e2, integral_sub i2 (i3.const_mul _), integral_const_mul,
        ← wave_mean (hm a) (hb a) (h0 a) r m,
        ← wave_mean (hm a) (hb a) (h0 a) r fun w => (w.1:ℝ), size_mean]
    have m3 : ∫ w, X w ∂P = (∫ w, m w ∂P) - β*∫ k : ℕ, (k:ℝ) ∂poissonMeasure r := by
      simp only [X]
      rw [integral_sub i6 i7, integral_const_mul, size_mean]
    rw [e, integral_sub i8 i4, integral_sub i1 i5, integral_const_mul, m1, m2, m3]
    ring
  have h2 : ∫ w, (X w - ∫ w', X w' ∂P) * R w ∂P =
      ∑ a, ((∫ w, m w ∂poissonSample (waveLaw μ (h a)) r) - ∫ w, m w ∂P) := by
    simp only [R, Finset.mul_sum]
    have q (a) : Integrable (fun w => (X w - ∫ w', X w' ∂P) * ξ a w) P :=
      hX'.integrable_mul (hξ a)
    rw [integral_finsetSum _ fun a _ => q a]
    exact Finset.sum_congr rfl fun a _ => h1 a
  -- the ratios are not correlated
  have h3 (a b) : ∫ w, ξ a w * ξ b w ∂P = Real.exp (r*∫ x, h a x * h b x ∂μ) - 1 := by
    obtain ⟨j1, j2⟩ := waveRatio_mul (hm a) (hb a) (hm b) (hb b) (h0 a) (h0 b) r
    have k1 := (hρ a).integrable one_le_two
    have k2 := (hρ b).integrable one_le_two
    have e : (fun w => ξ a w * ξ b w) = fun w => waveRatio (h a) w * waveRatio (h b) w -
        waveRatio (h a) w - waveRatio (h b) w + 1 := by ext w; simp only [ξ]; ring
    have q1 : Integrable (fun w => waveRatio (h a) w * waveRatio (h b) w - waveRatio (h a) w) P :=
      j1.sub k1
    have q2 : Integrable (fun w => waveRatio (h a) w * waveRatio (h b) w - waveRatio (h a) w -
        waveRatio (h b) w) P := q1.sub k2
    rw [e, integral_add q2 (integrable_const _), integral_sub q1 k2, integral_sub j1 k1, j2, hρ1,
      hρ1]
    simp
  have h4 : ∫ w, R w ^ 2 ∂P = ∑ a, (Real.exp (r*∫ x, h a x ^ 2 ∂μ) - 1) := by
    have e : (fun w => R w ^ 2) = fun w => ∑ a, ∑ b, ξ a w * ξ b w := by
      ext w; simp only [R]; rw [sq, Finset.sum_mul_sum]
    have q (a b) : Integrable (fun w => ξ a w * ξ b w) P := (hξ a).integrable_mul (hξ b)
    rw [e, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => q a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => q a b, Finset.sum_eq_single a]
    · rw [h3]; simp only [← sq]
    · intro b _ hab
      rw [h3]; simp [hd hab.symm]
    · simp
  have h5 := cauchy_schwarz hX' hR
  rw [h2, h4, ← variance_eq_integral hX.aemeasurable] at h5
  exact h5

end OracleCount.CLT
