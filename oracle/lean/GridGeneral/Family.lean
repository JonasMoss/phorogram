module

public import SharpRisk.BlockCounts
public import SharpRisk.MassVar
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Joint limit of the counts of finitely many cells

For any finite family of disjoint cells of one width D, with n D → ∞ and D → 0, the count errors
divided by √(n D) converge jointly in law to independent normal variables with variances f(x l),
where x l is the limit of the cell l. The cells may lie in one window or in several windows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk

variable {ι : Type*} [Fintype ι] {f g : ℝ → ℝ} {n : ℕ} {a : ι → ℝ} {D : ℝ} {t : ι → ℝ}

/-- A family of disjoint cells [a l, a l + D) in [0,1]. -/
structure Cells (a : ι → ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  left : ∀ l, 0 ≤ a l
  right : ∀ l, a l + D ≤ 1
  disj : ∀ l l', l ≠ l' → a l + D ≤ a l' ∨ a l' + D ≤ a l

/-- Indicator of the cell l. -/
def famInd (a : ι → ℝ) (D : ℝ) (l : ι) (u : ℝ) : ℝ :=
  (Ico (a l) (a l + D)).indicator (fun _ => 1) u

/-- Probability of the cell l. -/
def famProb (f : ℝ → ℝ) (a : ι → ℝ) (D : ℝ) (l : ι) : ℝ := prim f (a l + D) - prim f (a l)

/-- Centered linear combination of the cell indicators. -/
def famLin (f : ℝ → ℝ) (a : ι → ℝ) (D : ℝ) (t : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ l, t l * (famInd a D l u - famProb f a D l)

omit [Fintype ι] in
theorem famInd_01 (a : ι → ℝ) (D : ℝ) (l : ι) (u : ℝ) :
    famInd a D l u = 0 ∨ famInd a D l u = 1 := by
  unfold famInd; by_cases h : u ∈ Ico (a l) (a l + D) <;> simp [h]

omit [Fintype ι] in
theorem famInd_measurable (a : ι → ℝ) (D : ℝ) (l : ι) : Measurable (famInd a D l) :=
  measurable_const.indicator measurableSet_Ico

theorem famLin_measurable (f : ℝ → ℝ) (a : ι → ℝ) (D : ℝ) (t : ι → ℝ) :
    Measurable (famLin f a D t) :=
  Finset.measurable_fun_sum _ fun l _ => ((famInd_measurable a D l).sub_const _).const_mul _

omit [Fintype ι] in
theorem famInd_integrable (hD : Dens f g) (a : ι → ℝ) (D : ℝ) (l : ι) :
    Integrable (famInd a D l) (densLaw f) := by
  have := hD.prob
  exact (integrable_const 1).indicator measurableSet_Ico

omit [Fintype ι] in
theorem famInd_mean (hD : Dens f g) (hc : Cells a D) (l : ι) :
    ∫ u, famInd a D l u ∂densLaw f = famProb f a D l := by
  unfold famInd
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    densLaw_Ico hD (hc.left l) (by linarith [hc.pos]) (hc.right l), famProb]

omit [Fintype ι] in
theorem famProb_mem (hD : Dens f g) (hc : Cells a D) (l : ι) : famProb f a D l ∈ Icc (0:ℝ) 1 := by
  have := hD.prob
  rw [famProb, ← densLaw_Ico hD (hc.left l) (by linarith [hc.pos]) (hc.right l)]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem famLin_bound (hD : Dens f g) (hc : Cells a D) (u : ℝ) :
    |famLin f a D t u| ≤ ∑ l, |t l| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have h2 := famProb_mem hD hc l
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
  rcases famInd_01 a D l u with h | h <;> rw [h] <;> constructor <;> linarith [h2.1, h2.2]

theorem famLin_mean (hD : Dens f g) (hc : Cells a D) : ∫ u, famLin f a D t u ∂densLaw f = 0 := by
  have := hD.prob
  have hi (l : ι) := famInd_integrable hD a D l
  have hi' (l : ι) : Integrable (fun u => t l * (famInd a D l u - famProb f a D l)) (densLaw f) :=
    ((hi l).sub (integrable_const _)).const_mul _
  unfold famLin
  rw [integral_finsetSum _ fun l _ => hi' l]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul, integral_sub (hi l) (integrable_const _), famInd_mean hD hc]
  simp

omit [Fintype ι] in
/-- The cells are disjoint. -/
theorem famInd_mul (hc : Cells a D) {l l' : ι} (h : l ≠ l') (u : ℝ) :
    famInd a D l u * famInd a D l' u = 0 := by
  unfold famInd
  by_cases h2 : u ∈ Ico (a l) (a l + D)
  · by_cases h3 : u ∈ Ico (a l') (a l' + D)
    · exfalso
      rcases hc.disj l l' h with h4 | h4
      · linarith [h2.2, h3.1]
      · linarith [h3.2, h2.1]
    · simp [h3]
  · simp [h2]

theorem famLin_sq (hD : Dens f g) (hc : Cells a D) :
    ∫ u, famLin f a D t u ^ 2 ∂densLaw f =
      ∑ l, t l ^ 2 * famProb f a D l - (∑ l, t l * famProb f a D l)^2 := by
  have := hD.prob
  have hi (l : ι) := famInd_integrable hD a D l
  set c := ∑ l, t l * famProb f a D l
  have e1 (u : ℝ) : famLin f a D t u ^ 2 =
      ∑ l, (t l ^ 2 - 2 * c * t l) * famInd a D l u + c^2 := by
    have h2 : famLin f a D t u = ∑ l, t l * famInd a D l u - c := by
      simp only [famLin, mul_sub, Finset.sum_sub_distrib, c]
    have h3 : (∑ l, t l * famInd a D l u)^2 = ∑ l, t l ^ 2 * famInd a D l u := by
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single l]
      · rcases famInd_01 a D l u with h | h <;> rw [h] <;> ring
      · intro l' _ hne
        calc _ = t l * t l' * (famInd a D l u * famInd a D l' u) := by ring
          _ = 0 := by rw [famInd_mul hc hne.symm, mul_zero]
      · simp
    have h4 : ∑ l, 2 * c * t l * famInd a D l u = 2 * (∑ l, t l * famInd a D l u) * c := by
      rw [mul_right_comm, Finset.mul_sum Finset.univ (fun l => t l * famInd a D l u)]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h2, sub_sq, h3]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h4]
  simp_rw [e1]
  rw [integral_add (integrable_finsetSum _ fun l _ => (hi l).const_mul _) (integrable_const _),
    integral_finsetSum _ fun l _ => (hi l).const_mul _]
  simp_rw [integral_const_mul, famInd_mean hD hc, sub_mul, Finset.sum_sub_distrib]
  have h5 : ∑ l, 2 * c * t l * famProb f a D l = 2 * c * c := by
    conv_rhs => rw [show 2 * c * c = 2 * c * ∑ l, t l * famProb f a D l from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h5]; simp; ring

/-! ### The normalized counts and their limit -/

/-- Normalized count errors of the family. -/
def famVec (f : ℝ → ℝ) (a : ι → ℝ) (D : ℝ) (X : Fin n → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun l => (√(n*D))⁻¹ * (n * massErr f X (a l) (a l + D))

omit [Fintype ι] in
theorem famVec_measurable (f : ℝ → ℝ) (a : ι → ℝ) (D : ℝ) :
    Measurable (famVec f a D (n := n)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun _ =>
    ((measurable_massErr_left f n _ _).const_mul _).const_mul _)

theorem famVec_inner (f : ℝ → ℝ) (a : ι → ℝ) (D : ℝ) (X : Fin n → ℝ) (t : EuclideanSpace ℝ ι) :
    ⟪famVec f a D X, t⟫ = ∑ i, (√(n*D))⁻¹ * famLin f a D (fun l => t l) (X i) := by
  have h (l : ι) : (n:ℝ) * massErr f X (a l) (a l + D) =
      ∑ i, (famInd a D l (X i) - famProb f a D l) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold massErr sampleMass famInd famProb
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, mul_div_cancel₀ _ hn']
    simp only [indicator_apply, mem_Ico]
  simp only [famLin, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [famVec, RCLike.inner_apply, conj_trivial, h, ← Finset.mul_sum]
  ring

/-- The limit: independent normal variables with variances b l. The variables are chosen from
`gaussLaw` by the injective map e. -/
def famLimit (b : ι → ℝ) (e : ι → ℕ) (ξ : ℕ → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun l => √(b l) * ξ (e l)

omit [Fintype ι] in
theorem famLimit_measurable (b : ι → ℝ) (e : ι → ℕ) : Measurable (famLimit b e) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun l =>
    (measurable_pi_apply (e l)).const_mul _)

theorem famLimit_charFun {b : ι → ℝ} (hb : ∀ l, 0 ≤ b l) {e : ι → ℕ} (he : Function.Injective e)
    (t : EuclideanSpace ℝ ι) : charFun (gaussLaw.map (famLimit b e)) t =
      Complex.exp (-((∑ l, t l ^ 2 * b l : ℝ) : ℂ)/2) := by
  have h1 : Measurable fun (ξ : ℕ → ℝ) (l : ι) => ξ (e l) :=
    measurable_pi_iff.2 fun l => measurable_pi_apply _
  have h2 : gaussLaw.map (fun ξ => (WithLp.toLp 2 fun l => ξ (e l) : EuclideanSpace ℝ ι)) =
      stdGaussian (EuclideanSpace ℝ ι) := by
    have h3 : gaussLaw.map (fun ξ (l : ι) => ξ (e l)) =
        Measure.pi fun _ : ι => gaussianReal 0 1 := by
      rw [gaussLaw, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1)
        he, Measure.infinitePi_eq_pi]
    rw [← map_pi_eq_stdGaussian, ← h3, Measure.map_map (WithLp.measurable_toLp 2 _) h1]
    rfl
  have h4 : Measurable fun ξ : ℕ → ℝ =>
      (WithLp.toLp 2 fun l => ξ (e l) : EuclideanSpace ℝ ι) := (WithLp.measurable_toLp 2 _).comp h1
  let s : EuclideanSpace ℝ ι := WithLp.toLp 2 fun l => √(b l) * t l
  have h3 : charFun (gaussLaw.map (famLimit b e)) t =
      charFun (stdGaussian (EuclideanSpace ℝ ι)) s := by
    rw [← h2, charFun_apply, charFun_apply,
      integral_map (famLimit_measurable b e).aemeasurable (by fun_prop),
      integral_map h4.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [famLimit, s, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 3
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h3, charFun_stdGaussian, ← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  congr 4
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [s]
  rw [mul_pow, Real.sq_sqrt (hb l), mul_comm]

/-- Limit of the scaled variance. -/
theorem famLin_var_tendsto (hD : Dens f g) {a : ℕ → ι → ℝ} {D : ℕ → ℝ} {x : ι → ℝ}
    (hc : ∀ᶠ n in atTop, Cells (a n) (D n)) (ha : ∀ l, Tendsto (a · l) atTop (𝓝 (x l)))
    (hD0 : Tendsto D atTop (𝓝 0)) (t : ι → ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, ((√(n * D n))⁻¹ * famLin f (a n) (D n) t u) ^ 2 ∂densLaw f)
      atTop (𝓝 (∑ l, t l ^ 2 * f (x l))) := by
  have hr (l : ι) : Tendsto (fun n => a n l + D n) atTop (𝓝 (x l)) := by
    simpa using (ha l).add hD0
  have hp (l : ι) : Tendsto (fun n => famProb f (a n) (D n) l / D n) atTop (𝓝 (f (x l))) := by
    refine (mean_tendsto hD.cont (hc.mono fun n h => ?_) (ha l) (hr l)).congr fun n => ?_
    · linarith [h.pos]
    · rw [famProb, add_sub_cancel_left]
  have hp0 (l : ι) : Tendsto (fun n => famProb f (a n) (D n) l) atTop (𝓝 0) := by
    have := (((prim_cont hD.cont).tendsto _).comp (hr l)).sub
      (((prim_cont hD.cont).tendsto _).comp (ha l))
    rwa [sub_self] at this
  have h1 : Tendsto (fun n => ∑ l, t l ^ 2 * (famProb f (a n) (D n) l / D n) -
      (∑ l, t l * famProb f (a n) (D n) l) * ∑ l, t l * (famProb f (a n) (D n) l / D n)) atTop
      (𝓝 (∑ l, t l ^ 2 * f (x l) - (∑ l, t l * 0) * ∑ l, t l * f (x l))) :=
    (tendsto_finsetSum _ fun l _ => (hp l).const_mul _).sub
      ((tendsto_finsetSum _ fun l _ => (hp0 l).const_mul _).mul
        (tendsto_finsetSum _ fun l _ => (hp l).const_mul _))
  simp only [mul_zero, Finset.sum_const_zero, zero_mul, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hc] with n hn hcn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hDn := hcn.pos
  simp only [mul_pow]
  rw [integral_const_mul, famLin_sq hD hcn, inv_pow, Real.sq_sqrt (by positivity)]
  simp only [← mul_div_assoc, ← Finset.sum_div]
  field_simp

/-- **Joint limit of the counts of a family of cells.** -/
theorem famVec_tendsto (hD : Dens f g) {a : ℕ → ι → ℝ} {D : ℕ → ℝ} {x : ι → ℝ} {e : ι → ℕ}
    (he : Function.Injective e) (hc : ∀ᶠ n in atTop, Cells (a n) (D n))
    (ha : ∀ l, Tendsto (a · l) atTop (𝓝 (x l))) (hD0 : Tendsto D atTop (𝓝 0))
    (hnD : Tendsto (fun n : ℕ => (n:ℝ) * D n) atTop atTop)
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)} {ν : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ ι)) =
      (iidLaw (densLaw f) n).map (famVec f (a n) (D n)))
    (hν : (ν : Measure (EuclideanSpace ℝ ι)) = gaussLaw.map (famLimit (fun l => f (x l)) e)) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  have := hD.prob
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [hμ, hν]
  rw [famLimit_charFun (fun l => hD.nonneg _) he]
  let s (n : ℕ) : ℝ := (√(n * D n))⁻¹
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnD)
  -- the first few n, where the family need not lie in [0,1], are replaced by zero
  let Y (n : ℕ) (u : ℝ) : ℝ :=
    if Cells (a n) (D n) then s n * famLin f (a n) (D n) (fun l => t l) u else 0
  have hβ : Tendsto (fun n => s n * ∑ l, |t l|) atTop (𝓝 0) := by simpa using hs.mul_const _
  have hv : Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, Y n u ^ 2 ∂densLaw f) atTop
      (𝓝 (∑ l, t l ^ 2 * f (x l))) := by
    refine (famLin_var_tendsto hD hc ha hD0 fun l => t l).congr' ?_
    filter_upwards [hc] with n hn
    simp only [Y, ite_eq_left hn, s]
  refine (charFun_row (μ := densLaw f) (Y := Y) (fun n => ?_) (fun n u => ?_) hβ (fun n => ?_)
    hv).congr' ?_
  · by_cases h : Cells (a n) (D n)
    · simp only [Y, ite_eq_left h]; exact (famLin_measurable _ _ _ _).const_mul _
    · simp only [Y, ite_eq_right h]; exact measurable_const
  · have h0 : 0 ≤ s n := by positivity
    by_cases h : Cells (a n) (D n)
    · simp only [Y, ite_eq_left h]
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (famLin_bound hD h u) h0
    · simp only [Y, ite_eq_right h, abs_zero]; positivity
  · by_cases h : Cells (a n) (D n)
    · simp only [Y, ite_eq_left h]; rw [integral_const_mul, famLin_mean hD h, mul_zero]
    · simp only [Y, ite_eq_right h, integral_zero]
  · filter_upwards [hc] with n hn
    rw [charFun_apply, integral_map (famVec_measurable f _ _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [famVec_inner, s, Y, ite_eq_left hn]
    rw [mul_comm]

/-- Open events with a deterministic error that tends to a limit. -/
theorem open_lower {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [TopologicalSpace.PseudoMetrizableSpace F]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (h : Tendsto μ atTop (𝓝 ν))
    {u : ℕ → F} {u' : F} (hu : Tendsto u atTop (𝓝 u')) {W : Set (E × F)} (hW : IsOpen W) :
    (ν : Measure E) {ξ | (ξ, u') ∈ W} ≤
      liminf (fun n => (μ n : Measure E) {ξ | (ξ, u n) ∈ W}) atTop := by
  have h1 : Tendsto (fun n => (μ n).prod (diracProba (u n))) atTop (𝓝 (ν.prod (diracProba u'))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (ν, diracProba u')).comp
      (h.prodMk_nhds ((continuous_diracProba.tendsto u').comp hu))
  have h2 (ρ : ProbabilityMeasure E) (v : F) :
      (ρ.prod (diracProba v) : Measure (E × F)) W = (ρ : Measure E) {ξ | (ξ, v) ∈ W} := by
    have : (diracProba v : Measure F) = Measure.dirac v := rfl
    rw [ProbabilityMeasure.toMeasure_prod, this, Measure.prod_dirac,
      Measure.map_apply (by fun_prop) hW.measurableSet]
    rfl
  have h3 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h1 hW
  simpa only [h2] using h3

end OracleCount.GridGeneral
