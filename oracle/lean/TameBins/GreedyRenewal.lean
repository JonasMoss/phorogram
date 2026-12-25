module

public import TameBins.GreedyBin
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The greedy rule: renewal, and the moments of one bin

The gaps seen from the end of a greedy bin are independent of its size and length, and have the law
of independent exponential gaps. The length has an exponential moment and the mean `2 e^(-1/2)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Greedy

theorem measurableSet_size (k : ℕ) : MeasurableSet {w | size w = k} :=
  measurable_size (measurableSet_singleton _)

/-- Split an integral by the size of the bin. -/
theorem lintegral_split {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂gapLaw = ∑' j : ℕ, ∫⁻ w, {w | size w = j + 1}.indicator F w ∂gapLaw := by
  rw [← lintegral_tsum fun j => (hF.indicator (measurableSet_size _)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_size_ne_zero] with w hw
  rw [tsum_eq_single (size w - 1) fun j hj =>
    indicator_of_notMem (show w ∉ {w | size w = j + 1} from fun h => hj (by
      have : size w = j + 1 := h
      omega)) _]
  exact (indicator_of_mem (show w ∈ {w | size w = size w - 1 + 1} from
    (Nat.succ_pred_eq_of_ne_zero hw).symm) _).symm

/-- **Renewal**, for integrals of products. -/
theorem lintegral_renewal {G : ℕ × ℝ → ℝ≥0∞} (hG : Measurable G) {h : (ℕ → ℝ) → ℝ≥0∞}
    (hh : Measurable h) : ∫⁻ w, G (size w, len w) * h (rest w) ∂gapLaw =
      (∫⁻ w, G (size w, len w) ∂gapLaw) * ∫⁻ w, h w ∂gapLaw := by
  have hg : ∀ j : ℕ, Measurable fun x : ℝ => G (j + 1, max x (1 / 2) + (j + 1 - 1 : ℕ) / 2) :=
    fun j => hG.comp (by fun_prop)
  have key : ∀ {h : (ℕ → ℝ) → ℝ≥0∞} (_ : Measurable h) (j : ℕ),
      ∫⁻ w, {w | size w = j + 1}.indicator (fun w => G (size w, len w) * h (rest w)) w ∂gapLaw =
      (∫⁻ x, G (j + 1, max x (1 / 2) + (j + 1 - 1 : ℕ) / 2) *
        ENNReal.ofReal (stop j (max 0 (1 / 2 - x))) ∂expMeasure 1) * ∫⁻ w, h w ∂gapLaw :=
    fun {h} hh j => by
      rw [← lintegral_closes (hg j) hh j]
      refine lintegral_congr fun w => ?_
      by_cases hw : size w = j + 1
      · rw [indicator_of_mem (show w ∈ {w | size w = j + 1} from hw),
          indicator_of_mem (show w ∈ {w | size w = j + 1} from hw), len, hw, lenOf]
      · rw [indicator_of_notMem (show w ∉ {w | size w = j + 1} from hw),
          indicator_of_notMem (show w ∉ {w | size w = j + 1} from hw)]
  have hm : Measurable fun w => G (size w, len w) :=
    hG.comp (measurable_size.prodMk measurable_len)
  have h1 := lintegral_split (F := fun w => G (size w, len w) * 1) (hm.mul measurable_const)
  rw [lintegral_split (F := fun w => G (size w, len w) * h (rest w))
    (hm.mul (hh.comp measurable_rest))]
  simp only [key hh]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have h2 := fun j => key (h := fun _ => 1) measurable_const j
  simp only [mul_one, lintegral_const, measure_univ] at h1 h2
  rw [h1]
  exact tsum_congr fun j => (h2 j).symm

/-- The joint law of the size and the length of a greedy bin. -/
def binLaw : Measure (ℕ × ℝ) := gapLaw.map fun w => (size w, len w)

theorem measurable_bin : Measurable fun w => (size w, len w) :=
  measurable_size.prodMk measurable_len

instance : IsProbabilityMeasure binLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_bin.aemeasurable).2 inferInstance

theorem gapLaw_renewal {S : Set (ℕ × ℝ)} (hS : MeasurableSet S) {T : Set (ℕ → ℝ)}
    (hT : MeasurableSet T) :
    gapLaw {w | (size w, len w) ∈ S ∧ rest w ∈ T} = binLaw S * gapLaw T := by
  have h := lintegral_renewal (measurable_one.indicator hS) (measurable_one.indicator hT)
  rw [lintegral_indicator_one hT] at h
  have hm : MeasurableSet {w | (size w, len w) ∈ S ∧ rest w ∈ T} :=
    (measurable_bin hS).inter (measurable_rest hT)
  rw [binLaw, Measure.map_apply measurable_bin hS, ← lintegral_indicator_one (measurable_bin hS),
    ← lintegral_indicator_one hm]
  refine Eq.trans (lintegral_congr fun w => ?_) h
  by_cases h1 : (size w, len w) ∈ S <;> by_cases h2 : rest w ∈ T <;> simp [indicator, h1, h2]

/-- **Renewal.** The new gaps are independent of the size and the length of the bin, and have the
same law as the old ones. -/
theorem map_renewal :
    gapLaw.map (fun w => ((size w, len w), rest w)) = binLaw.prod gapLaw := by
  refine (Measure.prod_eq fun S T hS hT => ?_).symm
  rw [Measure.map_apply (measurable_bin.prodMk measurable_rest) (hS.prod hT)]
  exact gapLaw_renewal hS hT

theorem map_rest : gapLaw.map rest = gapLaw := by
  ext T hT
  have := gapLaw_renewal MeasurableSet.univ hT
  simp only [mem_univ, true_and, measure_univ, one_mul] at this
  rw [Measure.map_apply measurable_rest hT]
  exact this

theorem indepFun_rest : IndepFun (fun w => (size w, len w)) rest gapLaw := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_bin.aemeasurable
    measurable_rest.aemeasurable, map_renewal, map_rest, binLaw]

/-- Integrals of functions of the size. -/
theorem lintegral_size (f : ℕ → ℝ≥0∞) : ∫⁻ w, f (size w) ∂gapLaw =
    ∑' j : ℕ, f (j + 1) * ENNReal.ofReal (sparse (j + 1)) := by
  rw [lintegral_split (F := fun w => f (size w)) ((measurable_of_countable f).comp measurable_size)]
  refine tsum_congr fun j => ?_
  rw [← gapLaw_size, ← lintegral_indicator_const (measurableSet_size _)]
  refine lintegral_congr fun w => ?_
  by_cases hw : size w = j + 1
  · rw [indicator_of_mem (show w ∈ {w | size w = j + 1} from hw),
      indicator_of_mem (show w ∈ {w | size w = j + 1} from hw), hw]
  · rw [indicator_of_notMem (show w ∉ {w | size w = j + 1} from hw),
      indicator_of_notMem (show w ∉ {w | size w = j + 1} from hw)]

theorem integrable_size {f : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k) {a : ℝ}
    (h : HasSum (fun j => f (j + 1) * sparse (j + 1)) a) :
    Integrable (fun w => f (size w)) gapLaw ∧ ∫ w, f (size w) ∂gapLaw = a := by
  have hm : Measurable fun w => f (size w) := (measurable_of_countable f).comp measurable_size
  have h1 : ∫⁻ w, ENNReal.ofReal (f (size w)) ∂gapLaw = ENNReal.ofReal a := by
    rw [lintegral_size fun k => ENNReal.ofReal (f k), ← h.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (h0 _) (sparse_nonneg _)) h.summable]
    exact tsum_congr fun j => (ENNReal.ofReal_mul (h0 _)).symm
  constructor
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => h0 _), h1]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => h0 _)
      hm.aestronglyMeasurable, h1, ENNReal.toReal_ofReal
        (h.nonneg fun k => mul_nonneg (h0 _) (sparse_nonneg _))]

/-! ### The length -/

theorem integrable_expMeasure {g : ℝ → ℝ} (hg : Measurable g)
    (h : IntegrableOn (fun x => exp (-x) * g x) (Ioi 0)) (h0 : ∀ x, 0 < x → 0 ≤ g x) :
    Integrable g (expMeasure 1) ∧ ∫ x, g x ∂expMeasure 1 = ∫ x in Ioi 0, exp (-x) * g x := by
  have hp : ∀ᵐ x ∂expMeasure 1, 0 ≤ g x := ae_pos_expMeasure.mono h0
  have hq : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ exp (-x) * g x :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx =>
      mul_nonneg (exp_pos _).le (h0 x hx))
  have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂expMeasure 1 =
      ENNReal.ofReal (∫ x in Ioi 0, exp (-x) * g x) := by
    rw [lintegral_expMeasure hg.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal h hq]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (exp_pos _).le).symm
  constructor
  · refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hp, h1]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hp hg.aestronglyMeasurable, h1,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hq)]

theorem mean_expMeasure : Integrable (fun x => x) (expMeasure 1) ∧ ∫ x, x ∂expMeasure 1 = 1 := by
  have h1 : IntegrableOn (fun x : ℝ => exp (-x) * x) (Ioi 0) := by
    simpa [show (2:ℝ) - 1 = 1 by norm_num] using Real.GammaIntegral_convergent (s := 2) two_pos
  have h2 : ∫ x in Ioi (0:ℝ), exp (-x) * x = 1 := by
    have := Real.Gamma_eq_integral (s := 2) two_pos
    simpa [show (2:ℝ) - 1 = 1 by norm_num, Real.Gamma_two] using this.symm
  have := integrable_expMeasure measurable_id h1 fun x hx => hx.le
  exact ⟨this.1, this.2.trans h2⟩

theorem integrable_first {g : ℝ → ℝ} (hg : Integrable g (expMeasure 1)) :
    Integrable (fun w => g (w 0)) gapLaw ∧
      ∫ w, g (w 0) ∂gapLaw = ∫ x, g x ∂expMeasure 1 := by
  have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) 0
  refine ⟨hp.integrable_comp_of_integrable hg, ?_⟩
  have h := integral_map (μ := gapLaw) hp.measurable.aemeasurable (f := g)
    (by rw [gapLaw, hp.map_eq]; exact hg.aestronglyMeasurable)
  rw [gapLaw, hp.map_eq] at h
  exact h.symm

/-- The size has mean `2 e^(-1/2)`. -/
theorem integral_size : Integrable (fun w => (size w : ℝ)) gapLaw ∧
    ∫ w, (size w : ℝ) ∂gapLaw = 2 * exp (-(1 / 2)) :=
  integrable_size (f := fun k => k) (fun k => k.cast_nonneg) (by simpa using hasSum_mul_sparse)

theorem integral_state : Integrable state gapLaw ∧
    ∫ w, state w ∂gapLaw = exp (-(1 / 2)) - 1 / 2 := by
  have hm : Measurable fun x : ℝ => 2 * max 0 (1 / 2 - x) := by fun_prop
  have h0 : ∀ x : ℝ, 0 ≤ 2 * max 0 (1 / 2 - x) := fun x => by positivity
  have h1 := lintegral_first (g := fun x => 2 * x) (by fun_prop) fun x hx => by positivity
  rw [first_two_mul] at h1
  have h2 : Integrable (fun x : ℝ => 2 * max 0 (1 / 2 - x)) (expMeasure 1) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0), h1]
    exact ENNReal.ofReal_lt_top
  have h3 : ∫ x : ℝ, 2 * max 0 (1 / 2 - x) ∂expMeasure 1 = 2 * exp (-(1 / 2)) - 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable, h1,
      ENNReal.toReal_ofReal]
    linarith [add_one_le_exp (-(1 / 2 : ℝ))]
  have h4 := integrable_first h2
  rw [h3, integral_const_mul] at h4
  refine ⟨(h4.1.const_mul (1 / 2)).congr (Eventually.of_forall fun w => ?_), ?_⟩
  · simp [state]
  · have : ∫ w, state w ∂gapLaw = ∫ w, max 0 (1 / 2 - w 0) ∂gapLaw := rfl
    rw [this]; linarith [h4.2]

/-- **The mean length.** -/
theorem integral_len : Integrable len gapLaw ∧ ∫ w, len w ∂gapLaw = 2 * exp (-(1 / 2)) := by
  have h1 := integrable_first mean_expMeasure.1
  have h2 := integral_state
  have h3 := integral_size
  have e : len =ᵐ[gapLaw] fun w => w 0 + state w + (size w * (1 / 2) - 1 / 2) := by
    filter_upwards [ae_size_ne_zero] with w hw
    rw [add_state, len, lenOf, Nat.cast_pred (Nat.pos_of_ne_zero hw)]; ring
  have h4 : Integrable (fun w => (size w : ℝ) * (1 / 2) - 1 / 2) gapLaw :=
    (h3.1.mul_const _).sub (integrable_const _)
  have h5 : Integrable (fun w => w 0 + state w) gapLaw := h1.1.add h2.1
  refine ⟨(h5.add h4).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_add h5 h4, integral_add h1.1 h2.1, h1.2,
    mean_expMeasure.2, h2.2, integral_sub (h3.1.mul_const _) (integrable_const _),
    integral_mul_const, h3.2]
  simp; ring

private theorem rate_lt : exp (1 / 8) * rho < 1 := by
  have h : exp (5 / 8) ^ 8 < 2 ^ 8 := by
    rw [← exp_natCast_mul]
    have h1 : exp (((8:ℕ) : ℝ) * (5 / 8)) = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
    rw [h1]
    calc exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr; exact exp_one_lt_d9
      _ < _ := by norm_num
  have h2 := lt_of_pow_lt_pow_left₀ 8 (by norm_num) h
  have h3 : exp (1 / 8) * rho = exp (5 / 8) / 2 := by
    rw [rho, ← mul_div_assoc, ← exp_add]; norm_num
  rw [h3]; linarith

/-- **An exponential moment of the length.** -/
theorem integrable_exp_len : Integrable (fun w => exp (1 / 8 * len w)) gapLaw := by
  have h1 : Integrable (fun x : ℝ => exp (1 / 4 * x)) (expMeasure 1) := by
    refine (integrable_expMeasure (by fun_prop) ?_ fun x _ => (exp_pos _).le).1
    refine (integrableOn_exp_mul_Ioi (a := -(3 / 4)) (by norm_num) 0).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    rw [← exp_add]; ring_nf
  have h2 : Summable fun j : ℕ => exp (1 / 8 * (j + 1 : ℕ)) * sparse (j + 1) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (exp_pos _).le (sparse_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (sparse_le j) (exp_pos _).le) ?_
    have := (summable_geometric_of_lt_one (mul_pos (exp_pos _) rho_pos).le rate_lt).mul_left
      (exp (1 / 8) * big)
    refine this.congr fun j => ?_
    rw [mul_pow, ← exp_natCast_mul]
    have : exp (1 / 8 * (j + 1 : ℕ)) = exp (1 / 8) * exp (j * (1 / 8)) := by
      rw [← exp_add]; push_cast; ring_nf
    rw [this]; ring
  have h3 := (integrable_size (f := fun k => exp (1 / 8 * k)) (fun k => (exp_pos _).le) h2.hasSum).1
  refine (((integrable_first h1).1.add h3).const_mul (exp (1 / 8))).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_pos_gapLaw] with w hw
  rw [norm_of_nonneg (exp_pos _).le]
  have h4 : len w ≤ w 0 + 1 / 2 + size w / 2 := by
    have h5 : ((size w - 1 : ℕ) : ℝ) ≤ size w := by exact_mod_cast Nat.sub_le _ _
    have h6 : max (w 0) (1 / 2) ≤ w 0 + 1 / 2 := max_le (by linarith) (by linarith [hw 0])
    rw [len, lenOf]; linarith
  have h7 : exp (1 / 8 * len w) ≤ exp (1 / 8) * exp (1 / 8 * w 0 + 1 / 16 * size w) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  refine h7.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  simp only [Pi.add_apply]
  rcases le_total (1 / 4 * w 0) (1 / 8 * size w) with h | h
  · exact (exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (exp_pos _).le)
  · exact (exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (exp_pos _).le)

/-- All moments of the length are finite. -/
theorem memLp_len (p : ℝ≥0) : MemLp len p gapLaw := by
  refine memLp_of_mem_interior_integrableExpSet ?_ p
  refine mem_interior.2 ⟨Iio (1 / 8), fun t ht => ?_, isOpen_Iio, by norm_num⟩
  refine integrable_exp_len.mono' (by fun_prop : Measurable _).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [norm_of_nonneg (exp_pos _).le]
  have : t < 1 / 8 := ht
  exact exp_le_exp.2 (by nlinarith [half_le_len w])

end TameBins.Greedy
