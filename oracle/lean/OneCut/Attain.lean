module
public import OneCut.Lower
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # The sum over the nodes is attained

`prior` is the law of the tree that cuts each node independently with its best probability. The
rule `rule` weighs this law by the likelihood of the path. For small θ a node with a free choice
has only uncut nodes below it, and then the likelihood has mean one over the prior (`prior_mean`).
By `ref_test` its mean over the path is one for each tree, so the rule has the prior as its marginal
and attains the bound.

* `node_sum`: the least price of a rule is `fixedCost` minus the sum over the nodes.
* `info_gain`: the gain from information on a long interval tends to `gainRate Q θ`. -/
open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk Information

variable {Q : Pattern} {θ x : ℝ}

/-- A node with a free choice has no free choice below it. -/
def Sep (Q : Pattern) (θ : ℝ) : Prop := ∀ j, Q.p j*(1+4*θ) ≤ 1-4*θ

theorem exists_sep (Q : Pattern) : ∃ θ₀ > 0, θ₀ ≤ 1/8 ∧ ∀ θ ≤ θ₀, Sep Q θ := by
  have : Nonempty (Fin Q.k) := ⟨⟨0,Q.kpos⟩⟩
  obtain ⟨b,hb⟩ := Finite.exists_max Q.p
  have h0 := Q.pos b
  have h1 := Q.p_lt b
  refine ⟨(1-Q.p b)/8,by linarith,by linarith,fun θ hθ j => ?_⟩
  have hj := hb j
  have h2 := Q.pos j
  nlinarith

theorem Sep.low (h : Sep Q θ) (hθ : 0 < θ) (hq : prob Q θ x ≠ 1) (j : Fin Q.k) :
    Low Q θ (x+log (Q.p j)) := by
  have hκ : (0:ℝ) < dof Q := Nat.cast_pos.mpr (dof_pos Q)
  have ha : bias Q x < dof Q+4*dof Q*θ := by
    by_contra hh
    exact hq (best_high hκ hθ (not_lt.mp hh))
  have hp := Q.pos j
  have h1 := (Q.p_lt j).le
  have h3 : Q.p j^3 ≤ Q.p j := by nlinarith [mul_nonneg hp.le hp.le,mul_nonneg hp.le (sub_nonneg.mpr h1)]
  have hb : bias Q (x+log (Q.p j)) = Q.p j^3*bias Q x := by rw [bias,bias,exp3_child]; ring
  have hb0 : 0 < bias Q x := mul_pos (beta_pos Q) (exp_pos _)
  rw [Low,hb]
  calc Q.p j^3*bias Q x ≤ Q.p j*(dof Q+4*dof Q*θ) := mul_le_mul h3 ha.le hb0.le hp.le
    _ = dof Q*(Q.p j*(1+4*θ)) := by ring
    _ ≤ dof Q*(1-4*θ) := mul_le_mul_of_nonneg_left (h j) hκ.le
    _ = _ := by ring

theorem ref_low (N : ℕ) : ∀ x w, Low Q θ x → ref Q θ N x w = exp (3*x)/12 := by
  induction N with
  | zero => exact fun _ _ _ => rfl
  | succ N ih =>
    intro x w hx
    rw [ref,node,hx.prob,bias_split Q x]
    simp only [ih _ _ (hx.mono (child_lt Q _ x))]
    simp [lmix]

/-- The tree that cuts the root and continues with the trees c. -/
def join (Q : Pattern) (c : Fin Q.k → PTree (one Q)) : PTree (one Q) := .node () c

/-- Each node is cut independently with its best probability. -/
def prior (Q : Pattern) (θ : ℝ) : ℕ → ℝ → Measure (PTree (one Q))
  | 0, _ => Measure.dirac .leaf
  | N+1, x => ENNReal.ofReal (1-prob Q θ x) • Measure.dirac .leaf+
      ENNReal.ofReal (prob Q θ x) •
        (Measure.pi fun j : Fin Q.k => prior Q θ N (x+log (Q.p j))).map (join Q)

theorem node_measurable : Measurable (join Q) := by
  have : DiscreteMeasurableSpace (Fin Q.k → PTree (one Q)) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  exact Measurable.of_discrete

theorem prior_prob (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (N : ℕ) (x : ℝ) :
    IsProbabilityMeasure (prior Q θ N x) := by
  induction N generalizing x with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  | succ N ih =>
    have := fun j : Fin Q.k => ih (x+log (Q.p j))
    have hq := (prob_spec (Q := Q) hθ hθ' x).mem
    have hm : IsProbabilityMeasure ((Measure.pi fun j : Fin Q.k =>
        prior Q θ N (x+log (Q.p j))).map (join Q)) :=
      (Measure.isProbabilityMeasure_map_iff node_measurable.aemeasurable).2 inferInstance
    constructor
    rw [prior,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (by linarith [hq.2]) hq.1]
    simp

/-- The prior lives on finitely many trees. -/
theorem prior_finite (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (N : ℕ) (x : ℝ) :
    ∃ s : Finset (PTree (one Q)), ∀ᵐ T ∂prior Q θ N x, T ∈ s := by
  classical
  induction N generalizing x with
  | zero => exact ⟨{.leaf},by rw [prior,ae_dirac_iff MeasurableSet.of_discrete]; simp⟩
  | succ N ih =>
    choose s hs using fun j : Fin Q.k => ih (x+log (Q.p j))
    have := fun j : Fin Q.k => prior_prob (Q := Q) hθ hθ' N (x+log (Q.p j))
    refine ⟨insert .leaf ((Fintype.piFinset s).image (join Q)),?_⟩
    rw [prior,ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_iff MeasurableSet.of_discrete]; simp
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_map_iff node_measurable.aemeasurable MeasurableSet.of_discrete]
      have h : ∀ᵐ c ∂Measure.pi (fun j : Fin Q.k => prior Q θ N (x+log (Q.p j))), ∀ j, c j ∈ s j :=
        ae_all_iff.mpr fun j => (measurePreserving_eval _ j).quasiMeasurePreserving.ae (hs j)
      filter_upwards [h] with c hc
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr hc))

theorem pi_lint {n : ℕ} {α : Type*} [MeasurableSpace α] (m : Fin n → Measure α)
    [∀ j, IsProbabilityMeasure (m j)] {f : Fin n → α → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ c, ∏ j, f j (c j) ∂Measure.pi m = ∏ j, ∫⁻ a, f j a ∂m j := by
  have hi : iIndepFun (fun j (c : Fin n → α) => f j (c j)) (Measure.pi m) :=
    iIndepFun_pi (X := f) fun j => (hf j).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    fun j => (hf j).comp (measurable_pi_apply j)]
  exact Finset.prod_congr rfl fun j _ => (measurePreserving_eval m j).lintegral_comp (hf j)

/-- Log likelihood of a tree against the reference. -/
def loglik (Q : Pattern) (θ : ℝ) (N : ℕ) (x : ℝ) (T : PTree (one Q)) (w : ℝ → ℝ) : ℝ :=
  -θ*(extra T x w-ref Q θ N x w)

/-- The likelihood has mean one over the prior, for every path. -/
theorem prior_mean (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (N : ℕ) (x : ℝ) (w : ℝ → ℝ) :
    ∫⁻ T, ENNReal.ofReal (exp (loglik Q θ N x T w)) ∂prior Q θ N x = 1 := by
  have h4 : θ ≤ 1/4 := by linarith
  induction N generalizing x w with
  | zero => rw [prior,lintegral_dirac]; simp [loglik,extra,ref]
  | succ N ih =>
    have := fun j : Fin Q.k => prior_prob (Q := Q) hθ h4 N (x+log (Q.p j))
    have hq := (prob_spec (Q := Q) hθ h4 x).mem
    set q := prob Q θ x with hqd
    set s := -θ*(noise Q w-bias Q x) with hs
    have hr (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) := ratio_nonneg (s := s) hq hp
    have e1 (c : Fin Q.k → PTree (one Q)) :
        ENNReal.ofReal (exp (loglik Q θ (N+1) x (join Q c) w)) = ENNReal.ofReal (ratio q 1 s)*
          ∏ j, ENNReal.ofReal (exp (loglik Q θ N (x+log (Q.p j)) (c j) (child Q j w))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le,← exp_sum,
        ← ENNReal.ofReal_mul (hr 1 ⟨zero_le_one,le_rfl⟩),hqd,hs,← node_cut hθ h4,← exp_add]
      congr 2
      simp only [loglik,join,extra,ref]
      rw [← Finset.mul_sum,Finset.sum_sub_distrib]; ring
    have e2 : ENNReal.ofReal (1-q)*ENNReal.ofReal (exp (loglik Q θ (N+1) x .leaf w)) =
        ENNReal.ofReal (1-q)*ENNReal.ofReal (ratio q 0 s) := by
      by_cases hq1 : q = 1
      · simp [hq1]
      · congr 2
        rw [hqd,hs,← node_leaf hθ h4,loglik,extra,ref]
        simp only [ref_low N _ _ (h.low hθ hq1 _)]
        congr 2
        rw [bias_split Q x]; ring
    rw [prior,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
      lintegral_dirac,lintegral_map Measurable.of_discrete node_measurable,
      smul_eq_mul,smul_eq_mul,← hqd,e2]
    simp only [e1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      pi_lint (fun j : Fin Q.k => prior Q θ N (x+log (Q.p j)))
        (f := fun j T => ENNReal.ofReal (exp (loglik Q θ N (x+log (Q.p j)) T (child Q j w))))
        fun j => Measurable.of_discrete]
    simp only [ih,Finset.prod_const_one,mul_one]
    rw [← ENNReal.ofReal_mul (by linarith [hq.2]),← ENNReal.ofReal_mul hq.1,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [hq.2]) (hr 0 ⟨le_rfl,zero_le_one⟩))
        (mul_nonneg hq.1 (hr 1 ⟨zero_le_one,le_rfl⟩))]
    have hm := (mix_pos hq s).ne'
    rw [show (1-q)*ratio q 0 s+q*ratio q 1 s = 1 by unfold ratio; field_simp; ring]
    exact ENNReal.ofReal_one

/-- The prior weighed by the likelihood of the path. -/
def rule (Q : Pattern) (θ : ℝ) (N : ℕ) (x : ℝ) : Measure ((ℝ → ℝ) × PTree (one Q)) :=
  (pathLaw.prod (prior Q θ N x)).withDensity
    fun z => ENNReal.ofReal (exp (loglik Q θ N x z.2 z.1))

theorem loglik_meas (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (N : ℕ) (x : ℝ) :
    Measurable fun z : (ℝ → ℝ) × PTree (one Q) => loglik Q θ N x z.2 z.1 :=
  pair_meas fun T => ((extra_meas T x).sub (ref_meas hθ hθ' N x)).const_mul _

theorem rule_fst (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (N : ℕ) (x : ℝ) :
    (rule Q θ N x).fst = pathLaw := by
  have h4 : θ ≤ 1/4 := by linarith
  have := prior_prob (Q := Q) hθ h4 N x
  have hm := (loglik_meas (Q := Q) hθ h4 N x).exp.ennreal_ofReal
  ext A hA
  rw [Measure.fst_apply hA,rule,withDensity_apply _ (measurable_fst hA),← prod_univ,
    setLIntegral_prod _ hm.aemeasurable]
  simp [prior_mean h hθ hθ']

theorem rule_prob (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (N : ℕ) (x : ℝ) :
    IsProbabilityMeasure (rule Q θ N x) :=
  ⟨by rw [← Measure.fst_univ,rule_fst h hθ hθ',measure_univ]⟩

/-- The marginal law of the tree is the prior. -/
theorem rule_snd (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (N : ℕ) (x : ℝ)
    (ht : ∀ T : PTree (one Q), test T θ N x ≤ 1) : (rule Q θ N x).snd = prior Q θ N x := by
  have h4 : θ ≤ 1/4 := by linarith
  have := prior_prob (Q := Q) hθ h4 N x
  have hm := (loglik_meas (Q := Q) hθ h4 N x).exp.ennreal_ofReal
  have total : ∫⁻ T, test T θ N x ∂prior Q θ N x = 1 := by
    have e := lintegral_prod_symm (μ := pathLaw) (ν := prior Q θ N x) _ hm.aemeasurable
    rw [lintegral_prod _ hm.aemeasurable] at e
    simp only [prior_mean h hθ hθ'] at e
    refine Eq.trans e.symm (by simp)
  have ae1 : (fun T => test T θ N x) =ᵐ[prior Q θ N x] fun _ => 1 :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall ht) (by rw [total]; exact ENNReal.one_ne_top)
      aemeasurable_const (by rw [total]; simp)
  ext B hB
  rw [Measure.snd_apply hB,rule,withDensity_apply _ (measurable_snd hB),← univ_prod,
    ← lintegral_indicator (MeasurableSet.univ.prod hB),lintegral_prod_symm _
      (hm.indicator (MeasurableSet.univ.prod hB)).aemeasurable]
  have e (T : PTree (one Q)) : ∫⁻ w, (univ ×ˢ B).indicator
      (fun z : (ℝ → ℝ) × PTree (one Q) => ENNReal.ofReal (exp (loglik Q θ N x z.2 z.1))) (w,T)
        ∂pathLaw = B.indicator (fun T => test T θ N x) T := by
    by_cases hT : T ∈ B
    · simp only [indicator,mem_prod,mem_univ,true_and,hT,ite_true]; rfl
    · simp [indicator,hT]
  simp only [e]
  rw [lintegral_indicator hB,lintegral_congr_ae (ae_restrict_of_ae ae1)]
  simp

theorem rule_int (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (N : ℕ) (x : ℝ)
    {F : PTree (one Q) → (ℝ → ℝ) → ℝ} (hF : ∀ T, Measurable (F T))
    (hi : ∀ T, Integrable (F T) pathLaw) : Integrable (fun z => F z.2 z.1) (rule Q θ N x) := by
  classical
  have h4 : θ ≤ 1/4 := by linarith
  have := prior_prob (Q := Q) hθ h4 N x
  set ν := prior Q θ N x with hν
  obtain ⟨s,hs⟩ := prior_finite (Q := Q) hθ h4 N x
  have qs := (Measure.quasiMeasurePreserving_snd (μ := pathLaw) (ν := ν))
  have hs' : ∀ᵐ z ∂pathLaw.prod ν, z.2 ∈ s := qs.ae hs
  have hp : ∀ᵐ T ∂ν, ν {T} ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    refine (measure_biUnion_null_iff (to_countable {T | ν {T} = 0})).mpr (fun T hT => hT) |> fun e => ?_
    rwa [biUnion_of_singleton] at e
  have i0 : Integrable (fun z => F z.2 z.1) (pathLaw.prod ν) := by
    have hb : Integrable (fun w => ∑ T ∈ s, |F T w|) pathLaw :=
      integrable_finsetSum _ fun T _ => (hi T).abs
    refine (hb.comp_fst ν).mono' (pair_meas hF).aestronglyMeasurable ?_
    filter_upwards [hs'] with z hz
    exact Finset.single_le_sum (f := fun T => |F T z.1|) (fun _ _ => abs_nonneg _) hz
  let C := ∑ T ∈ s with ν {T} ≠ 0, (ν {T})⁻¹
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun T hT => ENNReal.inv_ne_top.mpr (Finset.mem_filter.mp hT).2
  have hD : ∀ᵐ z ∂pathLaw.prod ν, ENNReal.ofReal (exp (loglik Q θ N x z.2 z.1)) ≤ C := by
    filter_upwards [hs',qs.ae hp] with z h1 h2
    refine le_trans ?_ (Finset.single_le_sum (f := fun T => (ν {T})⁻¹) (fun _ _ => zero_le)
      (Finset.mem_filter.mpr ⟨h1,h2⟩))
    rw [ENNReal.le_inv_iff_mul_le,← prior_mean h hθ hθ' N x z.1,
      ← lintegral_singleton (fun T => ENNReal.ofReal (exp (loglik Q θ N x T z.1)))]
    exact setLIntegral_le_lintegral _ _
  refine (i0.smul_measure hC).mono_measure ?_
  rw [← withDensity_const]
  exact withDensity_mono hD

/-- The information that the rule uses. -/
theorem rule_info (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (N : ℕ) (x : ℝ)
    (ht : ∀ T : PTree (one Q), test T θ N x ≤ 1) : mutualInfo (rule Q θ N x) ≠ ⊤ ∧
      (mutualInfo (rule Q θ N x)).toReal = ∫ z, loglik Q θ N x z.2 z.1 ∂rule Q θ N x := by
  have h4 : θ ≤ 1/4 := by linarith
  have := prior_prob (Q := Q) hθ h4 N x
  have hm := (loglik_meas (Q := Q) hθ h4 N x).exp.ennreal_ofReal
  have hf := rule_int h hθ hθ' N x (F := loglik Q θ N x)
    (fun T => ((extra_meas T x).sub (ref_meas hθ h4 N x)).const_mul _)
    fun T => ((extra_int T x).sub (ref_int hθ h4 N x)).const_mul _
  have hac : rule Q θ N x ≪ pathLaw.prod (prior Q θ N x) := withDensity_absolutelyContinuous _ _
  have hl : llr (rule Q θ N x) (pathLaw.prod (prior Q θ N x)) =ᵐ[rule Q θ N x]
      fun z => loglik Q θ N x z.2 z.1 := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_withDensity (pathLaw.prod (prior Q θ N x)) hm)] with z hz
    rw [llr,rule,hz,ENNReal.toReal_ofReal (exp_pos _).le,log_exp]
  have hP := rule_prob h hθ hθ' N x
  have hu : rule Q θ N x univ = pathLaw.prod (prior Q θ N x) univ := by
    rw [measure_univ,measure_univ]
  rw [mutualInfo,rule_fst h hθ hθ',rule_snd h hθ hθ' N x ht]
  exact ⟨klDiv_ne_top hac (hf.congr hl.symm),
    (toReal_klDiv_of_measure_eq hac hu).trans (integral_congr_ae hl)⟩

/-- A rule for pruning: a joint law of the path and the tree, with finite information and mean
cost. -/
structure Rule (Q : Pattern) (x : ℝ) (ρ : Measure ((ℝ → ℝ) × PTree (one Q))) : Prop where
  prob : IsProbabilityMeasure ρ
  path : ρ.fst = pathLaw
  info : mutualInfo ρ ≠ ⊤
  int : Integrable (fun z => rel z.2 x z.1) ρ

theorem rel_int (T : PTree (one Q)) (x : ℝ) : Integrable (rel T x) pathLaw := by
  refine (((extra_int T x).add sq_int).const_mul (exp (-x))).congr ?_
  filter_upwards [path_zero] with w hw
  exact (rel_eq T x hw).symm

/-- **The sum over the nodes is exact.** For small θ the least price of a rule is the mean cost of
the best fixed tree minus the sum of the gains of the nodes. -/
theorem node_sum (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (x : ℝ) :
    IsLeast (price θ x '' {ρ | Rule Q x ρ}) (fixedCost Q x-nodeSum Q (source Q θ) x) := by
  have h4 : θ ≤ 1/4 := by linarith
  constructor
  swap
  · rintro _ ⟨ρ,hρ,rfl⟩
    have := hρ.prob
    exact lower hθ hθ' x hρ.path hρ.info hρ.int
  obtain ⟨u,hu,hs,N,hl,hv⟩ := value_eq Q hθ hθ' x
  have ht := ref_test hθ h4 hs N x hl
  have h1 := rule_fst h hθ hθ' N x
  obtain ⟨hI,hI'⟩ := rule_info h hθ hθ' N x ht
  have hp : MeasurePreserving Prod.fst (rule Q θ N x) pathLaw := ⟨measurable_fst,h1⟩
  have hP := rule_prob h hθ hθ' N x
  have hL := rule_int h hθ hθ' N x (F := fun T => rel T x) (fun T => rel_measurable T x)
    fun T => rel_int T x
  refine ⟨rule Q θ N x,⟨hP,h1,hI,hL⟩,?_⟩
  have hR := hp.integrable_comp_of_integrable (ref_int (Q := Q) hθ h4 N x)
  have hS := hp.integrable_comp_of_integrable sq_int
  have hf := rule_int h hθ hθ' N x (F := loglik Q θ N x)
    (fun T => ((extra_meas T x).sub (ref_meas hθ h4 N x)).const_mul _)
    fun T => ((extra_int T x).sub (ref_int hθ h4 N x)).const_mul _
  have h0 : ∀ᵐ z ∂rule Q θ N x, z.1 0 = 0 := hp.quasiMeasurePreserving.ae path_zero
  have e1 : ∫ z, (z.1 1)^2 ∂rule Q θ N x = 1 :=
    (mp_integral hp (F := fun w : ℝ → ℝ => w 1^2) (by fun_prop)).trans sq_mean
  have e2 : ∫ z, ref Q θ N x z.1 ∂rule Q θ N x = ∫ w, ref Q θ N x w ∂pathLaw :=
    mp_integral hp (ref_meas hθ h4 N x)
  rw [hv,price,hI',← integral_const_mul,← integral_add hL (hf.const_mul _),← e2,← e1]
  refine Eq.trans ?_ ((integral_const_mul _ _).trans (congrArg _ (integral_add hR hS)))
  refine integral_congr_ae ?_
  filter_upwards [h0] with z hz
  rw [rel_eq z.2 x hz,loglik]
  field_simp
  ring

/-- Least price of a rule. -/
def bestPrice (Q : Pattern) (θ x : ℝ) : ℝ := sInf (price θ x '' {ρ | Rule Q x ρ})

/-- **What information is worth on a long interval in the model.** -/
theorem info_gain (hd : DenseCut Q) (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) :
    Tendsto (fun x => fixedCost Q x-bestPrice Q θ x) atTop (𝓝 (gainRate Q θ)) := by
  refine (gain_limit hd hθ hθ').congr fun x => ?_
  rw [bestPrice,(node_sum h hθ hθ' x).csInf_eq]; ring

/-- The constant: for small θ the gain of a long interval is G θ, with G θ ~ (k-1) θ² / (18 μ t⋆). -/
theorem info_worth (hd : DenseCut Q) : ∃ G : ℝ → ℝ,
    (∀ᶠ θ in 𝓝[>] 0, Tendsto (fun x => fixedCost Q x-bestPrice Q θ x) atTop (𝓝 (G θ))) ∧
      Tendsto (fun θ => G θ/θ^2) (𝓝[>] 0) (𝓝 (dof Q/(18*mu Q*tie Q))) := by
  obtain ⟨θ₀,h0,h1,hs⟩ := exists_sep Q
  refine ⟨gainRate Q,?_,gain_rate Q⟩
  filter_upwards [Ioc_mem_nhdsGT h0] with θ hθ
  exact info_gain hd (hs θ hθ.2) hθ.1 (hθ.2.trans h1)

end OracleCount.OneCut
