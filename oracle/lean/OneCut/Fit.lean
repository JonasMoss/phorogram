module
public import Information.Joint
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Information.Expectation
import Mathlib.Tactic

/-! # Rules, and how they move between models

The data have the law P on Ω, and option t costs `ℓ t ω`. `Fit P ℓ I L`: some rule uses at most I
nats of the data and has mean cost at most L.

* `Fit.carry`: let two models live on one probability space, and let the root of the cost change
  by at most √E. Then a rule for the first gives one for the second, with no more information. This
  is the data-processing inequality.
* `Fit.price_ge`: a reference function with likelihood ratios of mean at most one bounds every rule.
* `fit_of_prior`: a prior whose likelihood is one for every ω gives a rule that attains the bound. -/
open MeasureTheory ProbabilityTheory InformationTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Information

variable {Ω A B T U : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace T] [MeasurableSpace U] {P : Measure Ω} {ℓ : T → Ω → ℝ} {I L I' L' θ : ℝ}

/-- Some rule uses at most I nats and has mean cost at most L. -/
def Fit (P : Measure Ω) (ℓ : T → Ω → ℝ) (I L : ℝ) : Prop :=
  ∃ ρ : Measure (Ω × T), IsProbabilityMeasure ρ ∧ ρ.fst = P ∧ mutualInfo ρ ≠ ⊤ ∧
    (mutualInfo ρ).toReal ≤ I ∧ Integrable (fun z => ℓ z.2 z.1) ρ ∧ ∫ z, ℓ z.2 z.1 ∂ρ ≤ L

theorem Fit.mono (h : Fit P ℓ I L) (hI : I ≤ I') (hL : L ≤ L') : Fit P ℓ I' L' := by
  obtain ⟨ρ,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨ρ,h1,h2,h3,h4.trans hI,h5,h6.trans hL⟩

theorem Fit.info_nonneg (h : Fit P ℓ I L) : 0 ≤ I := by
  obtain ⟨ρ,_,_,_,h4,_⟩ := h
  exact ENNReal.toReal_nonneg.trans h4

theorem pair_measurable [Countable T] [MeasurableSingletonClass T] {F : T → Ω → ℝ}
    (h : ∀ t, Measurable (F t)) : Measurable fun z : Ω × T => F z.2 z.1 :=
  measurable_from_prod_countable_left fun t => h t

/-- What holds almost surely for each option holds almost surely under a rule. -/
theorem ae_rule [Countable T] {ρ : Measure (Ω × T)} (h1 : ρ.fst = P) {p : T → Ω → Prop}
    (h : ∀ t, ∀ᵐ ω ∂P, p t ω) : ∀ᵐ z ∂ρ, p z.2 z.1 := by
  have hp : MeasurePreserving Prod.fst ρ P := ⟨measurable_fst,h1⟩
  filter_upwards [hp.quasiMeasurePreserving.ae (ae_all_iff.mpr h)] with z hz using hz z.2

/-- A smaller cost. -/
theorem Fit.cost_mono [Countable T] [MeasurableSingletonClass T] (h : Fit P ℓ I L)
    {ℓ' : T → Ω → ℝ} (hm : ∀ t, Measurable (ℓ' t)) (h0 : ∀ t, ∀ᵐ ω ∂P, 0 ≤ ℓ' t ω)
    (h1 : ∀ t, ∀ᵐ ω ∂P, ℓ' t ω ≤ ℓ t ω) : Fit P ℓ' I L := by
  obtain ⟨ρ,a1,a2,a3,a4,a5,a6⟩ := h
  have b0 := ae_rule a2 h0
  have b1 := ae_rule a2 h1
  have hi : Integrable (fun z => ℓ' z.2 z.1) ρ := by
    refine a5.mono' (pair_measurable hm).aestronglyMeasurable ?_
    filter_upwards [b0,b1] with z h2 h3
    rwa [Real.norm_of_nonneg h2]
  exact ⟨ρ,a1,a2,a3,a4,hi,(integral_mono_ae hi a5 b1).trans a6⟩

/-- A cost that does not depend on the option. -/
theorem Fit.shift (h : Fit P ℓ I L) {g : Ω → ℝ} (hg : Integrable g P) :
    Fit P (fun t ω => ℓ t ω+g ω) I (L+∫ ω, g ω ∂P) := by
  obtain ⟨ρ,a1,a2,a3,a4,a5,a6⟩ := h
  have hp : MeasurePreserving Prod.fst ρ P := ⟨measurable_fst,a2⟩
  have hi := hp.integrable_comp_of_integrable hg
  have e : ∫ z, g z.1 ∂ρ = ∫ ω, g ω ∂P := by
    rw [← a2,Measure.fst,integral_map measurable_fst.aemeasurable
      (by rw [show ρ.map Prod.fst = P from a2]; exact hg.aestronglyMeasurable)]
  refine ⟨ρ,a1,a2,a3,a4,a5.add hi,?_⟩
  exact (integral_add a5 hi).trans_le (add_le_add a6 e.le)

/-- A rule for X becomes a rule on the space where X lives. -/
theorem lift_rule {μ : Measure Ω} [IsProbabilityMeasure μ] {PA : Measure A} {X : Ω → A}
    (hX : MeasurePreserving X μ PA) {ρ : Measure (A × T)} [IsProbabilityMeasure ρ]
    (h1 : ρ.fst = PA) (hI : mutualInfo ρ ≠ ⊤) :
    ∃ σ : Measure (Ω × T), IsProbabilityMeasure σ ∧ σ.fst = μ ∧
      σ.map (Prod.map X id) = ρ ∧ klDiv σ (μ.prod ρ.snd) = mutualInfo ρ := by
  subst h1
  set ν := ρ.snd with hν
  set R := ρ.fst.prod ν with hR
  have hac : ρ ≪ R := (klDiv_ne_top_iff.mp hI).1
  set d := ρ.rnDeriv R with hd
  have hdm : Measurable d := Measure.measurable_rnDeriv _ _
  have hρ : R.withDensity d = ρ := Measure.withDensity_rnDeriv_eq _ _ hac
  have hp : MeasurePreserving (Prod.map X id) (μ.prod ν) R := hX.prod (MeasurePreserving.id ν)
  let σ := (μ.prod ν).withDensity (d ∘ Prod.map X id)
  have hdm' : Measurable (d ∘ Prod.map X id) := hdm.comp hp.measurable
  have hmap : σ.map (Prod.map X id) = ρ := by
    conv_rhs => rw [← hρ]
    ext S hS
    rw [Measure.map_apply hp.measurable hS,withDensity_apply _ (hp.measurable hS),
      withDensity_apply _ hS,← hp.setLIntegral_comp_preimage hS hdm]
    rfl
  have g1 : (fun a => ∫⁻ t, d (a,t) ∂ν) =ᵐ[ρ.fst] fun _ => 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hdm.lintegral_prod_right'
      measurable_const fun S hS _ => ?_
    rw [setLIntegral_const,one_mul]
    conv_rhs => rw [Measure.fst_apply hS,← hρ,withDensity_apply _ (measurable_fst hS),← prod_univ]
    rw [setLIntegral_prod _ hdm.aemeasurable]
    simp
  have hfst : σ.fst = μ := by
    ext S hS
    rw [Measure.fst_apply hS,withDensity_apply _ (measurable_fst hS),← prod_univ,
      setLIntegral_prod _ hdm'.aemeasurable]
    have := ae_restrict_of_ae (s := S) (hX.quasiMeasurePreserving.ae g1)
    simp only [Measure.restrict_univ,Function.comp_apply,Prod.map_apply,id_eq]
    rw [lintegral_congr_ae this]
    simp
  have hσ : IsProbabilityMeasure σ := ⟨by rw [← Measure.fst_univ,hfst,measure_univ]⟩
  refine ⟨σ,hσ,hfst,hmap,?_⟩
  have e1 : σ.rnDeriv (μ.prod ν) =ᵐ[μ.prod ν] d ∘ Prod.map X id :=
    Measure.rnDeriv_withDensity _ hdm'
  rw [mutualInfo,klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _),
    klDiv_eq_lintegral_klFun_of_ac hac,← hd,
    ← hp.lintegral_comp (f := fun z => ENNReal.ofReal (klFun (d z).toReal)) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [e1] with z hz
  rw [hz]; rfl

/-- Minkowski's inequality for roots of costs. -/
theorem root_sum {μ : Measure Ω} {a e : Ω → ℝ} (ha : Integrable a μ) (he : Integrable e μ)
    (ha0 : ∀ᵐ ω ∂μ, 0 ≤ a ω) (he0 : ∀ᵐ ω ∂μ, 0 ≤ e ω) :
    Integrable (fun ω => (√(a ω)+√(e ω))^2) μ ∧
      ∫ ω, (√(a ω)+√(e ω))^2 ∂μ ≤ (√(∫ ω, a ω ∂μ)+√(∫ ω, e ω ∂μ))^2 := by
  have sm {b : Ω → ℝ} (hb : Integrable b μ) : AEStronglyMeasurable (fun ω => √(b ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable
  have m {b : Ω → ℝ} (hb : Integrable b μ) (hb0 : ∀ᵐ ω ∂μ, 0 ≤ b ω) :
      MemLp (fun ω => √(b ω)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (sm hb)).mpr (hb.congr ?_)
    filter_upwards [hb0] with ω h using (sq_sqrt h).symm
  have hi : Integrable (fun ω => √(a ω)*√(e ω)) μ := (m ha ha0).integrable_mul (m he he0)
  have eq : (fun ω => (√(a ω)+√(e ω))^2) =ᵐ[μ] fun ω => a ω+2*(√(a ω)*√(e ω))+e ω := by
    filter_upwards [ha0,he0] with ω h1 h2
    linear_combination sq_sqrt h1+sq_sqrt h2
  have i1 : Integrable (fun ω => a ω+2*(√(a ω)*√(e ω))) μ := ha.add (hi.const_mul 2)
  refine ⟨(i1.add he).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_add i1 he,integral_add ha (hi.const_mul 2),integral_const_mul]
  have cs : ∫ ω, √(a ω)*√(e ω) ∂μ ≤ √(∫ ω, a ω ∂μ)*√(∫ ω, e ω ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (Eventually.of_forall fun ω => sqrt_nonneg (a ω))
      (Eventually.of_forall fun ω => sqrt_nonneg (e ω)) (by simpa using m ha ha0)
      (by simpa using m he he0)
    refine h.trans_eq ?_
    rw [← sqrt_eq_rpow,← sqrt_eq_rpow]
    congr 2 <;> refine integral_congr_ae ?_
    · filter_upwards [ha0] with ω h; rw [rpow_two,sq_sqrt h]
    · filter_upwards [he0] with ω h; rw [rpow_two,sq_sqrt h]
  have h1 := sq_sqrt (integral_nonneg_of_ae ha0)
  have h2 := sq_sqrt (integral_nonneg_of_ae he0)
  linarith [show (√(∫ ω, a ω ∂μ)+√(∫ ω, e ω ∂μ))^2 = √(∫ ω, a ω ∂μ)^2+
    2*(√(∫ ω, a ω ∂μ)*√(∫ ω, e ω ∂μ))+√(∫ ω, e ω ∂μ)^2 by ring]

/-- **Rules move along a coupling.** -/
theorem Fit.carry [Countable T] [DiscreteMeasurableSpace T] [Countable U]
    [MeasurableSingletonClass U] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {PA : Measure A} {PB : Measure B} {X : Ω → A} {W : Ω → B} (hX : MeasurePreserving X μ PA)
    (hW : MeasurePreserving W μ PB) {a : T → A → ℝ} {b : U → B → ℝ} (φ : T → U)
    (hb : ∀ t, Measurable (b t)) (ha0 : ∀ t x, 0 ≤ a t x) (hb0 : ∀ t w, 0 ≤ b t w)
    {E : Ω → ℝ} (hE : Integrable E μ) (hE0 : ∀ ω, 0 ≤ E ω)
    (h : ∀ t, ∀ᵐ ω ∂μ, √(b (φ t) (W ω)) ≤ √(a t (X ω))+√(E ω)) (hf : Fit PA a I L) :
    Fit PB b I ((√L+√(∫ ω, E ω ∂μ))^2) := by
  obtain ⟨ρ,h1,h2,h3,h4,h5,h6⟩ := hf
  obtain ⟨σ,hσ,s1,s2,s3⟩ := lift_rule hX h2 h3
  have hg : Measurable (Prod.map W φ) := hW.measurable.prodMap Measurable.of_discrete
  have hp : MeasurePreserving (Prod.map X id) σ ρ :=
    ⟨hX.measurable.prodMap measurable_id,s2⟩
  have hf1 : MeasurePreserving Prod.fst σ μ := ⟨measurable_fst,s1⟩
  have hsnd : σ.snd = ρ.snd := by
    rw [← s2,Measure.snd,Measure.snd,Measure.map_map measurable_snd hp.measurable]; rfl
  have hfst' : (σ.map (Prod.map W φ)).fst = PB := by
    rw [Measure.fst,Measure.map_map measurable_fst hg,← hW.map_eq,← s1,Measure.fst,
      Measure.map_map hW.measurable measurable_fst]
    rfl
  have hsnd' : (σ.map (Prod.map W φ)).snd = ρ.snd.map φ := by
    rw [Measure.snd,Measure.map_map measurable_snd hg,← hsnd,Measure.snd,
      Measure.map_map Measurable.of_discrete measurable_snd]
    rfl
  have hprod : (μ.prod ρ.snd).map (Prod.map W φ) = PB.prod (ρ.snd.map φ) := by
    rw [← hW.map_eq]
    exact (Measure.map_prod_map _ _ hW.measurable Measurable.of_discrete).symm
  have hle : mutualInfo (σ.map (Prod.map W φ)) ≤ mutualInfo ρ := by
    rw [mutualInfo,hfst',hsnd',← hprod,← s3]
    exact klDiv_map_le _ _ hg
  have ia : Integrable (fun z : Ω × T => a z.2 (X z.1)) σ := hp.integrable_comp_of_integrable h5
  have ie : Integrable (fun z : Ω × T => E z.1) σ := hf1.integrable_comp_of_integrable hE
  obtain ⟨i1,i2⟩ := root_sum ia ie (Eventually.of_forall fun z => ha0 _ _)
    (Eventually.of_forall fun z => hE0 _)
  have bd : ∀ᵐ z ∂σ, b (φ z.2) (W z.1) ≤ (√(a z.2 (X z.1))+√(E z.1))^2 := by
    filter_upwards [ae_rule s1 h] with z hz
    rw [← sq_sqrt (hb0 (φ z.2) (W z.1))]
    exact pow_le_pow_left₀ (sqrt_nonneg _) hz 2
  have bm : Measurable fun z : B × U => b z.2 z.1 := pair_measurable hb
  have ib : Integrable (fun z : Ω × T => b (φ z.2) (W z.1)) σ := by
    refine i1.mono' (bm.comp hg).aestronglyMeasurable ?_
    filter_upwards [bd] with z hz
    rwa [Real.norm_of_nonneg (hb0 _ _)]
  have e1 : ∫ z, a z.2 (X z.1) ∂σ = ∫ z, a z.2 z.1 ∂ρ := by
    have := integral_map (μ := σ) hp.measurable.aemeasurable (f := fun z : A × T => a z.2 z.1)
      (by rw [s2]; exact h5.aestronglyMeasurable)
    rw [s2] at this
    exact this.symm
  have e2 : ∫ z, E z.1 ∂σ = ∫ ω, E ω ∂μ := by
    have := integral_map (μ := σ) measurable_fst.aemeasurable (f := E)
      (by rw [show σ.map Prod.fst = μ from s1]; exact hE.aestronglyMeasurable)
    rw [show σ.map Prod.fst = μ from s1] at this
    exact this.symm
  refine ⟨σ.map (Prod.map W φ),(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 hσ,hfst',
    (hle.trans_lt h3.lt_top).ne,(ENNReal.toReal_mono h3 hle).trans h4,
    (integrable_map_measure bm.aestronglyMeasurable hg.aemeasurable).2 ib,?_⟩
  rw [integral_map hg.aemeasurable bm.aestronglyMeasurable]
  refine (integral_mono_ae ib i1 bd).trans (i2.trans ?_)
  rw [e1,e2]
  gcongr

/-- **A reference bounds every rule.** -/
theorem Fit.price_ge [Countable T] [MeasurableSingletonClass T] [IsProbabilityMeasure P]
    (h : Fit P ℓ I L) (hθ : 0 < θ) (hℓ : ∀ t, Measurable (ℓ t)) {G : Ω → ℝ} (hG : Measurable G)
    (hGi : Integrable G P)
    (ht : ∀ t, ∫⁻ ω, ENNReal.ofReal (exp (-θ*(ℓ t ω-G ω))) ∂P ≤ 1) :
    ∫ ω, G ω ∂P ≤ L+I/θ := by
  obtain ⟨ρ,h1,h2,h3,h4,h5,h6⟩ := h
  have hp : MeasurePreserving Prod.fst ρ P := ⟨measurable_fst,h2⟩
  have hR := hp.integrable_comp_of_integrable hGi
  let f := fun z : Ω × T => -θ*(ℓ z.2 z.1-G z.1)
  have hf : Integrable f ρ := (h5.sub hR).const_mul _
  have fm : Measurable f := pair_measurable fun t => ((hℓ t).sub hG).const_mul _
  have hq : ∫⁻ z, ENNReal.ofReal (exp (f z)) ∂(ρ.fst.prod ρ.snd) ≤ 1 := by
    rw [h2,lintegral_prod_symm _ (by fun_prop)]
    calc
      _ ≤ ∫⁻ _, 1 ∂ρ.snd := lintegral_mono fun t => ht t
      _ = 1 := by simp
  have he0 : 0 ≤ᵐ[ρ.fst.prod ρ.snd] fun z => exp (f z) :=
    Eventually.of_forall fun _ => (exp_pos _).le
  have hi : Integrable (fun z => exp (f z)) (ρ.fst.prod ρ.snd) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) he0).mp
      (hq.trans_lt ENNReal.one_lt_top).ne
  have hb : ∫ z, exp (f z) ∂(ρ.fst.prod ρ.snd) ≤ exp 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae he0 (by fun_prop),exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq)
  have key := entropy_mgf h3 hf hi hb
  have e2 : ∫ z, G z.1 ∂ρ = ∫ ω, G ω ∂P := by
    rw [← h2,Measure.fst,integral_map measurable_fst.aemeasurable hG.aestronglyMeasurable]
  have ev : ∫ z, f z ∂ρ = -θ*(∫ z, ℓ z.2 z.1 ∂ρ-∫ ω, G ω ∂P) := by
    rw [← e2]
    exact (integral_const_mul _ _).trans (congrArg _ (integral_sub h5 hR))
  rw [ev,add_zero] at key
  change _ ≤ (mutualInfo ρ).toReal at key
  rw [← sub_le_iff_le_add',le_div_iff₀ hθ]
  nlinarith

/-- **A prior with likelihood one attains the reference.** -/
theorem fit_of_prior [Countable T] [DiscreteMeasurableSpace T] [IsProbabilityMeasure P]
    {ν : Measure T} [IsProbabilityMeasure ν] (hθ : 0 < θ) (hℓ : ∀ t, Measurable (ℓ t))
    (hℓi : ∀ t, Integrable (ℓ t) P) {G : Ω → ℝ} (hG : Measurable G) (hGi : Integrable G P)
    (hs : ∃ s : Finset T, ∀ᵐ t ∂ν, t ∈ s)
    (ht : ∀ᵐ t ∂ν, ∫⁻ ω, ENNReal.ofReal (exp (-θ*(ℓ t ω-G ω))) ∂P ≤ 1)
    (h1 : ∀ ω, ∫⁻ t, ENNReal.ofReal (exp (-θ*(ℓ t ω-G ω))) ∂ν = 1) :
    ∃ I L, Fit P ℓ I L ∧ L+I/θ = ∫ ω, G ω ∂P := by
  classical
  obtain ⟨s,hs⟩ := hs
  let f := fun z : Ω × T => -θ*(ℓ z.2 z.1-G z.1)
  have fm : Measurable f := pair_measurable fun t => ((hℓ t).sub hG).const_mul _
  have hm : Measurable fun z => ENNReal.ofReal (exp (f z)) := by fun_prop
  let ρ := (P.prod ν).withDensity fun z => ENNReal.ofReal (exp (f z))
  have hfst : ρ.fst = P := by
    ext S hS
    rw [Measure.fst_apply hS,withDensity_apply _ (measurable_fst hS),← prod_univ,
      setLIntegral_prod _ hm.aemeasurable]
    simp only [Measure.restrict_univ]
    rw [setLIntegral_congr_fun hS fun ω _ => h1 ω]; simp
  have hP : IsProbabilityMeasure ρ := ⟨by rw [← Measure.fst_univ,hfst,measure_univ]⟩
  have hsnd : ρ.snd = ν := by
    let q := fun t => ∫⁻ ω, ENNReal.ofReal (exp (f (ω,t))) ∂P
    have total : ∫⁻ t, q t ∂ν = 1 := by
      have e := lintegral_prod_symm (μ := P) (ν := ν) _ hm.aemeasurable
      rw [lintegral_prod _ hm.aemeasurable] at e
      refine Eq.trans e.symm ((lintegral_congr fun ω => h1 ω).trans (by simp))
    have ae1 : q =ᵐ[ν] fun _ => 1 :=
      ae_eq_of_ae_le_of_lintegral_le ht
        (by rw [total]; exact ENNReal.one_ne_top) aemeasurable_const (by rw [total]; simp)
    ext S hS
    rw [Measure.snd_apply hS,withDensity_apply _ (measurable_snd hS),← univ_prod,
      ← lintegral_indicator (MeasurableSet.univ.prod hS),lintegral_prod_symm _
        (hm.indicator (MeasurableSet.univ.prod hS)).aemeasurable]
    have e (t : T) : ∫⁻ ω, (univ ×ˢ S).indicator (fun z => ENNReal.ofReal (exp (f z))) (ω,t) ∂P =
        S.indicator q t := by
      by_cases hT : t ∈ S
      · simp only [indicator,mem_prod,mem_univ,true_and,hT,ite_true]; rfl
      · simp [indicator,hT]
    simp only [e]
    rw [lintegral_indicator hS,lintegral_congr_ae (ae_restrict_of_ae ae1)]
    simp
  have qs := Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν)
  have hs' : ∀ᵐ z ∂P.prod ν, z.2 ∈ s := qs.ae hs
  have hp : ∀ᵐ t ∂ν, ν {t} ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have e := (measure_biUnion_null_iff (μ := ν) (s := fun t => {t})
      (to_countable {t | ν {t} = 0})).mpr fun t ht => ht
    rwa [biUnion_of_singleton] at e
  let C := ∑ t ∈ s with ν {t} ≠ 0, (ν {t})⁻¹
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun t ht =>
    ENNReal.inv_ne_top.mpr (Finset.mem_filter.mp ht).2
  have hD : ∀ᵐ z ∂P.prod ν, ENNReal.ofReal (exp (f z)) ≤ C := by
    filter_upwards [hs',qs.ae hp] with z a1 a2
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => (ν {t})⁻¹) (fun _ _ => zero_le)
      (Finset.mem_filter.mpr ⟨a1,a2⟩))
    rw [ENNReal.le_inv_iff_mul_le,← h1 z.1,
      ← lintegral_singleton (fun t => ENNReal.ofReal (exp (-θ*(ℓ t z.1-G z.1))))]
    exact setLIntegral_le_lintegral _ _
  have int {F : T → Ω → ℝ} (hF : ∀ t, Measurable (F t)) (hi : ∀ t, Integrable (F t) P) :
      Integrable (fun z : Ω × T => F z.2 z.1) ρ := by
    have i0 : Integrable (fun z => F z.2 z.1) (P.prod ν) := by
      have hb : Integrable (fun ω => ∑ t ∈ s, |F t ω|) P :=
        integrable_finsetSum _ fun t _ => (hi t).abs
      refine (hb.comp_fst ν).mono' (pair_measurable hF).aestronglyMeasurable ?_
      filter_upwards [hs'] with z hz
      exact Finset.single_le_sum (f := fun t => |F t z.1|) (fun _ _ => abs_nonneg _) hz
    refine (i0.smul_measure hC).mono_measure ?_
    rw [← withDensity_const]
    exact withDensity_mono hD
  have iℓ := int hℓ hℓi
  have iG := int (fun _ => hG) fun _ => hGi
  have hf : Integrable f ρ := (iℓ.sub iG).const_mul _
  have hac : ρ ≪ P.prod ν := withDensity_absolutelyContinuous _ _
  have hl : llr ρ (P.prod ν) =ᵐ[ρ] f := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_withDensity (P.prod ν) hm)] with z hz
    rw [llr,hz,ENNReal.toReal_ofReal (exp_pos _).le,log_exp]
  have hI : mutualInfo ρ ≠ ⊤ := by
    rw [mutualInfo,hfst,hsnd]; exact klDiv_ne_top hac (hf.congr hl.symm)
  have hI' : (mutualInfo ρ).toReal = ∫ z, f z ∂ρ := by
    rw [mutualInfo,hfst,hsnd]
    exact (toReal_klDiv_of_measure_eq hac (by rw [measure_univ,measure_univ])).trans
      (integral_congr_ae hl)
  refine ⟨_,_,⟨ρ,hP,hfst,hI,le_rfl,iℓ,le_rfl⟩,?_⟩
  have e2 : ∫ z, G z.1 ∂ρ = ∫ ω, G ω ∂P := by
    rw [← hfst,Measure.fst,integral_map measurable_fst.aemeasurable hG.aestronglyMeasurable]
  have e3 : ∫ z, f z ∂ρ = -θ*(∫ z, ℓ z.2 z.1 ∂ρ-∫ z, G z.1 ∂ρ) :=
    (integral_const_mul _ _).trans (congrArg _ (integral_sub iℓ iG))
  rw [hI',e3,e2]
  field_simp
  ring

end OracleCount.OneCut
