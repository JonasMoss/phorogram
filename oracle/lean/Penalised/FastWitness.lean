module
public import Penalised.FastLikelihood
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Tactic

/-! Truncated likelihoods supported on high deviations. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open ProbabilityTheory Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {I J : Set ℝ} {n : ℕ} {t u : ℝ}
variable {a b c δ L : ℝ}
private theorem tilt {I : Set ℝ} (hI : MeasurableSet I) (hm : 0 < mean Q n I)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (ha : a / √(mean Q n I) ≤ c) (b : ℝ) :
    Integrable (fun X : Fin n → ℝ => exp (a * score Q I X - b)) (law Q n) ∧
    (∫ X : Fin n → ℝ, exp (a * score Q I X - b) ∂law Q n) ≤
      exp ((1+c)*a^2/2 - b) := by
  let f := I.indicator (1 : ℝ → ℝ)
  have hf : Measurable f := measurable_const.indicator hI
  let Y := fun (i : Fin n) (X : Fin n → ℝ) => f (X i)
  have hi : iIndepFun Y (law Q n) :=
    iIndepFun_pi (X := fun _ => f) (fun _ => hf.aemeasurable)
  have hy (i : Fin n) (_ : i ∈ Finset.univ) : AEMeasurable (Y i) (law Q n) :=
    (hf.comp (measurable_pi_apply i)).aemeasurable
  have h01 (i : Fin n) (_ : i ∈ Finset.univ) :
      ∀ᵐ X ∂law Q n, Y i X ∈ Icc (0 : ℝ) 1 := by
    filter_upwards with X
    by_cases h : X i ∈ I <;> simp [Y,f,h]
  have hmean : ∑ i, (∫ X, Y i X ∂law Q n) = mean Q n I := by
    have h (i : Fin n) : (∫ X, Y i X ∂law Q n) = Q.real I := by
      have hmap := measurePreserving_eval (fun _ : Fin n => Q) i
      change (∫ X, f (Function.eval i X) ∂law Q n) = _
      rw [← integral_map hmap.measurable.aemeasurable hf.aestronglyMeasurable,
        hmap.map_eq]
      exact integral_indicator_one hI
    simp [h,mean]
  let m := mean Q n I
  let t := a / √m
  have ht : t ≤ c := ha
  have he : (fun X : Fin n → ℝ => exp (a * score Q I X - b)) =
      fun X => exp (-t*m-b) * exp (t * ∑ i, Y i X) := by
    funext X
    rw [← Real.exp_add]
    congr 1
    change a * (((∑ i, Y i X) - m) / √m) - b = _
    unfold t
    ring
  rw [he]
  refine ⟨(hi.integrable_exp_mul_sum_of_ae_mem_Icc hy h01 t).const_mul _, ?_⟩
  rw [integral_const_mul]
  have bound := hi.mgf_sum_le_exp_mul_exp_sub_one hy h01 t
  rw [hmean] at bound
  refine (mul_le_mul_of_nonneg_left bound (exp_pos (-t*m-b)).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hs : m*t^2 = a^2 := by
    unfold t
    rw [div_pow, Real.sq_sqrt hm.le, mul_div_cancel₀ _ hm.ne']
  change -t*m-b + m*(exp t-1) ≤ _
  have haux := mul_le_mul_of_nonneg_left (exp_cost ht hc hc') (show 0 ≤ m from hm.le)
  nlinarith [congrArg (fun z : ℝ => (1+c)*z) hs]

private theorem factor_bound {p : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/8)
    (hp : p ∈ Icc (0:ℝ) c) (ht : t ∈ Icc (0:ℝ) c)
    {x : ℝ} (hx : x = 0 ∨ x = 1) :
    0 ≤ 1+t*(x-p) ∧ 1+t*(x-p) ≤ exp (t*(x-p)-(1-8*c)*t^2/2*x) := by
  have h0 := ht.1
  have h1 := ht.2
  have h2 := hp.1
  have h3 := hp.2
  rcases hx with rfl|rfl
  · constructor
    · nlinarith
    · rw [mul_zero,sub_zero,add_comm]
      exact add_one_le_exp _
  let y := t*(1-p)-(1-8*c)*t^2/2*1
  have ht' : 0 ≤ (1-2*c)*t := mul_nonneg (by linarith) h0
  have hy : (1-2*c)*t ≤ y := by
    unfold y
    nlinarith [mul_le_mul_of_nonneg_right h3 h0,mul_le_mul_of_nonneg_right h1 h0,
      mul_nonneg hc (sq_nonneg t)]
  have hs : (1-8*c)*t^2 ≤ y^2 :=
    le_trans (by rw [mul_pow]; gcongr; nlinarith) (pow_le_pow_left₀ ht' hy 2)
  refine ⟨by nlinarith, le_trans ?_ (Real.quadratic_le_exp_of_nonneg (ht'.trans hy))⟩
  unfold y at *
  linarith

omit [IsProbabilityMeasure Q] in
private theorem likelihood_bound (hc : 0 ≤ c) (hc' : c ≤ 1/8)
    (hq : Q.real I ≤ c) (ht : t ∈ Icc (0:ℝ) c) (X : Fin n → ℝ) :
    likelihood Q I t X ≤
      exp (t*(count I X-mean Q n I)-(1-8*c)*t^2/2*count I X) := by
  let f := I.indicator (1 : ℝ → ℝ)
  have h (i : Fin n) := factor_bound hc hc' ⟨measureReal_nonneg,hq⟩ ht
    (show f (X i) = 0 ∨ f (X i) = 1 by by_cases hh : X i ∈ I <;> simp [f,hh])
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => (h i).1) (fun i _ => (h i).2)) ?_
  rw [← exp_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

private theorem line_bounds {v y : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hc : c = δ^2/100) (hv : v ∈ Icc (0:ℝ) c) :
    let b := 1-2*δ
    let l := 1-3*δ
    let u := 1-δ
    let F := (b-v)*y-(1-8*c)*b^2/2
    (y ≤ u → F ≤ (1-δ)/2) ∧
    (y ≤ l → F ≤ l*y-(1+c)*l^2/2-δ^2/4) ∧
    (u ≤ y → F ≤ u*y-(1+c)*u^2/2-δ^2/4) := by
  intro b l u F
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hc1 : c ≤ δ := by rw [hc]; nlinarith
  have h0 := hv.1
  have h1 := hv.2
  have h2 : c*b^2 ≤ c := mul_le_of_le_one_right hc0 (by unfold b; nlinarith)
  have h3 : c*l^2 ≤ c := mul_le_of_le_one_right hc0 (by unfold l; nlinarith)
  have h4 : c*u^2 ≤ c := mul_le_of_le_one_right hc0 (by unfold u; nlinarith)
  have h5 : 0 ≤ v*l := mul_nonneg h0 (by unfold l; linarith)
  have h6 : 0 ≤ v*u := mul_nonneg h0 (by unfold u; linarith)
  unfold F
  refine ⟨fun hy => ?_,fun hy => ?_,fun hy => ?_⟩
  · have H := mul_le_mul_of_nonneg_left hy (by unfold b; linarith : 0 ≤ b-v)
    unfold b u at *
    nlinarith
  · have H := mul_le_mul_of_nonneg_left hy (by unfold b l; linarith : 0 ≤ b-v-l)
    unfold b l at *
    linarith
  · have H := mul_le_mul_of_nonneg_left hy (by unfold b u; linarith : 0 ≤ u-(b-v))
    unfold b u at *
    linarith

private theorem reduce_line {m B x : ℝ} (hm : 0 < m) (hL : 0 < L) :
    (B*√L/√m)*(x-m)-(1-8*c)*(B*√L/√m)^2/2*x =
      L*((B-(1-8*c)*B^2/2*(√L/√m))*((x-m)/√m/√L)-(1-8*c)*B^2/2) := by
  have he : (√m)^2 = m := sq_sqrt hm.le
  have hf : (√L)^2 = L := sq_sqrt hL.le
  field_simp
  grind

private theorem restore_line {x A : ℝ} (hL : 0 < L) :
    L*(A*(x/√L)-(1+c)*A^2/2-δ^2/4) =
      (A*√L)*x-((1+c)*(A*√L)^2/2+δ^2*L/4) := by
  have hf : (√L)^2 = L := sq_sqrt hL.le
  field_simp
  grind

private def shell (Q : Measure ℝ) (I : Set ℝ) (c δ L A : ℝ) (X : Fin n → ℝ) :=
  exp ((A*√L)*score Q I X-((1+c)*(A*√L)^2/2+δ^2*L/4))

private theorem shell_mean (hi : MeasurableSet I) (hm : 0 < mean Q n I)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hscale : √L/√(mean Q n I) ≤ c) (δ : ℝ) (ha : a ≤ 1) :
    Integrable (shell Q I c δ L a) (law Q n) ∧
    (∫ X, shell Q I c δ L a X ∂law Q n) ≤ exp (-(δ^2*L)/4) := by
  have ht : a * √L / √(mean Q n I) ≤ c :=
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) ha)
      (by positivity)).trans hscale
  obtain ⟨hint,hb⟩ := tilt hi hm hc hc' ht ((1+c)*(a*√L)^2/2+δ^2*L/4)
  exact ⟨hint,hb.trans (exp_le_exp.mpr (by linarith))⟩

/-- For a small cell, a likelihood witness with mean close to one that
only sees unusually large positive fluctuations. -/
theorem exists_witness (hi : MeasurableSet I) (hm : 0 < mean Q n I) (hL : 0 < L)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hq : Q.real I ≤ δ^2/100)
    (hscale : √L/√(mean Q n I) ≤ δ^2/100) :
    ∃ W : (Fin n → ℝ) → ℝ, Measurable W ∧ (∀ X, 0 ≤ W X) ∧
      (∀ X, W X ≤ likelihood Q I ((1-2*δ)*√L / √(mean Q n I)) X) ∧
      (∀ X, W X ≤ exp ((1-δ)*L/2)) ∧
      (∀ X, score Q I X ^ 2 < (1-6*δ)*L → W X = 0) ∧
      1-2*exp (-(δ^2*L)/4) ≤ ∫ X, W X ∂law Q n := by
  let c := δ^2/100
  let b := 1-2*δ
  let t := b*√L/√(mean Q n I)
  let l := 1-3*δ
  let u := 1-δ
  let v := (1-8*c)*b^2/2*(√L/√(mean Q n I))
  let y := fun X : Fin n → ℝ => score Q I X / √L
  let S := y ⁻¹' Icc l u
  let W := S.indicator (likelihood Q I t)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1/8 := by unfold c; nlinarith
  have hb : 0 < b := by unfold b; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  have ht : t ∈ Icc (0:ℝ) c := ⟨by unfold t; positivity,
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hb')
      (by positivity)).trans hscale⟩
  have hv : v ∈ Icc (0:ℝ) c := by
    have hpos : 0 ≤ 1-8*c := by linarith
    have hsm : (1-8*c)*b^2/2 ≤ 1 := by nlinarith [mul_nonneg hc (sq_nonneg b)]
    exact ⟨by unfold v; positivity,(mul_le_of_le_one_left (by positivity) hsm).trans hscale⟩
  have hS : MeasurableSet S := by
    have hcnt : Measurable (count I : (Fin n → ℝ) → ℝ) :=
      Finset.measurable_fun_sum _ fun i _ =>
        (measurable_const.indicator hi).comp (measurable_pi_apply i)
    exact measurableSet_Icc.preimage (((hcnt.sub_const _).div_const _).div_const _)
  have hn (X : Fin n → ℝ) : 0 ≤ likelihood Q I t X :=
    likelihood_nonneg ⟨ht.1,ht.2.trans (by linarith)⟩ X
  have he (X : Fin n → ℝ) :
      likelihood Q I t X ≤ exp (L*((b-v)*y X-(1-8*c)*b^2/2)) := by
    have h := likelihood_bound hc hc' hq ht X
    unfold t at h
    rw [reduce_line hm hL] at h
    exact h
  have hp (X : Fin n → ℝ) := line_bounds (y := y X) hd hd' rfl hv
  refine ⟨W,(likelihood_measurable hi n t).indicator hS,
    fun X => indicator_nonneg (fun x _ => hn x) X,
    fun X => indicator_le_self' (fun x _ => hn x) X,?_,?_,?_⟩
  · intro X
    by_cases hx : X ∈ S
    · rw [show W X = likelihood Q I t X from indicator_of_mem hx _]
      exact (he X).trans (exp_le_exp.mpr (by
        exact (mul_le_mul_of_nonneg_left ((hp X).1 hx.2) hL.le).trans (by ring_nf; exact le_rfl)))
    exact le_trans (indicator_of_notMem hx _).le (exp_pos _).le
  · intro X hx
    apply indicator_of_notMem
    intro h
    have hl : (1-3*δ)*√L ≤ score Q I X := (le_div_iff₀ (by positivity : 0 < √L)).mp h.1
    have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (sqrt_nonneg L)) hl 2
    rw [mul_pow,sq_sqrt hL.le] at hsq
    linarith [mul_nonneg (sq_nonneg δ) hL.le]
  · obtain ⟨h1,hu1⟩ := shell_mean hi hm hc (by linarith) hscale δ
      (show l ≤ 1 by unfold l; linarith)
    obtain ⟨h2,hu2⟩ := shell_mean hi hm hc (by linarith) hscale δ
      (show u ≤ 1 by unfold u; linarith)
    have hw : Integrable W (law Q n) := (likelihood_integrable hi n t).indicator hS
    have hs (X : Fin n → ℝ) (A : ℝ)
        (hh : (b-v)*y X-(1-8*c)*b^2/2 ≤ A*y X-(1+c)*A^2/2-δ^2/4) :
        likelihood Q I t X ≤ shell Q I c δ L A X := by
      apply (he X).trans
      unfold shell
      rw [← restore_line hL]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hL.le)
    have hall : likelihood Q I t ≤ W + (shell Q I c δ L l + shell Q I c δ L u) := by
      intro X
      simp only [Pi.add_apply]
      have hn1 : 0 ≤ shell Q I c δ L l X := (exp_pos _).le
      have hn2 : 0 ≤ shell Q I c δ L u X := (exp_pos _).le
      by_cases hx : X ∈ S
      · rw [show W X = likelihood Q I t X from indicator_of_mem hx _]
        exact le_add_of_nonneg_right (add_nonneg hn1 hn2)
      rw [show W X = 0 from indicator_of_notMem hx _,zero_add]
      by_cases h : y X ≤ l
      · exact (hs X l ((hp X).2.1 h)).trans (le_add_of_nonneg_right hn2)
      have h' : u ≤ y X := le_of_not_gt fun hu => hx ⟨(not_le.mp h).le,hu.le⟩
      exact (hs X u ((hp X).2.2 h')).trans (le_add_of_nonneg_left hn1)
    have ih := integral_mono (likelihood_integrable hi n t) (hw.add (h1.add h2)) hall
    rw [likelihood_mean hi,integral_add' hw (h1.add h2),integral_add' h1 h2] at ih
    linarith only [ih,hu1,hu2]

end OracleCount.Penalised.Extreme.Fast
