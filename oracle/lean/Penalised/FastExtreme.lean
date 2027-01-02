module

public import Count.Sample
public import Penalised.TiltConcentration
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Count.Exp
import Mathlib.Tactic

/-! Sharp upper excess of standardised counts, with one budget for all selections. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme
open MeasureTheory ProbabilityTheory Real Set Filter Topology

variable {n : ℕ} {Q : Measure ℝ} [IsProbabilityMeasure Q] {a b c : ℝ}

abbrev law (Q : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => Q)
def mean (Q : Measure ℝ) (n : ℕ) (I : Set ℝ) := (n:ℝ) * Q.real I
def count (I : Set ℝ) (X : Fin n → ℝ) := ∑ i, I.indicator (1 : ℝ → ℝ) (X i)
def score (Q : Measure ℝ) (I : Set ℝ) (X : Fin n → ℝ) :=
  (count I X - mean Q n I) / √(mean Q n I)

theorem count_Ico (X : Fin n → ℝ) (a b : ℝ) :
    count (Ico a b) X / n = sampleMass X a b := by
  simp [count, sampleMass, Set.indicator, Set.mem_Ico]

theorem exp_cost {s : ℝ} (hs : s ≤ c) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    exp s - 1 - s ≤ (1+c)*s^2/2 := by
  have h := exp_bernstein_of_le hs
  apply le_of_mul_le_mul_left _ (show 0 < 1-c/3 by linarith)
  refine h.trans ?_
  have h1 : 1 ≤ (1-c/3)*(1+c) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]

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

private theorem majorize (z : ℝ) (hb : 1 ≤ b) :
    max (z^2-b^2) 0 ≤ 2 * (exp (b*z-b^2) + exp (-b*z-b^2)) := by
  have aux (x : ℝ) (h : b ≤ x) : x^2-b^2 ≤ 2*exp (b*x-b^2) := by
    have h1 : 0 ≤ b*x-b^2 := by nlinarith
    have h2 : x-b ≤ b*x-b^2 := by nlinarith
    have h3 : (x-b)^2 ≤ (b*x-b^2)^2 := by gcongr
    linarith [Real.quadratic_le_exp_of_nonneg h1]
  refine max_le ?_ (by positivity)
  rcases le_total b z with h|h
  · linarith [aux z h, exp_pos (-b*z-b^2)]
  rcases le_total b (-z) with h'|h'
  · have hneg := aux (-z) h'
    rw [show b * -z = -b*z by ring] at hneg
    nlinarith [exp_pos (b*z-b^2)]
  · exact le_trans (by nlinarith : z^2-b^2 ≤ 0) (by positivity)

def excess (Q : Measure ℝ) (b : ℝ) (I : Set ℝ) (X : Fin n → ℝ) :=
  max (score Q I X ^ 2 - b ^ 2) 0

/-- Direct integrated excess. No tail integral and no high-deviation cutoff. -/
theorem single {I : Set ℝ} (hI : MeasurableSet I) (hm : 0 < mean Q n I)
    (hb : 1 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1) (ha : b / √(mean Q n I) ≤ c) :
    Integrable (excess Q b I) (law Q n) ∧
    (∫ X, excess Q b I X ∂law Q n) ≤ 4*exp (-(1-c)*b^2/2) := by
  have hb' : 0 < b := by linarith
  have hneg : -b / √(mean Q n I) ≤ c := le_trans
    (div_le_div_of_nonneg_right (by linarith : -b ≤ b) (by positivity)) ha
  obtain ⟨hp,up⟩ := tilt hI hm hc hc' ha (b^2)
  obtain ⟨hn,un⟩ := tilt hI hm hc hc' hneg (b^2)
  have hmaj := (hp.add hn).const_mul (2:ℝ)
  have hf : Measurable (fun X : Fin n → ℝ => count I X) := by
    exact Finset.measurable_fun_sum _ fun i _ =>
      (measurable_const.indicator hI).comp (measurable_pi_apply i)
  have hmeas : Measurable (fun X : Fin n → ℝ => excess Q b I X) := by
    unfold excess score
    fun_prop
  have hint : Integrable (excess Q b I) (law Q n) := by
    refine hmaj.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with X
    rw [Real.norm_of_nonneg (show 0 ≤ excess Q b I X from le_max_right _ _)]
    exact majorize _ hb
  refine ⟨hint,(integral_mono hint hmaj fun X => majorize _ hb).trans ?_⟩
  simp only [integral_const_mul, Pi.add_apply, integral_add hp hn]
  rw [neg_sq] at un
  rw [show -(1-c)*b^2/2 = (1+c)*b^2/2-b^2 by ring]
  linarith

def budget (Q : Measure ℝ) (b : ℝ) (D : Finset (Set ℝ)) (X : Fin n → ℝ) :=
  ∑ I ∈ D, excess Q b I X

omit [IsProbabilityMeasure Q] in
/-- The same budget works pathwise for all subsets, including arbitrary
data-dependent choices. Only distinct candidates count. -/
theorem selection {D S : Finset (Set ℝ)} (hS : S ⊆ D) (X : Fin n → ℝ) :
    ∑ I ∈ S, score Q I X ^ 2 ≤ S.card*b^2 + budget Q b D X := by
  calc
    _ ≤ ∑ I ∈ S, (b^2 + excess Q b I X) := by
      refine Finset.sum_le_sum fun I _ => ?_
      unfold excess
      linarith [le_max_left (score Q I X ^ 2 - b^2) 0]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => le_max_right _ _)

/-- No independence across candidate sets. -/
theorem budget_mean {D : Finset (Set ℝ)}
    (hb : 1 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hD : ∀ I ∈ D, MeasurableSet I ∧ 0 < mean Q n I ∧ b / √(mean Q n I) ≤ c) :
    Integrable (budget Q b D) (law Q n) ∧
    (∫ X, budget Q b D X ∂law Q n) ≤ D.card * (4*exp (-(1-c)*b^2/2)) := by
  have h (I) (hi : I ∈ D) := single (hD I hi).1 (hD I hi).2.1 hb hc hc' (hD I hi).2.2
  have hInt (I) (hi : I ∈ D) := (h I hi).1
  refine ⟨integrable_finsetSum _ hInt, ?_⟩
  unfold budget
  rw [integral_finsetSum _ hInt]
  exact (Finset.sum_le_sum fun i hi => (h i hi).2).trans (by simp)

variable {L H d ε : ℝ}

/-- The catalogue can have up to d exp(L/2) H entries. -/
def cutoff (L H c : ℝ) := √((L + 2*log H + 2*log L)/(1-c))

theorem cutoff_spec (hL : 1 ≤ L) (hH : 1 ≤ H) (hc : 0 ≤ c) (hc' : c < 1) :
    1 ≤ cutoff L H c ∧
    (cutoff L H c)^2 = (L + 2*log H + 2*log L)/(1-c) := by
  have ht : 1 ≤ (L + 2*log H + 2*log L)/(1-c) := by
    apply (le_div_iff₀ (by linarith : 0 < 1-c)).2
    linarith [log_nonneg hH, log_nonneg hL]
  exact ⟨Real.one_le_sqrt.mpr ht, Real.sq_sqrt (by linarith)⟩

theorem catalogue {D : Finset (Set ℝ)}
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hd : 0 < d) (hc : 0 ≤ c) (hc' : c < 1)
    (hcard : (D.card : ℝ) ≤ d * exp (L/2) * H)
    (hD : ∀ I ∈ D, MeasurableSet I ∧ 0 < mean Q n I ∧
      cutoff L H c / √(mean Q n I) ≤ c) :
    (∫ X, budget Q (cutoff L H c) D X ∂law Q n) ≤ 4*d/L ∧
    ∀ ε : ℝ, 0 < ε → (law Q n).real {X | ε*d ≤ budget Q (cutoff L H c) D X} ≤
      4/(ε*L) := by
  have hl : 0 < L := by linarith
  have hh : 0 < H := by linarith
  obtain ⟨hb,hs⟩ := cutoff_spec hL hH hc hc'
  obtain ⟨hi,hu⟩ := budget_mean hb hc hc'.le hD
  have he : -(1-c)*(cutoff L H c)^2/2 = -(L/2 + log H + log L) := by
    rw [hs, neg_mul, mul_div_cancel₀ _ (by linarith : 1-c ≠ 0)]
    ring
  have hm : (∫ X, budget Q (cutoff L H c) D X ∂law Q n) ≤ 4*d/L := by
    refine hu.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
    rw [he, exp_neg, exp_add, exp_add, exp_log hh, exp_log hl]
    apply le_of_eq
    field_simp
  refine ⟨hm,fun ε hε => ?_⟩
  have hpos : 0 ≤ᵐ[law Q n] budget Q (cutoff L H c) D :=
    Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  apply le_of_mul_le_mul_left _ (show 0 < ε*d by positivity)
  refine (mul_meas_ge_le_integral_of_nonneg hpos hi _).trans (hm.trans ?_)
  apply le_of_eq
  field_simp

theorem negligible {L H c d : ℕ → ℝ} {D : ℕ → Finset (Set ℝ)}
    (hL : Tendsto L atTop atTop)
    (h : ∀ᶠ n in atTop, 1 ≤ H n ∧ 0 < d n ∧ 0 ≤ c n ∧ c n < 1 ∧
      ((D n).card : ℝ) ≤ d n * exp (L n/2) * H n ∧
      ∀ I ∈ D n, MeasurableSet I ∧ 0 < mean Q n I ∧
        cutoff (L n) (H n) (c n) / √(mean Q n I) ≤ c n) :
    ConvergesProb (law Q) (fun n X => budget Q (cutoff (L n) (H n) (c n)) (D n) X / d n) 0 := by
  intro ε hε
  have hu : Tendsto (fun n => 4/(ε*L n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hL.const_mul_atTop hε)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hu
  filter_upwards [hL.eventually (eventually_ge_atTop 1), h] with n hl hn
  obtain ⟨hh,hd,hc,hc',hk,hi⟩ := hn
  have hp (X : Fin n → ℝ) : 0 ≤ budget Q (cutoff (L n) (H n) (c n)) (D n) X :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  simpa only [sub_zero, abs_of_nonneg (div_nonneg (hp _) hd.le), le_div_iff₀ hd] using
    (catalogue hl hh hd hc hc' hk hi).2 ε hε

omit [IsProbabilityMeasure Q] in
theorem perturb {x y δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (h : |x| ≤ |y| + δ) :
    x^2 ≤ (b+δ)^2 + (1+δ/b)*max (y^2-b^2) 0 := by
  have hx : x^2 ≤ (|y|+δ)^2 := by rw [← sq_abs x]; gcongr
  rcases le_total |y| b with hy|hy
  · refine hx.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    gcongr
  · have hyy : b^2 ≤ y^2 := by rw [← sq_abs y]; gcongr
    rw [max_eq_left (sub_nonneg.mpr hyy), ← sq_abs y]
    refine hx.trans ?_
    field_simp
    nlinarith [mul_nonneg hδ (sq_nonneg (|y|-b))]

/-- The centred error of rounding a bin is measured in the original bin's units. -/
theorem core {I J : Set ℝ} {δ : ℝ} {X : Fin n → ℝ} (hsub : J ⊆ I)
    (hm : 0 < mean Q n J)
    (hr : |(count I X - mean Q n I) - (count J X - mean Q n J)| ≤ δ * √(mean Q n I)) :
    |score Q I X| ≤ |score Q J X| + δ := by
  have hle : mean Q n J ≤ mean Q n I :=
    mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
  have hp := Real.sqrt_pos.mpr (hm.trans_le hle)
  unfold score
  rw [abs_div, abs_div, abs_of_pos hp, abs_of_pos (Real.sqrt_pos.mpr hm)]
  refine le_trans ?_ (add_le_add_left
    (div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hm) (sqrt_le_sqrt hle)) δ)
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hp]
  exact (abs_sub_abs_le_abs_sub _ _).trans hr

/-- Simultaneous weighted estimate for arbitrary disjoint bins rounded inwards.
Both the choice of bins and the rounding map can depend on the data. -/
theorem rounded {D S : Finset (Set ℝ)} {δ M : ℝ} (X : Fin n → ℝ)
    (J : Set ℝ → Set ℝ) (weight : Set ℝ → ℝ)
    (hb : 0 < b) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hdis : (↑S : Set (Set ℝ)).PairwiseDisjoint id)
    (hw : ∀ I ∈ S, 0 ≤ weight I ∧ weight I ≤ M)
    (hr : ∀ I ∈ S, J I ∈ D ∧ J I ⊆ I ∧ 0 < mean Q n (J I) ∧
      |(count I X - mean Q n I) - (count (J I) X - mean Q n (J I))| ≤ δ * √(mean Q n I)) :
    ∑ I ∈ S, weight I * score Q I X ^ 2 ≤
      (∑ I ∈ S, weight I) * (b+δ)^2 + M*(1+δ/b)*budget Q b D X := by
  classical
  have inj : Set.InjOn J ↑S := by
    intro I hi K hk he
    by_contra hne
    have hsub : J I ⊆ K := he.symm ▸ (hr K hk).2.1
    have hz : J I = ∅ := Set.eq_empty_of_forall_notMem fun _ hx =>
      Set.disjoint_left.mp (hdis hi hk hne) ((hr I hi).2.1 hx) (hsub hx)
    have hp := (hr I hi).2.2.1
    simp [hz, mean] at hp
  have hsub : S.image J ⊆ D := Finset.image_subset_iff.mpr fun I hi => (hr I hi).1
  have hsum : (∑ I ∈ S, excess Q b (J I) X) ≤ budget Q b D X := by
    rw [← Finset.sum_image (f := fun K => excess Q b K X) inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
  calc
    _ ≤ ∑ I ∈ S, (weight I * (b+δ)^2 + M*(1+δ/b)*excess Q b (J I) X) := by
      refine Finset.sum_le_sum fun I hi => ?_
      obtain ⟨_,hs,hm,he⟩ := hr I hi
      have h := perturb hb hδ (core hs hm he)
      refine (mul_le_mul_of_nonneg_left h (hw I hi).1).trans ?_
      rw [mul_add, ← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hw I hi).2 (by positivity)) (le_max_right _ _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- A sufficient minimum expected count and an additive price bound. -/
theorem calibration {m : ℝ} (hL : 1 ≤ L) (hH : 1 ≤ H) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hm : 0 < m) (hsize : 2*(L + 2*log H + 2*log L) ≤ c^2*m) :
    cutoff L H c / √m ≤ c ∧
    (cutoff L H c)^2 ≤ L + 4*(log H + log L) + 2*c*L := by
  have hs := (cutoff_spec hL hH hc.le (by linarith)).2
  have ht : 0 < 1-c := by linarith
  constructor
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hm)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs, mul_pow, Real.sq_sqrt hm.le, div_le_iff₀ ht]
    nlinarith [mul_nonneg (show 0 ≤ c^2*m by positivity) (show 0 ≤ 1/2-c by linarith)]
  · rw [hs, div_le_iff₀ ht]
    have hx : 0 ≤ 2*(log H + log L) + c*L := by
      have := log_nonneg hH
      have := log_nonneg hL
      positivity
    nlinarith [mul_nonneg hx (show 0 ≤ 1-2*c by linarith)]

end OracleCount.Penalised.Extreme
