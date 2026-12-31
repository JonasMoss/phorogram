import RandomCuts.Early

/-! # Stopping early above the critical price: one constant

In a long bin the first cut is nearly always made, whatever its place. So the mean cost F satisfies
F l = 2 ∫ F(yl) dy up to O(l^(3/4)), and F l / l converges. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
open PricedTree (Field noise child)
variable {l t K J : ℝ} {d : ℕ}

theorem mean_nonneg (R : Rule) (d : ℕ) (hl : 0 ≤ l) : 0 ≤ mean R d l :=
  integral_nonneg_of_ae (base_in.mono fun q hq => (excess_bound R d q.2 hq hl).1)

theorem meanRule_meas {R : Rule} (hR : R.Meas) (d : ℕ) : Measurable (mean R d) := by
  have : Measurable fun x : ℝ × Tree ℝ × Field => excess R d x.2.1 x.1 x.2.2 :=
    excess_meas hR d (measurable_fst.comp measurable_snd) measurable_fst (measurable_snd.comp measurable_snd)
  exact this.stronglyMeasurable.integral_prod_right'.measurable

/-- The mean over one piece of the first cut, on an event of the first cut. -/
theorem fork_integral {R : Rule} (hR : R.Meas) (d : ℕ) (b : Bool) (hl : 0 ≤ l) {g : ℝ → ℝ} (hg : Measurable g)
    (hg' : ∀ p ∈ Ioo (0:ℝ) 1, g p ∈ Icc 0 l) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Integrable (fun q : Tree ℝ × Field => A.indicator (fun _ => excess R d (below b q.1) (g (q.1 [])) (child b q.2))
      (q.1 [], q.2 [])) base ∧
    ∫ q : Tree ℝ × Field, A.indicator (fun _ => excess R d (below b q.1) (g (q.1 [])) (child b q.2))
      (q.1 [], q.2 []) ∂base = ∫ x in A, mean R d (g x.1) ∂first := by
  let F : (ℝ × ℝ) × Tree ℝ × Field → ℝ := fun y => A.indicator (fun x => excess R d y.2.1 (g x.1) y.2.2) y.1
  have hF : Measurable F := by
    have h1 : Measurable fun y : (ℝ × ℝ) × Tree ℝ × Field => excess R d y.2.1 (g y.1.1) y.2.2 :=
      excess_meas hR d (measurable_fst.comp measurable_snd) (hg.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp measurable_snd)
    exact h1.indicator (measurable_fst hA)
  have iF : Integrable F (first.prod base) := by
    have ib : Integrable (fun y : (ℝ × ℝ) × Tree ℝ × Field => l^3/12 + full d y.2.2) (first.prod base) :=
      (integrable_const _).add (((full_int d).comp_snd cuts).comp_snd first)
    refine ib.mono' hF.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae first_in,
      Measure.quasiMeasurePreserving_snd.ae base_in] with y h1 h2
    have hp := hg' _ h1
    have h3 := excess_bound R d y.2.2 h2 hp.1
    have h4 : g y.1.1^3 ≤ l^3 := pow_le_pow_left₀ hp.1 hp.2 3
    have h5 := full_nonneg d y.2.2
    by_cases h : y.1 ∈ A
    · simp only [F, indicator_of_mem h]; rw [Real.norm_of_nonneg h3.1]; linarith [h3.2]
    · simp only [F, indicator_of_notMem h, norm_zero]; positivity
  refine ⟨(fork b).integrable_comp_of_integrable iF, ?_⟩
  have e1 : ∫ q : Tree ℝ × Field, F ((q.1 [], q.2 []), (below b q.1, child b q.2)) ∂base = ∫ y, F y ∂first.prod base := by
    rw [← (fork b).map_eq, integral_map (fork b).measurable.aemeasurable hF.aestronglyMeasurable]
  refine e1.trans ?_
  rw [integral_prod _ iF, ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ A
  · simp only [F, indicator_of_mem h]; rfl
  · simp only [F, indicator_of_notMem h, integral_zero]

/-- The chance that a long bin is kept. -/
theorem keep_small (h0 : 0 ≤ t) : ∃ S : ℝ, 0 ≤ S ∧ ∀ l, 0 < l →
    first.real {x | Cut t l x}ᶜ * (l^3/12) ≤ S * l^(3/4:ℝ) := by
  set T := ∫⁻ u, spike (u*(1-u)) ∂uniform
  have hT : T ≠ ∞ := edge_spike.ne
  refine ⟨(3+2*t)*T.toReal, by positivity, fun l hl => ?_⟩
  have hc := (cut_meas t l).compl
  have hr : 0 ≤ l^(3/4:ℝ) := by positivity
  have i1 : Integrable (fun z : ℝ => l^(3/4:ℝ)*(1+2*(z^2+t))) nor :=
    ((integrable_const 1).add ((PricedTree.sq_int.add (integrable_const t)).const_mul 2)).const_mul _
  have e1 : ∫ z, l^(3/4:ℝ)*(1+2*(z^2+t)) ∂nor = l^(3/4:ℝ)*(3+2*t) := by
    rw [integral_const_mul]
    congr 1
    have : (fun z : ℝ => 1+2*(z^2+t)) = fun z => 2*z^2 + (1+2*t) := by ext z; ring
    rw [this, integral_add (PricedTree.sq_int.const_mul 2) (integrable_const _), integral_const_mul, PricedTree.sq_mean]
    simp; ring
  have h : ENNReal.ofReal (l^3/12) * first {x | Cut t l x}ᶜ ≤ ENNReal.ofReal (l^(3/4:ℝ)*(3+2*t)) * T := by
    calc _ = ∫⁻ _ in {x | Cut t l x}ᶜ, ENNReal.ofReal (l^3/12) ∂first := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in {x | Cut t l x}ᶜ, spike (x.1*(1-x.1)) * ENNReal.ofReal (l^(3/4:ℝ)*(1+2*(x.2^2+t))) ∂first := by
          refine setLIntegral_mono_ae (by fun_prop) ?_
          filter_upwards [first_in] with x hp hx
          have hx' : (x.2 - half l x.1)^2 ≤ t := not_lt.mp hx
          have hh := half_sq hl.le hp
          rw [mul_comm]
          refine near_big (mul_pos hp.1 (sub_pos.mpr hp.2)) hl ?_
          nlinarith [sq_nonneg (2*x.2 - half l x.1)]
      _ ≤ ∫⁻ x, spike (x.1*(1-x.1)) * ENNReal.ofReal (l^(3/4:ℝ)*(1+2*(x.2^2+t))) ∂first := setLIntegral_le_lintegral _ _
      _ = T * ∫⁻ z, ENNReal.ofReal (l^(3/4:ℝ)*(1+2*(z^2+t))) ∂nor :=
          lintegral_prod_mul (μ := uniform) (ν := nor) (f := fun u => spike (u*(1-u)))
            (g := fun z => ENNReal.ofReal (l^(3/4:ℝ)*(1+2*(z^2+t)))) (Measurable.aemeasurable (by fun_prop))
            (Measurable.aemeasurable (by fun_prop))
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun z => by positivity), e1, mul_comm]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h2
  unfold Measure.real
  linarith

theorem mean_bound (hb : ∀ d l, 0 < l → meanWeight 1 t d l ≤ ENNReal.ofReal (K + J*l^3)) (hK : 0 ≤ K)
    (hJ : 0 ≤ J) (hl : 0 < l) (d : ℕ) : mean (early t) d l ≤ (1+K+J)*(1+l^3) := by
  have wm : Measurable fun q : Tree ℝ × Field => weight 1 t d q.1 l q.2 :=
    weight_meas 1 t d measurable_fst measurable_const measurable_snd
  have l3 : 0 < l^3 := by positivity
  have h1 := hb d l hl
  have fin : ∫⁻ q, weight 1 t d q.1 l q.2 ∂base ≠ ∞ := (h1.trans_lt ENNReal.ofReal_lt_top).ne
  have iw := integrable_toReal_of_lintegral_ne_top wm.aemeasurable fin
  have h2 : mean (early t) d l ≤ ∫ q : Tree ℝ × Field, (l^3/12 + (weight 1 t d q.1 l q.2).toReal) ∂base := by
    refine integral_mono_ae (excess_int (early_meas t) d hl.le) ((integrable_const _).add iw) ?_
    filter_upwards [base_in] with q hq
    change excess (early t) d q.1 l q.2 ≤ _
    rw [excess_sum _ d q.2 hq hl.le, weight_sum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ => by positivity)]
    gcongr with v
    nlinarith [sq_nonneg (bent v q.1 l)]
  have h3 : ∫ q : Tree ℝ × Field, (l^3/12 + (weight 1 t d q.1 l q.2).toReal) ∂base ≤ l^3/12 + (K+J*l^3) := by
    refine (integral_add (integrable_const _) iw).trans_le ?_
    rw [integral_const, probReal_univ, one_smul, integral_toReal wm.aemeasurable (ae_lt_top wm fin)]
    exact add_le_add le_rfl (ENNReal.toReal_le_of_le_ofReal (by positivity) h1)
  nlinarith [mul_nonneg hK l3.le]

/-- The mean cost almost satisfies the renewal equation, uniformly in the depth. -/
theorem early_step (h0 : 0 ≤ t) (h : chance t 0 < 1/2) : ∃ D : ℝ, ∀ d, ∀ l ≥ 1,
    |mean (early t) (d+1) l - 2 * ∫ y in Ioo 0 1, mean (early t) d (y*l)| ≤ D * l^(3/4:ℝ) := by
  obtain ⟨K, J, hK, hJ, hb⟩ := weight_bounded h0 h
  obtain ⟨S, hS, hs⟩ := keep_small h0
  refine ⟨1 + (1+48*(1+K+J))*S, fun d l hl => ?_⟩
  have l0 : 0 < l := by linarith
  have l3 : 1 ≤ l^3 := one_le_pow₀ hl
  set A := {x : ℝ × ℝ | Cut t l x} with hAdef
  have hc : MeasurableSet A := cut_meas t l
  set B := (1+K+J)*(1+l^3)
  have mb (y : ℝ) (hy : y ∈ Ioo 0 l) : mean (early t) d y ≤ B := by
    refine (mean_bound hb hK hJ hy.1 d).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := pow_le_pow_left₀ hy.1.le hy.2.le 3
    linarith
  -- the two pieces
  have in1 (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : l*p ∈ Ioo 0 l := ⟨mul_pos l0 hp.1, by nlinarith [hp.2]⟩
  have in2 (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : l*(1-p) ∈ Ioo 0 l :=
    ⟨mul_pos l0 (sub_pos.mpr hp.2), by nlinarith [hp.1]⟩
  have F1 {A} (hA) := fork_integral (early_meas t) d false l0.le (g := fun p => l*p) (by fun_prop)
    (fun p hp => Ioo_subset_Icc_self (in1 p hp)) (A := A) hA
  have F2 {A} (hA) := fork_integral (early_meas t) d true l0.le (g := fun p => l*(1-p)) (by fun_prop)
    (fun p hp => Ioo_subset_Icc_self (in2 p hp)) (A := A) hA
  have u1 := F1 MeasurableSet.univ
  have u2 := F2 MeasurableSet.univ
  have v1 := F1 hc.compl
  have v2 := F2 hc.compl
  simp only [indicator_univ, Measure.restrict_univ] at u1 u2
  -- their mean without the event
  have w1 : ∫ x : ℝ × ℝ, mean (early t) d (l*x.1) ∂first = ∫ y in Ioo 0 1, mean (early t) d (y*l) := by
    rw [integral_fun_fst (μ := uniform) (ν := nor) fun p : ℝ => mean (early t) d (l*p), probReal_univ, one_smul,
      uniform, integral_Icc_eq_integral_Ioo]
    simp only [mul_comm]
  have w2 : ∫ x : ℝ × ℝ, mean (early t) d (l*(1-x.1)) ∂first = ∫ y in Ioo 0 1, mean (early t) d (y*l) := by
    rw [integral_fun_fst (μ := uniform) (ν := nor) fun p : ℝ => mean (early t) d (l*(1-p)), probReal_univ, one_smul,
      uniform, integral_Icc_eq_integral_Ioo, flip_int fun p => mean (early t) d (l*p)]
    simp only [mul_comm]
  have small (g : ℝ → ℝ) (hg : ∀ p ∈ Ioo (0:ℝ) 1, g p ∈ Ioo 0 l) :
      ∫ x in Aᶜ, mean (early t) d (g x.1) ∂first ≤ first.real Aᶜ * B := by
    have hh : ∀ᵐ x ∂first.restrict Aᶜ, ‖mean (early t) d (g x.1)‖ ≤ B :=
      ae_restrict_of_ae (first_in.mono fun x hx => by
        rw [Real.norm_of_nonneg (mean_nonneg _ d (hg _ hx).1.le)]; exact mb _ (hg _ hx))
    have := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top first Aᶜ) hh
    rw [mul_comm]
    exact (le_abs_self _).trans this
  have s1 := small _ in1
  have s2 := small _ in2
  have i0 := excess_int (early_meas t) (d+1) l0.le
  have root : MeasurePreserving (fun q : Tree ℝ × Field => q.2 []) base nor := root_law.comp measurePreserving_snd
  have isq : Integrable (fun q : Tree ℝ × Field => q.2 []^2) base := root.integrable_comp_of_integrable PricedTree.sq_int
  have esq : ∫ q : Tree ℝ × Field, q.2 []^2 ∂base = 1 := by
    have := integral_map (μ := base) root.measurable.aemeasurable (f := fun z : ℝ => z^2)
      (Continuous.aestronglyMeasurable (by fun_prop))
    rw [root.map_eq, PricedTree.sq_mean] at this
    exact this.symm
  have rm : MeasurePreserving (fun q : Tree ℝ × Field => (q.1 [], q.2 [])) base first :=
    measurePreserving_fst.comp (fork false)
  have ic : Integrable (fun q : Tree ℝ × Field => Aᶜ.indicator (fun _ => l^3/12) (q.1 [], q.2 [])) base :=
    rm.integrable_comp_of_integrable ((integrable_const (l^3/12)).indicator hc.compl)
  have ec : ∫ q : Tree ℝ × Field, Aᶜ.indicator (fun _ => l^3/12) (q.1 [], q.2 []) ∂base = first.real Aᶜ * (l^3/12) := by
    have := integral_map (μ := base) rm.measurable.aemeasurable (f := Aᶜ.indicator fun _ => l^3/12)
      (measurable_const.indicator hc.compl).aestronglyMeasurable
    rw [rm.map_eq, integral_indicator hc.compl, setIntegral_const] at this
    exact this.symm
  -- the difference at one point
  have key : ∀ᵐ q ∂base, ‖excess (early t) (d+1) q.1 l q.2 - (excess (early t) d (below false q.1) (l*q.1 []) (child false q.2) +
      excess (early t) d (below true q.1) (l*(1-q.1 [])) (child true q.2))‖ ≤
      (q.2 []^2 + Aᶜ.indicator (fun _ => l^3/12) (q.1 [], q.2 [])) +
      (Aᶜ.indicator (fun _ => excess (early t) d (below false q.1) (l*q.1 []) (child false q.2)) (q.1 [], q.2 []) +
       Aᶜ.indicator (fun _ => excess (early t) d (below true q.1) (l*(1-q.1 [])) (child true q.2)) (q.1 [], q.2 [])) := by
    filter_upwards [base_in] with q hq
    have a := (excess_bound (early t) d (child false q.2) (hq.below false) (in1 _ (hq [])).1.le).1
    have b := (excess_bound (early t) d (child true q.2) (hq.below true) (in2 _ (hq [])).1.le).1
    have z := sq_nonneg (q.2 [])
    rw [excess]
    by_cases hx : Cut t l (q.1 [], q.2 [])
    · have : (q.1 [], q.2 []) ∉ Aᶜ := fun h => h hx
      rw [ite_eq_left (show early t d (view q.1 l q.2) from hx), indicator_of_notMem this, indicator_of_notMem this,
        indicator_of_notMem this, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · have : (q.1 [], q.2 []) ∈ Aᶜ := hx
      rw [ite_eq_right (show ¬early t d (view q.1 l q.2) from hx), indicator_of_mem this, indicator_of_mem this,
        indicator_of_mem this, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  have hsum := u1.1.add u2.1
  have e : mean (early t) (d+1) l - 2 * ∫ y in Ioo 0 1, mean (early t) d (y*l) =
      ∫ q : Tree ℝ × Field, (excess (early t) (d+1) q.1 l q.2 - (excess (early t) d (below false q.1) (l*q.1 []) (child false q.2) +
        excess (early t) d (below true q.1) (l*(1-q.1 [])) (child true q.2))) ∂base := by
    have e2 := (integral_add u1.1 u2.1).trans (congrArg₂ (· + ·) (u1.2.trans w1) (u2.2.trans w2))
    refine (Eq.trans ?_ (integral_sub i0 hsum).symm)
    rw [two_mul, ← e2]; rfl
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((isq.add ic).add (v1.1.add v2.1)) key).trans ?_
  have tot := (integral_add (isq.add ic) (v1.1.add v2.1)).trans (congrArg₂ (· + ·)
    ((integral_add isq ic).trans (congrArg₂ (· + ·) esq ec)) ((integral_add v1.1 v2.1).trans (congrArg₂ (· + ·) v1.2 v2.2)))
  refine tot.trans_le ?_
  have hm := hs l l0
  have hq : 0 ≤ first.real Aᶜ := measureReal_nonneg
  have hr : 1 ≤ l^(3/4:ℝ) := Real.one_le_rpow hl (by norm_num)
  have h1 : first.real Aᶜ * B ≤ 24*(1+K+J)*(first.real Aᶜ * (l^3/12)) := by
    have : B ≤ 24*(1+K+J)*(l^3/12) := by
      have : (1+K+J)*(1+l^3) ≤ (1+K+J)*(2*l^3) := by gcongr; linarith
      linarith
    calc _ ≤ first.real Aᶜ * (24*(1+K+J)*(l^3/12)) := mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring
  have h2 : (1+48*(1+K+J))*(first.real Aᶜ * (l^3/12)) ≤ (1+48*(1+K+J))*(S*l^(3/4:ℝ)) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  linarith

/-- The mean cost of the whole tree. -/
def meanLimit (t l : ℝ) : ℝ := ∫ q, limit t q l ∂base

/-- The mean cost per unit of length converges. -/
theorem early_converges (h0 : 0 ≤ t) (h : chance t 0 < 1/2) :
    ∃ C, 0 ≤ C ∧ Tendsto (fun l => meanLimit t l / l) atTop (𝓝 C) := by
  obtain ⟨K, J, hK, hJ, hb⟩ := weight_bounded h0 h
  obtain ⟨D, hD⟩ := early_step h0 h
  have li {l : ℝ} (hl : 0 < l) := (mean_tendsto h0 h hl).1
  let F : ℝ → ℝ := (Ioi 0).indicator (meanLimit t)
  have hF {l : ℝ} (hl : 0 < l) : F l = meanLimit t l := indicator_of_mem (mem_Ioi.mpr hl) _
  have mF : Measurable F := by
    refine measurable_of_tendsto_metrizable (f := fun d => (Ioi 0).indicator (mean (early t) d))
      (fun d => (meanRule_meas (early_meas t) d).indicator measurableSet_Ioi) (tendsto_pi_nhds.mpr fun l => ?_)
    by_cases hl : l ∈ Ioi (0:ℝ)
    · simp only [F, indicator_of_mem hl]; exact li hl
    · simp only [F, indicator_of_notMem hl]; exact tendsto_const_nhds
  have F0 (l : ℝ) (hl : 0 < l) : 0 ≤ F l := by
    rw [hF hl]; exact ge_of_tendsto' (li hl) fun d => mean_nonneg _ d hl.le
  have FB (l : ℝ) (hl : 0 < l) : F l ≤ (1+K+J)*(1+l^3) := by
    rw [hF hl]; exact le_of_tendsto' (li hl) fun d => mean_bound hb hK hJ hl d
  have one (y : ℝ) : midDens 0 y = 1 := by simp [midDens]
  obtain ⟨C, hC, hlim⟩ := ratio_limit (mid_shape 0) mF F0 (fun X => ⟨(1+K+J)*(1+X^3), fun l hl hX =>
    (FB l hl).trans (by gcongr)⟩) (D := D) fun l hl => by
      have l0 : 0 < l := by linarith
      simp only [one, mul_one]
      have t1 := (li l0).comp (tendsto_add_atTop_nat 1)
      have t2 : Tendsto (fun d => ∫ y in Ioo 0 1, mean (early t) d (y*l)) atTop (𝓝 (∫ y in Ioo 0 1, F (y*l))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1+K+J)*(1+l^3))
          (fun d => ((meanRule_meas (early_meas t) d).comp (measurable_id.mul_const l)).aestronglyMeasurable)
          (integrable_const _) (fun d => ?_) ?_
        · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy => ?_)
          have y0 := mul_pos hy.1 l0
          rw [Real.norm_of_nonneg (mean_nonneg _ d y0.le)]
          refine (mean_bound hb hK hJ y0 d).trans ?_
          have : y*l ≤ l := by nlinarith [hy.2]
          gcongr
        · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun y hy => ?_)
          rw [hF (mul_pos hy.1 l0)]; exact li (mul_pos hy.1 l0)
      rw [hF l0]
      exact le_of_tendsto' ((t1.sub (t2.const_mul 2)).abs) fun d => hD d l hl
  refine ⟨C, hC, hlim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [hF hl]

end OracleCount.RandomCuts
