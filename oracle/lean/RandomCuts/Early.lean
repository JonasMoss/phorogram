import RandomCuts.Price
import RandomCuts.Error

/-! # Stopping early above the critical price: a finite tree

If a cut in pure noise has a chance below 1/2, the mean number of cuts and the mean noise are at most
K + J l³. So the tree is finite, and its mean cost is finite. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
open PricedTree (Field noise child)
variable {l t K J : ℝ} {d : ℕ}

/-- The first cut and its noise. -/
abbrev first : Measure (ℝ × ℝ) := uniform.prod nor

theorem first_in : ∀ᵐ x ∂first, x.1 ∈ Ioo (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae uniform_ae

theorem half_sq (hl : 0 ≤ l) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : half l p^2 = l^3*(p*(1-p))/4 := by
  have h1 := hp.1
  have h2 := sub_pos.mpr hp.2
  rw [half, div_pow, Real.sq_sqrt (by positivity)]; norm_num

theorem uniform_var : ∫ p, p*(1-p) ∂uniform = 1/6 := by
  rw [uniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have : (fun p : ℝ => p*(1-p)) = fun p => p - p^2 := by ext p; ring
  rw [this, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, integral_pow]
  norm_num

/-- **The mean number of cuts plus their mean noise is at most K + J l³, at every depth.** -/
theorem weight_bounded (h0 : 0 ≤ t) (h : chance t 0 < 1/2) : ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧
    ∀ d l, 0 < l → meanWeight 1 t d l ≤ ENNReal.ofReal (K + J*l^3) := by
  set δ := 1/2 - chance t 0 with hδ
  have δ0 : 0 < δ := by linarith
  have δ1 : δ ≤ 1/2 := by have : 0 ≤ chance t 0 := measureReal_nonneg; linarith
  set K := 2/δ
  have K0 : 0 < K := by positivity
  have hK : δ*K = 2 := mul_div_cancel₀ _ δ0.ne'
  set J := (4+2*K)/(4*δ^2)
  have J0 : 0 < J := by positivity
  have hJ : J*(4*δ^2) = 4+2*K := div_mul_cancel₀ _ (by positivity)
  refine ⟨K, J, K0.le, J0.le, fun d => ?_⟩
  induction d with
  | zero => intro l _; simp [meanWeight, weight]
  | succ d ih =>
    intro l hl
    have hc := cut_meas t l
    have l3 : 0 < l^3 := by positivity
    rw [weight_step]
    -- the bound one level down
    have down : ∀ᵐ x ∂first, meanWeight 1 t d (l*x.1) + meanWeight 1 t d (l*(1-x.1)) ≤
        ENNReal.ofReal (2*K + J*l^3*(1-3*(x.1*(1-x.1)))) := by
      filter_upwards [first_in] with x hx
      have h1 := hx.1
      have h2 := sub_pos.mpr hx.2
      refine (add_le_add (ih _ (by positivity)) (ih _ (by positivity))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have sq1 : Integrable (fun x : ℝ × ℝ => 1+x.2^2) first :=
      (integrable_const _).add (PricedTree.sq_int.comp_snd uniform)
    have sq2 : ∫ x : ℝ × ℝ, (1+x.2^2) ∂first = 2 := by
      refine (integral_add (integrable_const _) (PricedTree.sq_int.comp_snd uniform)).trans ?_
      have := integral_fun_snd (μ := uniform) (ν := nor) fun z : ℝ => z^2
      rw [this, PricedTree.sq_mean]; norm_num
    rcases le_total (l^3) (4*δ^2) with hs | hs
    · -- a short bin
      have mass : first {x | Cut t l x} ≤ ENNReal.ofReal ((1-δ)/2) := by
        rw [Measure.prod_apply hc]
        refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((1-δ)/2)) ?_).trans (by simp)
        filter_upwards [uniform_ae] with p hp
        have hh : half l p ≤ δ/2 := by
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          rw [half_sq hl.le hp]
          have : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
          have := mul_le_mul_of_nonneg_left this l3.le
          linarith
        have h1 := chance_near (half_nonneg l p) h0
        have h2 : chance t (half l p) ≤ (1-δ)/2 := by linarith
        change nor {z | t < (z - half l p)^2} ≤ _
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal h2
      calc _ ≤ ∫⁻ x in {x | Cut t l x}, (ENNReal.ofReal (1+x.2^2) + ENNReal.ofReal (2*K+J*l^3)) ∂first := by
            refine setLIntegral_mono_ae (by fun_prop) ?_
            filter_upwards [down, first_in] with x hx hp _
            rw [add_assoc]
            refine add_le_add le_rfl (hx.trans (ENNReal.ofReal_le_ofReal ?_))
            have := mul_pos hp.1 (sub_pos.mpr hp.2)
            have := mul_pos (mul_pos J0 l3) this
            linarith
        _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal (2*K+J*l^3) * ENNReal.ofReal ((1-δ)/2) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            refine add_le_add ((setLIntegral_le_lintegral _ _).trans_eq ?_) (mul_le_mul_right mass _)
            rw [← sq2, ofReal_integral_eq_lintegral_ofReal sq1 (ae_of_all _ fun x => by positivity)]
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by
              have : 0 ≤ 1-δ := by linarith
              positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have : 0 ≤ (1+δ)*(J*l^3) := by positivity
            nlinarith
    · -- a long bin
      have i2 : Integrable (fun x : ℝ × ℝ => 2*K + J*l^3*(1-3*(x.1*(1-x.1)))) first := by
        have i : Integrable (fun p : ℝ => 2*K + J*l^3*(1-3*(p*(1-p)))) uniform :=
          (Continuous.integrableOn_Icc (by fun_prop))
        exact i.comp_fst nor
      have e2 : ∫ x : ℝ × ℝ, (2*K + J*l^3*(1-3*(x.1*(1-x.1)))) ∂first = 2*K + J*l^3/2 := by
        rw [integral_fun_fst (μ := uniform) (ν := nor) fun p : ℝ => 2*K + J*l^3*(1-3*(p*(1-p)))]
        have ip : Integrable (fun p : ℝ => p*(1-p)) uniform := Continuous.integrableOn_Icc (by fun_prop)
        have : (fun p : ℝ => 2*K + J*l^3*(1-3*(p*(1-p)))) = fun p => (2*K+J*l^3) - 3*J*l^3*(p*(1-p)) := by
          ext p; ring
        rw [this, integral_sub (integrable_const _) (ip.const_mul _), integral_const_mul, uniform_var]
        simp; ring
      calc _ ≤ ∫⁻ x, ENNReal.ofReal ((1+x.2^2) + (2*K + J*l^3*(1-3*(x.1*(1-x.1))))) ∂first := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae ?_)
            filter_upwards [down, first_in] with x hx hp
            have : 3*(x.1*(1-x.1)) ≤ 1 := by nlinarith [sq_nonneg (x.1-1/2)]
            have : 0 ≤ J*l^3*(1-3*(x.1*(1-x.1))) := mul_nonneg (by positivity) (by linarith)
            rw [add_assoc, ENNReal.ofReal_add (p := 1+x.2^2) (by positivity) (by positivity)]
            exact add_le_add le_rfl hx
        _ = ENNReal.ofReal (2 + (2*K + J*l^3/2)) := by
            refine (ofReal_integral_eq_lintegral_ofReal (sq1.add i2) ?_).symm.trans ?_
            swap
            · congr 1; exact (integral_add sq1 i2).trans (by rw [sq2, e2])
            · filter_upwards [first_in] with x hp
              have : 3*(x.1*(1-x.1)) ≤ 1 := by nlinarith [sq_nonneg (x.1-1/2)]
              have : 0 ≤ J*l^3*(1-3*(x.1*(1-x.1))) := mul_nonneg (by positivity) (by linarith)
              change 0 ≤ (1+x.2^2) + (2*K + J*l^3*(1-3*(x.1*(1-x.1))))
              positivity
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left hs J0.le
            linarith

/-! ### The tree is finite -/

theorem cut_deeper (t : ℝ) (d : ℕ) : ∀ g, cutSet (early t) d g ⊆ cutSet (early t) (d+1) g := by
  classical
  induction d with
  | zero => intro g; exact Finset.empty_subset _
  | succ d ih =>
    intro g
    rw [cutSet, cutSet]
    by_cases h : t < g []
    · rw [ite_eq_left (show early t d g from h), ite_eq_left (show early t (d+1) g from h)]
      exact Finset.insert_subset_insert _ (Finset.union_subset_union (Finset.image_subset_image (ih _))
        (Finset.image_subset_image (ih _)))
    · rw [ite_eq_right (show ¬early t d g from h)]; exact Finset.empty_subset _

theorem weight_sum (t : ℝ) (d : ℕ) : ∀ (V : Tree ℝ) (l : ℝ) (Z : Field),
    weight 1 t d V l Z = ENNReal.ofReal (∑ v ∈ cutSet (early t) d (view V l Z), (1+Z v^2)) := by
  induction d with
  | zero => intro V l Z; simp [weight, cutSet]
  | succ d ih =>
    intro V l Z
    rw [weight, cut_sum]
    by_cases h : Cut t l (V [], Z [])
    · have pos (s : Finset (List Bool)) (f : List Bool → ℝ) : 0 ≤ ∑ v ∈ s, (1+f v^2) :=
        Finset.sum_nonneg fun v _ => by positivity
      rw [ite_eq_left h, ite_eq_left (show early t d (view V l Z) from h), ih, ih,
        ← ENNReal.ofReal_add (by positivity) (pos _ _), ← ENNReal.ofReal_add
          (add_nonneg (by positivity) (pos _ _)) (pos _ _), add_assoc]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬early t d (view V l Z) from h), ENNReal.ofReal_zero]

theorem weight_mono (V : Tree ℝ) (l : ℝ) (Z : Field) : Monotone fun d => weight 1 t d V l Z :=
  monotone_nat_of_le_succ fun d => by
    rw [weight_sum, weight_sum]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg (cut_deeper t d _)
      fun v _ _ => by positivity)

/-- The sum over the whole tree. -/
def whole (t : ℝ) (q : Tree ℝ × Field) (l : ℝ) : ℝ≥0∞ := ⨆ d, weight 1 t d q.1 l q.2

theorem whole_mean (hb : ∀ d l, 0 < l → meanWeight 1 t d l ≤ ENNReal.ofReal (K + J*l^3)) (hl : 0 < l) :
    ∫⁻ q, whole t q l ∂base ≤ ENNReal.ofReal (K+J*l^3) := by
  unfold whole
  rw [lintegral_iSup (fun d => weight_meas 1 t d measurable_fst measurable_const measurable_snd)
    fun i j hij q => weight_mono q.1 l q.2 hij]
  exact iSup_le fun d => hb d l hl

theorem whole_ae (h0 : 0 ≤ t) (h : chance t 0 < 1/2) (hl : 0 < l) : ∀ᵐ q ∂base, whole t q l < ∞ := by
  obtain ⟨K, J, _, _, hb⟩ := weight_bounded h0 h
  exact ae_lt_top (Measurable.iSup fun d => weight_meas 1 t d measurable_fst measurable_const measurable_snd)
    ((whole_mean hb hl).trans_lt ENNReal.ofReal_lt_top).ne

/-- A tree with a finite sum has finitely many cuts. -/
theorem tree_finite {q : Tree ℝ × Field} (h : whole t q l < ∞) :
    ∃ m, ∀ d ≥ m, cutSet (early t) d (view q.1 l q.2) = cutSet (early t) m (view q.1 l q.2) := by
  set A := fun d => cutSet (early t) d (view q.1 l q.2)
  have hA : Monotone A := monotone_nat_of_le_succ fun d => cut_deeper t d _
  have card (d) : ((A d).card : ℝ) ≤ (whole t q l).toReal := by
    have h1 : weight 1 t d q.1 l q.2 ≤ whole t q l := le_iSup (fun d => weight 1 t d q.1 l q.2) d
    rw [weight_sum] at h1
    refine le_trans ?_ ((ENNReal.ofReal_le_iff_le_toReal h.ne).mp h1)
    rw [← nsmul_one, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ => by nlinarith [sq_nonneg (q.2 v)]
  have fin : (range fun d => (A d).card).Finite := by
    refine (Set.finite_Iic ⌈(whole t q l).toReal⌉₊).subset ?_
    rintro _ ⟨d, rfl⟩
    exact_mod_cast (card d).trans (Nat.le_ceil _)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := fin.exists_maximal ⟨_, ⟨0, rfl⟩⟩
  refine ⟨m, fun d hd => (Finset.eq_of_subset_of_card_le (hA hd) ?_).symm⟩
  rcases le_total (A d).card (A m).card with h' | h'
  · exact h'
  · exact hm ⟨d, rfl⟩ h'

/-- The cost at every depth is at most the bias of one bin plus the sum over the tree. -/
theorem excess_whole {q : Tree ℝ × Field} (hq : In q.1) (hl : 0 ≤ l) (h : whole t q l < ∞) (d : ℕ) :
    excess (early t) d q.1 l q.2 ≤ l^3/12 + (whole t q l).toReal := by
  have h1 : weight 1 t d q.1 l q.2 ≤ whole t q l := le_iSup (fun d => weight 1 t d q.1 l q.2) d
  rw [weight_sum] at h1
  have h2 := (ENNReal.ofReal_le_iff_le_toReal h.ne).mp h1
  rw [excess_sum _ d q.2 hq hl]
  have : ∑ v ∈ cutSet (early t) d (view q.1 l q.2), (q.2 v^2 - bent v q.1 l^2) ≤
      ∑ v ∈ cutSet (early t) d (view q.1 l q.2), (1+q.2 v^2) :=
    Finset.sum_le_sum fun v _ => by nlinarith [sq_nonneg (bent v q.1 l)]
  linarith

/-- The cost of the whole tree, without the noise of the interval. -/
def limit (t : ℝ) (q : Tree ℝ × Field) (l : ℝ) : ℝ := limUnder atTop fun d => excess (early t) d q.1 l q.2

theorem excess_settles {q : Tree ℝ × Field} (hq : In q.1) (hl : 0 ≤ l) (h : whole t q l < ∞) :
    ∃ m, ∀ d ≥ m, excess (early t) d q.1 l q.2 = excess (early t) m q.1 l q.2 := by
  obtain ⟨m, hm⟩ := tree_finite h
  exact ⟨m, fun d hd => by rw [excess_sum _ d q.2 hq hl, excess_sum _ m q.2 hq hl, hm d hd]⟩

theorem excess_tendsto {q : Tree ℝ × Field} (hq : In q.1) (hl : 0 ≤ l) (h : whole t q l < ∞) :
    Tendsto (fun d => excess (early t) d q.1 l q.2) atTop (𝓝 (limit t q l)) := by
  obtain ⟨m, hm⟩ := excess_settles hq hl h
  refine tendsto_nhds_limUnder ⟨excess (early t) m q.1 l q.2, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop m] with d hd using (hm d hd).symm

/-- The mean cost at depth d converges to the mean cost of the whole tree. -/
theorem mean_tendsto (h0 : 0 ≤ t) (h : chance t 0 < 1/2) (hl : 0 < l) :
    Tendsto (fun d => mean (early t) d l) atTop (𝓝 (∫ q, limit t q l ∂base)) ∧
      Integrable (fun q => limit t q l) base := by
  obtain ⟨K, J, _, _, hb⟩ := weight_bounded h0 h
  have wm : Measurable fun q => whole t q l :=
    Measurable.iSup fun d => weight_meas 1 t d measurable_fst measurable_const measurable_snd
  have ib : Integrable (fun q => l^3/12 + (whole t q l).toReal) base :=
    (integrable_const _).add (integrable_toReal_of_lintegral_ne_top wm.aemeasurable
      ((whole_mean hb hl).trans_lt ENNReal.ofReal_lt_top).ne)
  have em (d) : Measurable fun q : Tree ℝ × Field => excess (early t) d q.1 l q.2 :=
    excess_meas (early_meas t) d measurable_fst measurable_const measurable_snd
  have bd (d) : ∀ᵐ q ∂base, ‖excess (early t) d q.1 l q.2‖ ≤ l^3/12 + (whole t q l).toReal := by
    filter_upwards [base_in, whole_ae h0 h hl] with q hq hw
    rw [Real.norm_of_nonneg (excess_bound _ d q.2 hq hl.le).1]
    exact excess_whole hq hl.le hw d
  have li : ∀ᵐ q ∂base, Tendsto (fun d => excess (early t) d q.1 l q.2) atTop (𝓝 (limit t q l)) := by
    filter_upwards [base_in, whole_ae h0 h hl] with q hq hw using excess_tendsto hq hl.le hw
  refine ⟨tendsto_integral_of_dominated_convergence _ (fun d => (em d).aestronglyMeasurable) ib bd li, ?_⟩
  refine ib.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun d => (em d).aestronglyMeasurable) li) ?_
  filter_upwards [li, ae_all_iff.mpr bd] with q h1 h2
  exact le_of_tendsto h1.norm (Eventually.of_forall h2)

end OracleCount.RandomCuts
