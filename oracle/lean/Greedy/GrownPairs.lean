import Greedy.GrownNoise
import SharpRisk.Errors
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Short bins with four observations

Two different observations at distance d contribute d^(-3/4), which has a finite mean. If a bin of
length L holds four observations, two disjoint pairs of them give L^(-3/2) at most. So the inverse
length of the shortest bin with four observations has a finite moment of order 3/2, of size n^4.
This controls the loss on rare events when only a least count is imposed.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {n : ℕ} {f g : ℝ → ℝ}

/-- The sum over four different observations. -/
def pairs (Y : Fin n → ℝ) : ℝ := ∑ e : Fin 4 ↪ Fin n,
  |Y (e 0) - Y (e 1)|^(-(3/4):ℝ) * |Y (e 2) - Y (e 3)|^(-(3/4):ℝ)

theorem pairs_nonneg (Y : Fin n → ℝ) : 0 ≤ pairs Y :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem abs_int : ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (|t|^(-(3/4):ℝ)) < ∞ := by
  have h1 : IntervalIntegrable (fun t : ℝ => |t|^(-(3/4):ℝ)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(3/4)) (by norm_num)).congr ?_
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    simp only [abs_of_pos ht.1]
  have h2 : IntervalIntegrable (fun t : ℝ => |t|^(-(3/4):ℝ)) volume (-1) 0 := by
    have := ((IntervalIntegrable.iff_comp_neg (by simp)).mp h1).symm
    simpa using this
  have h3 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp (h2.trans h1)
  exact h3.lintegral_lt_top

theorem shift_int {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal (|x - y|^(-(3/4):ℝ)) ≤
      ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (|t|^(-(3/4):ℝ)) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_left_eq_self (fun t => (Icc (-1:ℝ) 1).indicator
      (fun t => ENNReal.ofReal (|t|^(-(3/4):ℝ))) t) x]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem hy, indicator_of_mem]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · rw [indicator_of_notMem hy]; simp

/-- The mean of |x-y|^(-3/4) for two independent observations is finite. -/
theorem pair_int (hf : Dens f g) :
    ∫⁻ z, ENNReal.ofReal (|z.1 - z.2|^(-(3/4):ℝ)) ∂(densLaw f).prod (densLaw f) < ∞ := by
  have := hf.prob
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (|z.1 - z.2|^(-(3/4):ℝ)) := by fun_prop
  rw [lintegral_prod _ hm.aemeasurable]
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  set I := ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (|t|^(-(3/4):ℝ))
  have h1 : ∀ᵐ x ∂densLaw f, ∫⁻ y, ENNReal.ofReal (|x - y|^(-(3/4):ℝ)) ∂densLaw f ≤
      ENNReal.ofReal S * I := by
    have hx : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hx] with x hx
    have hm' : Measurable fun y : ℝ => ENNReal.ofReal (|x - y|^(-(3/4):ℝ)) := by fun_prop
    rw [densLaw, lintegral_withDensity_eq_lintegral_mul _ hf.cont.measurable.ennreal_ofReal hm']
    refine le_trans ?_ (mul_le_mul_right (shift_int ⟨hx.1.le, hx.2⟩) _)
    rw [← lintegral_const_mul _ hm']
    refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (SharpRisk.dens_sup hf ⟨hy.1.le, hy.2⟩)) _
  refine (lintegral_mono_ae h1).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top abs_int

/-- The mean of the sum over four observations is of order n^4 at most. -/
theorem pairs_mean (hf : Dens f g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    Integrable (pairs (n := n)) (iidLaw (densLaw f) n) ∧
      ∫ Y, pairs Y ∂iidLaw (densLaw f) n ≤ C * (n:ℝ)^4 := by
  have := hf.prob
  let φ : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (|z.1 - z.2|^(-(3/4):ℝ))
  have hφ : Measurable φ := by unfold φ; fun_prop
  set J := ∫⁻ z, φ z ∂(densLaw f).prod (densLaw f)
  have hJ : J < ∞ := pair_int hf
  refine ⟨(J*J).toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  set P := iidLaw (densLaw f) n
  have hI : iIndepFun (fun (i : Fin n) (Y : Fin n → ℝ) => Y i) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hmp (i : Fin n) : MeasurePreserving (Function.eval i) P (densLaw f) :=
    measurePreserving_eval (fun _ : Fin n => densLaw f) i
  have one (i j : Fin n) (hij : i ≠ j) : ∫⁻ Y, φ (Y i, Y j) ∂P = J := by
    have hmap := (hI.indepFun hij).map_prod_eq_prod_map_map
      (hmp i).measurable.aemeasurable (hmp j).measurable.aemeasurable
    have e1 : P.map (fun Y => Y i) = densLaw f := (hmp i).map_eq
    have e2 : P.map (fun Y => Y j) = densLaw f := (hmp j).map_eq
    rw [e1, e2] at hmap
    rw [show J = ∫⁻ z, φ z ∂P.map (fun Y => (Y i, Y j)) by rw [hmap],
      lintegral_map hφ (by fun_prop)]
  have four (e : Fin 4 ↪ Fin n) : ∫⁻ Y, φ (Y (e 0), Y (e 1)) * φ (Y (e 2), Y (e 3)) ∂P = J * J := by
    have hne {a b : Fin 4} (h : a ≠ b) : e a ≠ e b := fun h' => h (e.injective h')
    have hi := (hI.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i) (e 0) (e 1) (e 2) (e 3)
      (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))).comp hφ hφ
    have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hφ.comp (by fun_prop)) (hφ.comp (by fun_prop)) hi
    exact h.trans (congrArg₂ (· * ·) (one _ _ (hne (by decide))) (one _ _ (hne (by decide))))
  have hm : Measurable (pairs (n := n)) := by unfold pairs; fun_prop
  have h1 : ∫⁻ Y, ENNReal.ofReal (pairs Y) ∂P ≤ (n:ℝ≥0∞)^4 * (J*J) := by
    have e (Y : Fin n → ℝ) : ENNReal.ofReal (pairs Y) =
        ∑ e : Fin 4 ↪ Fin n, φ (Y (e 0), Y (e 1)) * φ (Y (e 2), Y (e 3)) := by
      rw [pairs, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      exact Finset.sum_congr rfl fun e _ => ENNReal.ofReal_mul (by positivity)
    simp_rw [e]
    rw [lintegral_finsetSum _ fun e _ => by fun_prop]
    simp_rw [four]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    simp only [Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow n 4
  have hfin : (n:ℝ≥0∞)^4 * (J*J) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hJ.ne hJ.ne)
  have hi : Integrable (pairs (n := n)) P :=
    ⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall pairs_nonneg)]
      exact h1.trans_lt hfin.lt_top⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall pairs_nonneg)
    hm.aestronglyMeasurable]
  refine (ENNReal.toReal_mono hfin h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, mul_comm]

/-- A bin with four observations is not much shorter than `pairs` allows. -/
theorem short_bin {Y : Fin n → ℝ} (hY : Function.Injective Y) {l r : Cut (List.ofFn Y)}
    (h : l.x < r.x) (h4 : l.k + 4 ≤ r.k) : (r.x - l.x)^(-(3/2):ℝ) ≤ pairs Y := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => l.x ≤ Y i ∧ Y i ≤ r.x
  have hS : 4 ≤ S.card := by
    have h1 := countP_ofFn Y (fun y => y ≤ r.x)
    have h2 := countP_ofFn Y (fun y => y < l.x)
    have h3 : ((S.card : ℕ):ℝ) = (∑ i, if Y i ≤ r.x then (1:ℝ) else 0) -
        ∑ i, if Y i < l.x then (1:ℝ) else 0 := by
      rw [Finset.card_filter, ← Finset.sum_sub_distrib]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases a : Y i < l.x
      · simp [a, a.le.trans h.le, not_le.mpr a]
      · by_cases b : Y i ≤ r.x <;> simp [a, b, not_lt.mp a]
    rw [← h1, ← h2] at h3
    have a1 : (r.k:ℝ) ≤ _ := Nat.cast_le.mpr r.above
    have a2 : _ ≤ (l.k:ℝ) := Nat.cast_le.mpr l.below
    have a3 : (l.k:ℝ) + 4 ≤ r.k := by exact_mod_cast h4
    have : (4:ℝ) ≤ (S.card:ℕ) := by rw [h3]; linarith
    exact_mod_cast this
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let e' : Fin 4 ↪ Fin n := e.trans (Function.Embedding.subtype _)
  have hw := sub_pos.mpr h
  have key (a b : Fin 4) (hab : a ≠ b) :
      (r.x - l.x)^(-(3/4):ℝ) ≤ |Y (e' a) - Y (e' b)|^(-(3/4):ℝ) := by
    have ha := (Finset.mem_filter.mp (e a).2).2
    have hb := (Finset.mem_filter.mp (e b).2).2
    refine Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr fun h' =>
      hab (e'.injective (hY h')))) ?_ (by norm_num)
    change |Y (e a) - Y (e b)| ≤ _
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  calc (r.x - l.x)^(-(3/2):ℝ) = (r.x - l.x)^(-(3/4):ℝ) * (r.x - l.x)^(-(3/4):ℝ) := by
        rw [← Real.rpow_add hw]; norm_num
    _ ≤ |Y (e' 0) - Y (e' 1)|^(-(3/4):ℝ) * |Y (e' 2) - Y (e' 3)|^(-(3/4):ℝ) :=
        mul_le_mul (key 0 1 (by decide)) (key 2 3 (by decide)) (by positivity) (by positivity)
    _ ≤ pairs Y := Finset.single_le_sum (f := fun e : Fin 4 ↪ Fin n =>
        |Y (e 0) - Y (e 1)|^(-(3/4):ℝ) * |Y (e 2) - Y (e 3)|^(-(3/4):ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ e')

/-- The form used below: 1/L is at most δ times `pairs`, plus 1/δ^2. -/
theorem short_bin_inv {Y : Fin n → ℝ} (hY : Function.Injective Y) {l r : Cut (List.ofFn Y)}
    (h : l.x < r.x) (h4 : l.k + 4 ≤ r.k) {δ : ℝ} (hδ : 0 < δ) :
    1/(r.x - l.x) ≤ δ * pairs Y + 1/δ^2 := by
  have hw := sub_pos.mpr h
  have h1 := short_bin hY h h4
  obtain ⟨a, ha, e⟩ : ∃ a : ℝ, 0 < a ∧ a^2 = 1/(r.x - l.x) :=
    ⟨√(1/(r.x - l.x)), by positivity, Real.sq_sqrt (by positivity)⟩
  have h2 : (r.x - l.x)^(-(3/2):ℝ) = a^3 := by
    have : r.x - l.x = (a^2)⁻¹ := by rw [e]; simp
    rw [this, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a 3]
    norm_num
  rw [h2] at h1
  rw [← e]
  have h3 := mul_le_mul_of_nonneg_left h1 hδ.le
  rcases le_total (δ*a) 1 with h | h
  · have : a^2 ≤ 1/δ^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [mul_pos hδ ha]
    nlinarith [mul_nonneg hδ.le (pairs_nonneg Y)]
  · have : a^2 ≤ δ * a^3 := by nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
    have : 0 ≤ 1/δ^2 := by positivity
    linarith

end GrownTree
