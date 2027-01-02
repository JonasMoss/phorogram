import SplineRule.Lower

/-! # Equal knots have the rate

For a density `f` in H^s, equal knots reach the order n^(-2s/(2s+1)), with separate pieces and with smooth splines.
Together with Lower.lean this gives the exact order of the oracle's mean loss.

* `exists_spline`: on 2sK equal cells, every spline space has a member `v` with ∫ (f-v)² ≤ C K^(-2s) ∫ (f^(s))².
* `equal_upper`: so the fit there has mean loss at most C n^(-2s/(2s+1)), for a suitable `K`.
* `separate_order`, `smooth_order`: the oracle's mean loss and that of the best fixed knots have this exact order.

The spline `v`. By Taylor's formula `f` is a polynomial plus ± ∫ ramp (t-y) f^(s)(t) dt. In each of `K` blocks replace
the measure f^(s)(t) dt by point masses at `s` of the cuts, with the same moments of order 0, ..., s-1. This changes
the integral only if `y` is in the block, since elsewhere the ramp is a polynomial of degree below `s` in `t`. -/

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Finset Topology ENNReal Nat
noncomputable section
namespace SplineRule
variable {n s K : ℕ} {f : Fun} {V : Submodule ℝ Fun} {𝒱 : Set (Submodule ℝ Fun)}

/-! ## Point masses with the right moments -/

/-- The cut with number 2i+1 in a block that starts at `β`. -/
def node (β δ : ℝ) (i : ℕ) : ℝ := β + (2 * i + 1) * δ

theorem node_inj {β δ : ℝ} (hδ : 0 < δ) : Function.Injective (node β δ) := fun i k h => by
  have h1 := mul_right_cancel₀ hδ.ne' (add_left_cancel h)
  have h2 : (i:ℝ) = k := by linarith
  exact_mod_cast h2

theorem node_mem {β δ : ℝ} (hδ : 0 < δ) {i : ℕ} (hi : i < s) : node β δ i ∈ Ioo β (β + 2 * s * δ) := by
  have : (i:ℝ) + 1 ≤ s := by exact_mod_cast hi
  constructor
  · simp only [node]; have : 0 < (2 * (i:ℝ) + 1) * δ := by positivity
    linarith
  · simp only [node]; nlinarith

/-- The mass at the cut with number `i`. -/
def mass (s : ℕ) (β δ : ℝ) (D : Fun) (i : ℕ) : ℝ :=
  ∫ t in β..β + 2 * s * δ, (Lagrange.basis (Finset.range s) (node β δ) i).eval t * D t

/-- What changes in one block if the measure D dt is replaced by the point masses. -/
def change (s : ℕ) (β δ : ℝ) (D : Fun) (y : ℝ) : ℝ :=
  (∫ t in β..β + 2 * s * δ, ramp (s - 1) (t - y) * D t) -
    ∑ i ∈ Finset.range s, mass s β δ D i * ramp (s - 1) (node β δ i - y)

/-- The polynomial in `t` that interpolates the ramp at the cuts. -/
def interp (s : ℕ) (β δ y : ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.range s) (node β δ) fun i => ramp (s - 1) (node β δ i - y)

theorem ramp_mul_int {D : Fun} {a b y : ℝ} (m : ℕ) (hD : IntervalIntegrable D volume a b) :
    IntervalIntegrable (fun t => ramp m (t - y) * D t) volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun t => |t - y| ^ m * |D t|) (hD.abs.continuousOn_mul
    (by fun_prop : Continuous fun t : ℝ => |t - y| ^ m).continuousOn)
    ?_ (.of_forall fun t => ?_)
  · exact ((ramp_measurable m).comp (by fun_prop)).aestronglyMeasurable.mul hD.aestronglyMeasurable_uIoc
  · simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_abs]
    gcongr
    simp only [ramp]
    split_ifs with h
    · rw [abs_div, abs_pow, Nat.abs_cast]
      exact div_le_self (by positivity) (by exact_mod_cast m.factorial_pos)
    · rw [abs_zero]; positivity

theorem change_eq {D : Fun} {β δ : ℝ} (hD : IntervalIntegrable D volume β (β + 2 * s * δ)) (y : ℝ) :
    change s β δ D y = ∫ t in β..β + 2 * s * δ, (ramp (s - 1) (t - y) - (interp s β δ y).eval t) * D t := by
  have h1 (t : ℝ) : (ramp (s - 1) (t - y) - (interp s β δ y).eval t) * D t = ramp (s - 1) (t - y) * D t -
      ∑ i ∈ Finset.range s, ((Lagrange.basis (Finset.range s) (node β δ) i).eval t * D t) *
        ramp (s - 1) (node β δ i - y) := by
    rw [sub_mul, interp, Lagrange.interpolate_apply, eval_finsetSum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C]; ring
  have h2 (i : ℕ) : IntervalIntegrable (fun t => ((Lagrange.basis (Finset.range s) (node β δ) i).eval t * D t) *
      ramp (s - 1) (node β δ i - y)) volume β (β + 2 * s * δ) :=
    (hD.continuousOn_mul (Polynomial.continuous _).continuousOn).mul_const _
  have h3 : IntervalIntegrable (fun t => ∑ i ∈ Finset.range s, ((Lagrange.basis (Finset.range s) (node β δ) i).eval t *
      D t) * ramp (s - 1) (node β δ i - y)) volume β (β + 2 * s * δ) := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.range s) fun i _ => h2 i
  simp_rw [h1]
  rw [intervalIntegral.integral_sub (ramp_mul_int _ hD) h3,
    intervalIntegral.integral_finsetSum fun i _ => h2 i]
  simp only [intervalIntegral.integral_mul_const]
  rfl

/-- To the left of the block nothing changes. -/
theorem change_left (hs : 1 ≤ s) {D : Fun} {β δ y : ℝ} (hδ : 0 < δ)
    (hD : IntervalIntegrable D volume β (β + 2 * s * δ)) (hy : y ≤ β) : change s β δ D y = 0 := by
  have h1 : C ((((s - 1)! : ℕ) : ℝ)⁻¹) * (Polynomial.X - C y) ^ (s - 1) = interp s β δ y := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (node_inj hδ).injOn ?_ fun i hi => ?_
    · rw [Finset.card_range]
      rw [degree_C_mul (by positivity)]
      refine (degree_pow_le _ _).trans_lt ?_
      rw [degree_X_sub_C, nsmul_one]
      exact_mod_cast Nat.sub_lt hs one_pos
    · have := (node_mem hδ (Finset.mem_range.mp hi) (β := β)).1
      rw [ramp, ite_eq_left (by linarith)]; simp; ring
  rw [change_eq hD, ← h1]
  have hb : β ≤ β + 2 * s * δ := le_add_of_nonneg_right (by positivity)
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hb fun t ht => ?_,
    intervalIntegral.integral_zero]
  rw [ramp, ite_eq_left (by linarith [ht.1])]; simp; left; ring

/-- To the right of the block nothing changes. -/
theorem change_right {D : Fun} {β δ y : ℝ} (hδ : 0 < δ) (hy : β + 2 * s * δ ≤ y) : change s β δ D y = 0 := by
  have hb : β ≤ β + 2 * s * δ := le_add_of_nonneg_right (by positivity)
  rw [change, intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hb fun t ht => by
      rw [ramp, ite_eq_right (by linarith [ht.2]), zero_mul],
    intervalIntegral.integral_zero, Finset.sum_eq_zero fun i hi => ?_, sub_zero]
  have := (node_mem hδ (Finset.mem_range.mp hi) (β := β)).2
  rw [ramp, ite_eq_right (by linarith), mul_zero]

/-- The constant of the approximation, before squaring. -/
def massConst (s : ℕ) : ℝ := 1 + s * (2 * s) ^ s

/-- In the block the change is small. -/
theorem change_le {D : Fun} {β δ y : ℝ} (hδ : 0 < δ)
    (hD : IntervalIntegrable D volume β (β + 2 * s * δ)) (hy : y ∈ Icc β (β + 2 * s * δ)) :
    |change s β δ D y| ≤ massConst s * (2 * s * δ) ^ (s - 1) * ∫ t in β..β + 2 * s * δ, |D t| := by
  have hb : β ≤ β + 2 * s * δ := hy.1.trans hy.2
  have hr {t : ℝ} (ht : t ∈ Icc β (β + 2 * s * δ)) : |ramp (s - 1) (t - y)| ≤ (2 * s * δ) ^ (s - 1) := by
    simp only [ramp]
    split_ifs with h
    · rw [abs_of_nonneg (by positivity)]
      refine (div_le_self (by positivity) (by exact_mod_cast (s - 1).factorial_pos)).trans ?_
      gcongr; linarith [ht.2, hy.1]
    · rw [abs_zero]; positivity
  have hinj : Set.InjOn (node β δ) (Finset.range s : Finset ℕ) := (node_inj hδ).injOn
  have hp {t : ℝ} (ht : t ∈ Icc β (β + 2 * s * δ)) :
      |(interp s β δ y).eval t| ≤ s * (2 * s) ^ s * (2 * s * δ) ^ (s - 1) := by
    refine poly_small (z := node β δ) (mem_degreeLT.mpr ?_) hδ (fun i _ => ?_) (fun i hi => ?_) ht
    · simpa [interp] using Lagrange.degree_interpolate_lt (fun i => ramp (s - 1) (node β δ i - y)) hinj
    · simp only [node]; constructor <;> nlinarith
    · rw [interp, Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.mpr hi)]
      exact hr (Ioo_subset_Icc_self (node_mem hδ hi))
  rw [change_eq hD, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hb (.of_forall fun t ht => ?_) (hD.abs.const_mul _)
  have ht' : t ∈ Icc β (β + 2 * s * δ) := Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_mul]
  gcongr
  refine (abs_sub _ _).trans ((add_le_add (hr ht') (hp ht')).trans (le_of_eq ?_))
  rw [massConst]; ring

/-! ## The spline -/

/-- **Approximation by splines with equal knots.** -/
theorem exists_spline (hs : 1 ≤ s) (hK : 0 < K) (hf : Hs s f) (hV : IsSplineSpace s (equalCuts (2 * s * K)) V) :
    ∃ v ∈ V, loss f v ≤ massConst s ^ 2 * (1 / (K:ℝ)) ^ (2 * s) * ∫ x in (0:ℝ)..1, iteratedDeriv s f x ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hm0 : (0:ℝ) < (m + 1 : ℕ) := by positivity
  set D : Fun := iteratedDeriv (m + 1) f
  have hd : Square D := hf.square
  set δ : ℝ := 1 / (2 * (m + 1 : ℕ) * K)
  have hδ : 0 < δ := by positivity
  have hL : 2 * (m + 1 : ℕ) * δ = 1 / K := by simp only [δ]; field_simp
  let c : ℕ → ℝ := fun j => j / K
  have hc (j : ℕ) : c j + 2 * (m + 1 : ℕ) * δ = c (j + 1) := by rw [hL]; simp only [c]; push_cast; ring
  have hmem {j : ℕ} (hj : j ≤ K) : c j ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hK0.le⟩
  have hsub {j : ℕ} (hj : j < K) : uIcc (c j) (c (j + 1)) ⊆ uIcc 0 1 :=
    uIcc_subset_uIcc (by rw [uIcc_of_le zero_le_one]; exact hmem hj.le)
      (by rw [uIcc_of_le zero_le_one]; exact hmem hj)
  have hmono : Monotone c := fun i j h => by simp only [c]; gcongr
  have h0 : c 0 = 0 := by simp [c]
  have h1 : c K = 1 := by simp [c, hK0.ne']
  have hDj {j : ℕ} (hj : j < K) : IntervalIntegrable D volume (c j) (c j + 2 * (m + 1 : ℕ) * δ) := by
    rw [hc]; exact hd.int.mono_set (hsub hj)
  obtain ⟨p, hp, hT⟩ := exists_taylor hf (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)
  let v : Fun := (fun x => p.eval x) + (-1:ℝ) ^ (m + 1) • ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range (m + 1),
    mass (m + 1) (c j) δ D i • fun y => ramp (m + 1 - 1) (node (c j) δ i - y)
  have hv : v ∈ V := by
    refine add_mem (hV.poly p hp) (V.smul_mem _ (sum_mem fun j hj => sum_mem fun i hi => V.smul_mem _ (hV.ramp _ ?_)))
    have hj := Finset.mem_range.mp hj
    have hi := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨2 * (m + 1) * j + (2 * i + 1), Finset.mem_Ioo.mpr ⟨by omega, ?_⟩, ?_⟩
    · calc 2 * (m + 1) * j + (2 * i + 1) < 2 * (m + 1) * j + 2 * (m + 1) := by omega
        _ = 2 * (m + 1) * (j + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hj
    · simp only [node, c, δ]; push_cast; field_simp
  have hvs := hV.fitSpace.square _ hv
  have hfs := hf.continuousOn.square
  -- the error is the sum of the changes
  have herr {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
      f y - v y = (-1) ^ (m + 1) * ∑ j ∈ Finset.range K, change (m + 1) (c j) δ D y := by
    have e1 : ∫ t in y..1, (t - y) ^ m / m ! * D t =
        ∑ j ∈ Finset.range K, ∫ t in c j..c (j + 1), ramp m (t - y) * D t := by
      have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ramp m (t - y) * D t)
        (a := c) (n := K) fun j hj => ramp_mul_int m (hd.int.mono_set (hsub hj))
      rw [← ramp_right m hd hy, this, h0, h1]
    rw [hT y hy, e1]
    simp only [v, change, hc, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Nat.add_sub_cancel,
      Finset.sum_sub_distrib]
    ring
  have hcell {j : ℕ} (hj : j < K) {y : ℝ} (hy : y ∈ Ioo (c j) (c (j + 1))) :
      |f y - v y| ≤ massConst (m + 1) * (1 / K) ^ m * ∫ t in c j..c (j + 1), |D t| := by
    rw [herr ⟨(hmem hj.le).1.trans hy.1.le, hy.2.le.trans (hmem hj).2⟩, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) fun i hi hij => ?_]
    · have := change_le hδ (hDj hj) (y := y) ⟨hy.1.le, by rw [hc]; exact hy.2.le⟩
      rwa [hc, hL, Nat.add_sub_cancel] at this
    · rcases lt_or_gt_of_ne hij with h | h
      · exact change_right hδ (by rw [hc]; exact (hmono h).trans hy.1.le)
      · exact change_left hs hδ (hDj (Finset.mem_range.mp hi)) (hy.2.le.trans (hmono h))
  refine ⟨v, hv, ?_⟩
  have hi2 : IntervalIntegrable (fun x => D x ^ 2) volume 0 1 := by simpa only [← sq] using Square.mul hd hd
  have hi1 : IntervalIntegrable (fun x => (v x - f x) ^ 2) volume 0 1 := by
    simpa only [← sq, Pi.sub_apply] using Square.mul (hvs.sub hfs) (hvs.sub hfs)
  have cell {j : ℕ} (hj : j < K) : ∫ x in c j..c (j + 1), (v x - f x) ^ 2 ≤
      massConst (m + 1) ^ 2 * (1 / (K:ℝ)) ^ (2 * (m + 1)) * ∫ x in c j..c (j + 1), D x ^ 2 := by
    have hw : c (j + 1) - c j = 1 / K := by rw [← hc, hL]; ring
    have hab : c j < c (j + 1) := by have : (0:ℝ) < 1 / K := by positivity
                                     linarith
    have hCS := sq_integral_abs_le hab (hd.int.mono_set (hsub hj)).abs (hi2.mono_set (hsub hj))
    rw [hw] at hCS
    calc _ ≤ ∫ x in c j..c (j + 1), (massConst (m + 1) * (1 / K) ^ m) ^ 2 *
          ((1 / K) * ∫ x in c j..c (j + 1), D x ^ 2) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le (hi1.mono_set (hsub hj))
            intervalIntegrable_const fun x hx => ?_
          rw [← neg_sq, neg_sub, ← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) (hcell hj hx) 2).trans ?_
          rw [mul_pow]; gcongr
      _ = _ := by rw [intervalIntegral.integral_const, hw, smul_eq_mul]; ring
  have e1 := intervalIntegral.sum_integral_adjacent_intervals (a := c) (n := K) fun j hj => hi1.mono_set (hsub hj)
  have e2 := intervalIntegral.sum_integral_adjacent_intervals (a := c) (n := K) fun j hj => hi2.mono_set (hsub hj)
  rw [h0, h1] at e1 e2
  rw [loss, ← e1, ← e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => cell (Finset.mem_range.mp hj)

/-! ## The mean loss -/

/-- The loss of a fit is at most the loss of any member of the space plus the squared noise. -/
theorem fit_loss_le (hV : FitSpace V) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f) {v : Fun}
    (hv : v ∈ V) : loss f (fit V X) ≤ loss f v + pair (noise V X f) (noise V X f) := by
  have h1 := loss_proj hV hf (isFit_fit hV hX).mem
  have h2 := loss_proj hV hf hv
  have h3 := loss_nonneg (proj V f) v
  rw [h1, loss_pair (proj V f)]
  change _ + pair (noise V X f) (noise V X f) ≤ _
  linarith

/-- **Equal knots, for fixed n and K.** -/
theorem equal_mean (hs : 1 ≤ s) (hK : 0 < K) (hn : 0 < n) (hd : Density f) (hf : Hs s f)
    (hV : IsSplineSpace s (equalCuts (2 * s * K)) V) (hVZ : V ≤ pieces s (equalCuts (2 * s * K))) :
    ∫⁻ X, ENNReal.ofReal (loss f (fit V X)) ∂sampling f n ≤ ENNReal.ofReal
      (massConst s ^ 2 * (1 / (K:ℝ)) ^ (2 * s) * (∫ x in (0:ℝ)..1, iteratedDeriv s f x ^ 2) + 2 * s ^ 3 * K / n) := by
  have hfs := hf.continuousOn.square
  have := sampling_prob hd hfs n
  obtain ⟨v, hv, h1⟩ := exists_spline hs hK hf hV
  obtain ⟨h2, h3⟩ := noise_mean hd hfs hn hV.fitSpace (B := (s:ℝ) ^ 2 * (2 * s * K : ℕ)) (by positivity)
    fun v hv x hx => pieces_le hs (by positivity) (hVZ hv) hx
  have hA (X : Fin n → ℝ) : 0 ≤ pair (noise V X f) (noise V X f) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => mul_self_nonneg _
  have h4 : Integrable (fun X => loss f v + pair (noise V X f) (noise V X f)) (sampling f n) :=
    (integrable_const _).add h2
  calc _ ≤ ∫⁻ X, ENNReal.ofReal (loss f v + pair (noise V X f) (noise V X f)) ∂sampling f n :=
        lintegral_mono_ae ((sampling_ae hd hfs).mono fun X hX =>
          ENNReal.ofReal_le_ofReal (fit_loss_le hV.fitSpace hX hfs hv))
    _ = ENNReal.ofReal (∫ X, loss f v + pair (noise V X f) (noise V X f) ∂sampling f n) :=
        (ofReal_integral_eq_lintegral_ofReal h4 (.of_forall fun X => add_nonneg (loss_nonneg _ _) (hA X))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const _) h2, integral_const, probReal_univ, one_smul]
        refine add_le_add h1 (h3.trans (le_of_eq ?_))
        push_cast; ring

/-- **Equal knots have the rate.** For a density in H^s there are a constant `C` and numbers `K n` such that every
spline space for the knots j/(2sK), separate or smooth, has mean loss at most C n^(-2s/(2s+1)). -/
theorem equal_upper (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f) :
    ∃ C > 0, ∃ K : ℕ → ℕ, ∀ n, 0 < n → 0 < K n ∧ ∀ V, IsSplineSpace s (equalCuts (2 * s * K n)) V →
      V ≤ pieces s (equalCuts (2 * s * K n)) → ∫⁻ X, ENNReal.ofReal (loss f (fit V X)) ∂sampling f n ≤
        ENNReal.ofReal (C * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) := by
  set J := ∫ x in (0:ℝ)..1, iteratedDeriv s f x ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  let N : ℕ → ℝ := fun n => (n:ℝ) ^ (((2 * s + 1 : ℕ) : ℝ)⁻¹)
  refine ⟨massConst s ^ 2 * J + 4 * s ^ 3, by positivity, fun n => ⌈N n⌉₊, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hN1 : 1 ≤ N n := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hN0 : 0 < N n := zero_lt_one.trans_le hN1
  have hK : 0 < ⌈N n⌉₊ := Nat.ceil_pos.mpr hN0
  refine ⟨hK, fun V hV hVZ => (equal_mean hs hK hn hd hf hV hVZ).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  set k : ℝ := (⌈N n⌉₊ : ℝ)
  have hk1 : N n ≤ k := Nat.le_ceil _
  have hk2 : k ≤ 2 * N n := by have := Nat.ceil_lt_add_one hN0.le; simp only [k]; linarith
  have e1 : (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ) = (1 / N n) ^ (2 * s) := by
    rw [one_div, inv_pow, Real.rpow_neg hn0.le]
    simp only [N]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 2; push_cast; ring
  have e2 : N n ^ (2 * s) * N n = n := by
    rw [← pow_succ]; exact Real.rpow_inv_natCast_pow hn0.le (by omega)
  have e3 : N n / n = (1 / N n) ^ (2 * s) := by
    rw [one_div, inv_pow, ← e2]; field_simp
  rw [e1, add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ massConst s ^ 2 * (1 / N n) ^ (2 * s) * J := by gcongr
      _ = _ := by ring
  · calc _ ≤ 2 * (s:ℝ) ^ 3 * (2 * N n) / n := by gcongr
      _ = 4 * s ^ 3 * (N n / n) := by ring
      _ = _ := by rw [e3]

/-! ## The exact order -/

/-- **The order of the oracle.** The mean loss of the oracle, and that of the best knots fixed before the data, both
have the exact order n^(-2s/(2s+1)). The class must have, for each `K`, a space with `2sK` equal cells. -/
theorem oracle_order (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x)
    (hV : ∀ V ∈ 𝒱, ∃ Z, IsSplineSpace s Z V ∧ V ≤ pieces s Z)
    (hE : ∀ M, ∃ V ∈ 𝒱, IsSplineSpace s (equalCuts M) V ∧ V ≤ pieces s (equalCuts M)) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) ≤
        ∫⁻ X, ENNReal.ofReal (best 𝒱 f X) ∂sampling f n ∧
      ∫⁻ X, ENNReal.ofReal (best 𝒱 f X) ∂sampling f n ≤
        ⨅ V ∈ 𝒱, ∫⁻ X, ENNReal.ofReal (loss f (fit V X)) ∂sampling f n ∧
      ⨅ V ∈ 𝒱, ∫⁻ X, ENNReal.ofReal (loss f (fit V X)) ∂sampling f n ≤
        ENNReal.ofReal (C * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) := by
  obtain ⟨c, hc, h1⟩ := oracle_lower hs hd hf hp (let ⟨V, h, _⟩ := hE 0; ⟨V, h⟩) hV
  obtain ⟨C, hC, K, h2⟩ := equal_upper hs hd hf
  refine ⟨c, hc, C, hC, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n h3 hn
  refine ⟨h3, le_iInf₂ fun V hV => lintegral_mono fun X => ENNReal.ofReal_le_ofReal (best_le hV), ?_⟩
  obtain ⟨V, hV, h4, h5⟩ := hE (2 * s * K n)
  exact (iInf₂_le V hV).trans ((h2 n hn).2 V h4 h5)

theorem equalCuts_mem (M : ℕ) : ∀ z ∈ equalCuts M, z ∈ Ioo (0:ℝ) 1 := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hj
  have h3 : (0:ℝ) < j := by exact_mod_cast h1
  have h4 : (j:ℝ) < M := by exact_mod_cast h2
  exact ⟨div_pos h3 (h3.trans h4), (div_lt_one (h3.trans h4)).mpr h4⟩

/-- **Separate pieces.** From left to right: the rate, the oracle, the best fixed knots, the rate. -/
theorem separate_order (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) ≤
        ∫⁻ X, ENNReal.ofReal (best (separateSpaces s) f X) ∂sampling f n ∧
      ∫⁻ X, ENNReal.ofReal (best (separateSpaces s) f X) ∂sampling f n ≤
        ⨅ V ∈ separateSpaces s, ∫⁻ X, ENNReal.ofReal (loss f (fit V X)) ∂sampling f n ∧
      ⨅ V ∈ separateSpaces s, ∫⁻ X, ENNReal.ofReal (loss f (fit V X)) ∂sampling f n ≤
        ENNReal.ofReal (C * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) :=
  oracle_order hs hd hf hp (fun _ ⟨Z, _, h⟩ => ⟨Z, h ▸ .pieces hs Z, h.le⟩)
    fun M => ⟨_, ⟨_, equalCuts_mem M, rfl⟩, .pieces hs _, le_rfl⟩

/-- **Smooth splines.** -/
theorem smooth_order (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f)
    (hp : ¬ ∃ p ∈ degreeLT ℝ s, ∀ x ∈ Icc (0:ℝ) 1, f x = p.eval x) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) ≤
        ∫⁻ X, ENNReal.ofReal (best (smoothSpaces s) f X) ∂sampling f n ∧
      ∫⁻ X, ENNReal.ofReal (best (smoothSpaces s) f X) ∂sampling f n ≤
        ⨅ V ∈ smoothSpaces s, ∫⁻ X, ENNReal.ofReal (loss f (fit V X)) ∂sampling f n ∧
      ⨅ V ∈ smoothSpaces s, ∫⁻ X, ENNReal.ofReal (loss f (fit V X)) ∂sampling f n ≤
        ENNReal.ofReal (C * (n:ℝ) ^ (-(2 * s / (2 * s + 1)) : ℝ)) :=
  oracle_order hs hd hf hp (fun _ ⟨Z, _, h⟩ => ⟨Z, h ▸ .smooth hs Z, h ▸ fun _ hv => hv.1⟩)
    fun M => ⟨_, ⟨_, equalCuts_mem M, rfl⟩, .smooth hs _, fun _ hv => hv.1⟩

end SplineRule
