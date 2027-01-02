import SplineRule.OneStep
import SplineRule.Distance

/-! # The mean of the noise of a fit

The observations are independent with density `f` on [0,1], see `sampling`.

* `point_le`: a polynomial of degree below `s` has p(x)² ≤ s²/(r-l) ∫ p² at each x in [l,r]. The constant is the
  best one, by the polynomial `W'` in `start_le`.
* `pieces_le`: so separate pieces v of order `s` on `K` equal cells have v(x)² ≤ s²K ∫ v².
* `noise_mean`: if v(x)² ≤ B ∫ v² for all v in a space, the squared noise of the fit has mean at most B/n. -/

open MeasureTheory ProbabilityTheory Set Polynomial Filter
open scoped Nat Finset
noncomputable section
namespace SplineRule
variable {n s K : ℕ} {X : Fin n → ℝ} {f : Fun} {V : Submodule ℝ Fun} {B : ℝ}

/-! ## The size of a polynomial at a point -/

/-- The size at the end of an interval. -/
theorem start_le (m : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    p.eval 0 ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * ∫ x in (0:ℝ)..1, p.eval x ^ 2 := by
  set w : ℝ[X] := Polynomial.X ^ m * (1 - Polynomial.X) ^ (m + 1)
  set W := derivative^[m] w
  set M : ℝ := m + 1
  have hM : 0 < M := by positivity
  have hf : (0:ℝ) < m ! := by positivity
  have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hw : w.natDegree ≤ 2 * m + 1 := by
    refine natDegree_mul_le.trans ?_
    have h1 := natDegree_pow_le_of_le (m + 1) h1X
    have h2 : (Polynomial.X ^ m : ℝ[X]).natDegree = m := natDegree_X_pow m
    omega
  have hv0 (i : ℕ) (hi : i < m) : (derivative^[i] w).eval 0 = 0 := by
    have h1 := pow_sub_dvd_iterate_derivative_of_pow_dvd i (Dvd.intro _ rfl : Polynomial.X ^ m ∣ w)
    have h2 : (Polynomial.X - C (0:ℝ)) ∣ derivative^[i] w := by
      simpa using (dvd_pow_self (Polynomial.X : ℝ[X]) (by omega)).trans h1
    exact dvd_iff_isRoot.mp h2
  have hv1 (i : ℕ) (hi : i < m + 1) : (derivative^[i] w).eval 1 = 0 := by
    have h1 := pow_sub_dvd_iterate_derivative_of_pow_dvd i
      (Dvd.intro_left _ rfl : (1 - Polynomial.X) ^ (m + 1) ∣ w)
    obtain ⟨c, hc⟩ := (dvd_pow_self (1 - Polynomial.X : ℝ[X]) (by omega : m + 1 - i ≠ 0)).trans h1
    rw [hc]; simp
  have hW0 : W.eval 0 = m ! := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self]
    have : w.coeff m = 1 := by
      have := coeff_X_pow_mul ((1 - Polynomial.X : ℝ[X]) ^ (m + 1)) m 0
      rw [zero_add] at this
      rw [this, coeff_zero_eq_eval_zero]; simp
    simp [this]
  have hW1 : W.derivative.eval 0 = -((m ! : ℝ) * M ^ 2) := by
    rw [← Function.iterate_succ_apply' derivative, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self]
    have : w.coeff (m + 1) = -M := by
      have h1 := coeff_X_pow_mul ((1 - Polynomial.X : ℝ[X]) ^ (m + 1)) m 1
      rw [add_comm 1 m] at h1
      have h2 := coeff_derivative ((1 - Polynomial.X : ℝ[X]) ^ (m + 1)) 0
      rw [coeff_zero_eq_eval_zero, derivative_pow] at h2
      rw [h1]; simp at h2; rw [← h2]; simp only [M]; ring
    rw [this, Nat.factorial_succ]; simp only [nsmul_eq_mul, M]; push_cast; ring
  have hWd : W.derivative.natDegree ≤ m := by
    rw [← Function.iterate_succ_apply' derivative]
    have := natDegree_iterate_derivative w (m + 1)
    rw [Nat.succ_eq_add_one]; omega
  -- the derivative of W gives back the value at 0
  have hrep (r : ℝ[X]) (hr : r.natDegree ≤ m) :
      ∫ x in (0:ℝ)..1, r.eval x * W.derivative.eval x = -(m ! * r.eval 0) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (fun x _ => r.hasDerivAt x) (fun x _ => W.hasDerivAt x)
      (r.derivative.continuous.intervalIntegrable _ _) (W.derivative.continuous.intervalIntegrable _ _)
    have h2 := integral_parts (l := 0) (r := 1) w m hv0 (fun i hi => hv1 i (hi.trans (Nat.lt_succ_self m)))
      r.derivative
    rw [← Function.iterate_succ_apply, iterate_derivative_eq_zero (Nat.lt_succ_of_le hr)] at h2
    rw [h1, h2, hv1 m (Nat.lt_succ_self m), hW0]
    simp; ring
  have h1 := hrep p hp
  have h2 := hrep W.derivative hWd
  rw [hW1] at h2
  set t := p.eval 0 / (m ! * M ^ 2)
  have h3 : 0 ≤ ∫ x in (0:ℝ)..1, (p.eval x + t * W.derivative.eval x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have h4 : ∫ x in (0:ℝ)..1, (p.eval x + t * W.derivative.eval x) ^ 2 =
      (∫ x in (0:ℝ)..1, p.eval x ^ 2) + 2 * t * -(m ! * p.eval 0) + t ^ 2 * -(m ! * -(m ! * M ^ 2)) := by
    rw [← h1, ← h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add, ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun x _ => by ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h5 : 2 * t * -(m ! * p.eval 0) + t ^ 2 * -(m ! * -(m ! * M ^ 2)) = -(p.eval 0 ^ 2 / M ^ 2) := by
    simp only [t]; field_simp; ring
  have h6 : p.eval 0 ^ 2 / M ^ 2 ≤ ∫ x in (0:ℝ)..1, p.eval x ^ 2 := by linarith
  rw [div_le_iff₀ (by positivity)] at h6
  push_cast; linarith

/-- **The size at a point** of a polynomial of degree below `s`. Apply `start_le` to the left and to the right. -/
theorem point_le (hs : 1 ≤ s) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ s) {l r x : ℝ} (hx : x ∈ Icc l r) :
    (r - l) * p.eval x ^ 2 ≤ (s:ℝ) ^ 2 * ∫ y in l..r, p.eval y ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hpm : p.natDegree ≤ m := by
    rcases eq_or_ne p 0 with rfl | h0
    · simp
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hp))
  have key (u : ℝ) : p.eval x ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * ∫ t in (0:ℝ)..1, p.eval (x + u * t) ^ 2 := by
    have h1 := start_le m (p := p.comp (C x + C u * Polynomial.X)) (by
      refine natDegree_comp_le.trans ((Nat.mul_le_mul hpm (?_ : _ ≤ 1)).trans (by simp))
      compute_degree)
    simpa [eval_comp] using h1
  have sub (u : ℝ) : u * ∫ t in (0:ℝ)..1, p.eval (x + u * t) ^ 2 = ∫ y in x..x + u, p.eval y ^ 2 := by
    have := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1) (f := fun y => p.eval y ^ 2) u x
    simpa using this
  have h1 := mul_le_mul_of_nonneg_left (key (r - x)) (sub_nonneg.mpr hx.2)
  have h2 := mul_le_mul_of_nonneg_left (key (l - x)) (sub_nonneg.mpr hx.1)
  have h3 := sub (r - x)
  have h4 := sub (l - x)
  rw [add_sub_cancel] at h3 h4
  rw [intervalIntegral.integral_symm l x] at h4
  have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := l) (b := x) (c := r)
    (f := fun y => p.eval y ^ 2) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← h5, mul_add, ← h3]
  have h6 : ∫ y in l..x, p.eval y ^ 2 = (x - l) * ∫ t in (0:ℝ)..1, p.eval (x + (l - x) * t) ^ 2 := by
    linarith
  rw [h6]; linarith

/-- **Separate pieces on `K` equal cells** are at most s√K times as large at a point as in the mean. -/
theorem pieces_le (hs : 1 ≤ s) (hK : 0 < K) {v : Fun} (hv : v ∈ pieces s (equalCuts K)) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) : v x ^ 2 ≤ (s:ℝ) ^ 2 * K * pair v v := by
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hsq := pieces_square hv
  obtain ⟨p, hp, hv⟩ := hv
  set j := ⌊x * K⌋₊
  have h0 : 0 ≤ x * K := mul_nonneg hx.1 hK0.le
  have hj : j < K := (Nat.floor_lt h0).mpr (by nlinarith [hx.2])
  have hcell : x ∈ Ico ((j:ℝ) / K) ((j + 1 : ℕ) / K) := by
    rw [mem_Ico, div_le_iff₀ hK0, lt_div_iff₀ hK0]
    exact ⟨Nat.floor_le h0, by push_cast; exact Nat.lt_floor_add_one _⟩
  have hlr : (j:ℝ) / K ≤ (j + 1 : ℕ) / K := hcell.1.trans hcell.2.le
  have h1 := point_le hs (hp j) (Ico_subset_Icc_self hcell)
  have h2 : ∫ y in (j:ℝ) / K..(j + 1 : ℕ) / K, (p j).eval y ^ 2 ≤ pair v v := by
    have h3 := square_part hsq (l := (j:ℝ) / K) (r := (j + 1 : ℕ) / K) (by positivity) hlr
      (div_le_one_of_le₀ (by exact_mod_cast hj) hK0.le)
    simp only [pair, ← sq]
    refine le_trans (le_of_eq ?_) h3
    refine intervalIntegral.integral_congr_Ioo_of_le hlr fun y hy => ?_
    rw [hv y, count_equal hj ⟨hy.1.le, hy.2⟩]
  have h3 : ((j + 1 : ℕ) : ℝ) / K - j / K = 1 / K := by push_cast; ring
  rw [h3, ← count_equal hj hcell] at h1
  rw [← count_equal hj hcell] at h2
  rw [← hv x] at h1
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [one_div, inv_mul_le_iff₀ hK0] at h4
  linarith

/-! ## An orthonormal basis -/

theorem pair_sum_left {ι : Type*} (S : Finset ι) (c : ι → ℝ) {ψ : ι → Fun} (hψ : ∀ i, Square (ψ i)) {w : Fun}
    (hw : Square w) : pair (∑ i ∈ S, c i • ψ i) w = ∑ i ∈ S, c i * pair (ψ i) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pair]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add_left ((hψ a).const_smul _)
      (memLp_finsetSum' S fun i _ => (hψ i).const_smul _) hw, ih, pair_smul_left]

theorem exists_basis (hV : FitSpace V) : ∃ (N : ℕ) (ψ : Fin N → Fun), (∀ i, ψ i ∈ V) ∧
    (∀ i j, pair (ψ i) (ψ j) = if i = j then 1 else 0) ∧ ∀ v ∈ V, pair v v = ∑ i, pair v (ψ i) ^ 2 := by
  have := hV.finite
  let T : V →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Icc (0:ℝ) 1)) :=
    { toFun := fun v => (hV.square v v.2).toLp v
      map_add' := fun u v => MemLp.toLp_add _ _
      map_smul' := fun c v => MemLp.toLp_const_smul _ _ }
  let b := stdOrthonormalBasis ℝ (LinearMap.range T)
  have hb (i) : ∃ v : V, T v = b i := (b i).2
  choose ψ hψ using hb
  have hT (u v : V) : inner ℝ (T u) (T v) = pair u v :=
    inner_toLp (hV.square _ u.2) (hV.square _ v.2)
  refine ⟨_, fun i => ψ i, fun i => (ψ i).2, fun i j => ?_, fun v hv => ?_⟩
  · rw [← hT, hψ, hψ, ← Submodule.coe_inner, b.inner_eq_ite]
  · have h1 := b.sum_sq_inner_left ⟨T ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩
    rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner, hT ⟨v, hv⟩] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_inner, ← hψ, hT ⟨v, hv⟩]

theorem basis_le (hB : 0 ≤ B) {N : ℕ} {ψ : Fin N → Fun} (hψ : ∀ i, ψ i ∈ V) (hs : ∀ i, Square (ψ i))
    (ho : ∀ i j, pair (ψ i) (ψ j) = if i = j then 1 else 0) {x : ℝ}
    (hx : ∀ v ∈ V, v x ^ 2 ≤ B * pair v v) : ∑ i, ψ i x ^ 2 ≤ B := by
  set S := ∑ i, ψ i x ^ 2
  have h0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := hx (∑ i, ψ i x • ψ i) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hψ i))
  have h2 : pair (∑ i, ψ i x • ψ i) (∑ i, ψ i x • ψ i) = S := by
    rw [pair_sum_left _ _ hs (memLp_finsetSum' _ fun i _ => (hs i).const_smul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pair_comm, pair_sum_left _ _ hs (hs i)]
    simp [ho, sq]
  have h3 : (∑ i, ψ i x • ψ i) x = S := by simp [S, sq]
  rw [h2, h3] at h1
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact hB
  · nlinarith

/-! ## Samples -/

/-- `f` is a probability density on [0,1]. Its values elsewhere do not matter. -/
structure Density (f : Fun) : Prop where
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1

/-- The law of one observation. -/
def law (f : Fun) : Measure ℝ := (volume.restrict (Icc 0 1)).withDensity fun x => ENNReal.ofReal (f x)

/-- The law of `n` independent observations with density `f` on [0,1]. -/
def sampling (f : Fun) (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => law f

theorem law_prob (hd : Density f) (hf : Square f) : IsProbabilityMeasure (law f) := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable one_le_two)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hd.nonneg)), unit_eq,
    ← intervalIntegral.integral_of_le zero_le_one, hd.mass, ENNReal.ofReal_one]

theorem sampling_prob (hd : Density f) (hf : Square f) (n : ℕ) : IsProbabilityMeasure (sampling f n) := by
  have := law_prob hd hf
  rw [sampling]; infer_instance

theorem law_ae (f : Fun) : ∀ᵐ x ∂law f, x ∈ Ico (0:ℝ) 1 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h1 : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), x ≠ 1 := ae_restrict_of_ae (Measure.ae_ne volume 1)
  filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with x h1 h2 using ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩

theorem sampling_ae (hd : Density f) (hf : Square f) : ∀ᵐ X ∂sampling f n, ∀ i, X i ∈ Ico (0:ℝ) 1 := by
  have := law_prob hd hf
  exact ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ => law f) i).quasiMeasurePreserving.ae (law_ae f)

theorem law_integral (hd : Density f) (hf : Square f) (v : Fun) : ∫ x, v x ∂law f = pair f v := by
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), pair, intervalIntegral.integral_of_le zero_le_one, ← unit_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [ENNReal.toReal_ofReal (hd.nonneg x hx), smul_eq_mul]

/-- The mean of `v` over the sample is off by a mean square of at most E v²/n. -/
theorem rest_sq (hd : Density f) (hf : Square f) (hn : 0 < n) {v : Fun} (hv : MemLp v 2 (law f)) :
    Integrable (fun X => rest X f v ^ 2) (sampling f n) ∧
      ∫ X, rest X f v ^ 2 ∂sampling f n ≤ (∫ x, v x ^ 2 ∂law f) / n := by
  have := law_prob hd hf
  have hp := sampling_prob hd hf n
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hi (i : Fin n) : MemLp (fun X : Fin n → ℝ => v (X i)) 2 (sampling f n) :=
    hv.comp_measurePreserving (measurePreserving_eval (fun _ => law f) i)
  set S : (Fin n → ℝ) → ℝ := ∑ i, fun X => v (X i)
  have hS : MemLp S 2 (sampling f n) := memLp_finsetSum' _ fun i _ => hi i
  have hmean : ∫ X, S X ∂sampling f n = n * pair f v := by
    have h1 (i : Fin n) : ∫ X, v (X i) ∂sampling f n = pair f v := by
      rw [← law_integral hd hf, sampling]
      exact integral_comp_eval (μ := fun _ : Fin n => law f) (i := i) hv.aestronglyMeasurable
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hi i).integrable one_le_two]
    simp [h1]
  have hr (X : Fin n → ℝ) : rest X f v ^ 2 = (S X - ∫ X, S X ∂sampling f n) ^ 2 / n ^ 2 := by
    rw [hmean, rest, mean]; simp only [S, Finset.sum_apply]; field_simp
  have hvar : ∫ X, (S X - ∫ X, S X ∂sampling f n) ^ 2 ∂sampling f n ≤ n * ∫ x, v x ^ 2 ∂law f := by
    rw [← variance_eq_integral hS.aestronglyMeasurable.aemeasurable, sampling,
      variance_sum_pi (X := fun _ => v) fun _ => hv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
    exact variance_le_expectation_sq hv.aestronglyMeasurable
  simp only [hr]
  refine ⟨((hS.sub (memLp_const _)).integrable_sq).div_const _, ?_⟩
  rw [integral_div, div_le_div_iff₀ (by positivity) hn0]
  nlinarith

/-- **The mean of the squared noise** is at most B/n, if v(x)² ≤ B ∫ v² for all v in the space and x in [0,1). -/
theorem noise_mean (hd : Density f) (hf : Square f) (hn : 0 < n) (hV : FitSpace V) (hB : 0 ≤ B)
    (hx : ∀ v ∈ V, ∀ x ∈ Ico (0:ℝ) 1, v x ^ 2 ≤ B * pair v v) :
    Integrable (fun X => pair (noise V X f) (noise V X f)) (sampling f n) ∧
      ∫ X, pair (noise V X f) (noise V X f) ∂sampling f n ≤ B / n := by
  have := law_prob hd hf
  obtain ⟨N, ψ, hψ, ho, hp⟩ := exists_basis hV
  have hs (i) : Square (ψ i) := hV.square _ (hψ i)
  have hm (i) : MemLp (ψ i) 2 (law f) := by
    refine MemLp.of_bound ((hs i).aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)) (√B) ?_
    filter_upwards [law_ae f] with x hx1
    have h1 := hx _ (hψ i) x hx1
    rw [ho i i, ite_eq_left rfl, mul_one] at h1
    exact Real.abs_le_sqrt h1
  have he : (fun X : Fin n → ℝ => pair (noise V X f) (noise V X f)) =ᵐ[sampling f n]
      fun X => ∑ i, rest X f (ψ i) ^ 2 := by
    filter_upwards [sampling_ae hd hf] with X hX
    have h1 := noise_represents hV hX hf
    rw [hp _ h1.mem]
    exact Finset.sum_congr rfl fun i _ => by rw [h1.eq _ (hψ i)]
  refine ⟨(integrable_congr he).mpr (integrable_finsetSum _ fun i _ => (rest_sq hd hf hn (hm i)).1), ?_⟩
  rw [integral_congr_ae he, integral_finsetSum _ fun i _ => (rest_sq hd hf hn (hm i)).1]
  refine (Finset.sum_le_sum fun i _ => (rest_sq hd hf hn (hm i)).2).trans ?_
  rw [← Finset.sum_div, ← integral_finsetSum _ fun i _ => (hm i).integrable_sq]
  gcongr
  have h1 : ∫ x, ∑ i, ψ i x ^ 2 ∂law f ≤ ∫ _, B ∂law f := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hm i).integrable_sq) (integrable_const _) ?_
    filter_upwards [law_ae f] with x hx1 using basis_le hB hψ hs ho fun v hv => hx v hv x hx1
  simpa using h1

end SplineRule
