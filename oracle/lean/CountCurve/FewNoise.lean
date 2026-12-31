import CountCurve.Meet

/-! # The loss of a fit with few bins, for the density 1/2 + x -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {k m n : ℕ} {f : ℝ → ℝ}

/-- Bounds for the cells whose fourth powers have a small sum. -/
theorem cells_four {f g : ℝ → ℝ} (h : Dens f g) :
    ∃ D : ℝ, 0 < D ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ (n : ℕ), 2 ≤ n → ∀ m : ℕ, 0 < m → 1/(m:ℝ) ≤ w₀ →
      (m:ℝ) ≤ n → ∃ Q : (Fin n → ℝ) → ℝ, Integrable Q (iidLaw (densLaw f) n) ∧
        ∫ X, Q X ∂iidLaw (densLaw f) n ≤ D/(m*n^2) ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∃ M, CellBound f X m (1/m) M ∧
          ∑ j ∈ Finset.range m, M j^4 = Q X := by
  have := h.prob
  obtain ⟨M, hM, hmax⟩ := window_pairs
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  let S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_two
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  refine ⟨M*(S+1)^2, by positivity, 1/(2*S), by positivity, ?_⟩
  intro n hn m hm hw₀ hmn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set r := 1/(m:ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hmr : m*r = 1 := by rw [hr]; field_simp
  have key : ∀ j : Fin m, ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧
      Integrable K (iidLaw (densLaw f) n) ∧ (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M*(S+1)^2*r^2/n^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a b, (j:ℝ)*r ≤ a → a ≤ b → b ≤ ((j:ℝ)+1)*r →
        massErr f X a b ^ 4 ≤ K X := by
    intro j
    have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    have p0 : 0 ≤ (j:ℝ)*r := by positivity
    have pq : (j:ℝ)*r ≤ ((j:ℝ)+1)*r := by nlinarith
    have q1 : ((j:ℝ)+1)*r ≤ 1 := (mul_le_mul_of_nonneg_right hj' hr0.le).trans_eq hmr
    have hv : prim f (((j:ℝ)+1)*r) - prim f (j*r) ≤ S*r :=
      (dens_mass_le h p0 pq q1).trans (le_of_eq (by simp only [S]; ring))
    have hsmall : prim f (((j:ℝ)+1)*r) - prim f (j*r) ≤ 1/2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 2*S)).mp hw₀]
    obtain ⟨V, hVm, hv₀, hi, hmean, hbound⟩ := hmax f g h n hn _ _ p0 pq q1 hsmall
    have hmass : 0 ≤ prim f (((j:ℝ)+1)*r) - prim f (j*r) := sub_nonneg.mpr (h.mono pq)
    have n4 : (0:ℝ) < (n:ℝ)^4 := pow_pos hn' 4
    have n2 : (0:ℝ) < (n:ℝ)^2 := pow_pos hn' 2
    refine ⟨fun X => V X/n^4, fun X => div_nonneg (hv₀ X) n4.le, hi.div_const _, ?_, ?_⟩
    · rw [integral_div, div_le_div_iff₀ n4 n2]
      have h1 : n*(prim f (((j:ℝ)+1)*r) - prim f (j*r)) + 1 ≤ (S+1)*(n*r) := by
        have : 1 ≤ n*r := by rw [hr, mul_one_div, le_div_iff₀ hm']; linarith
        nlinarith [mul_le_mul_of_nonneg_left hv hn'.le]
      have h2 := pow_le_pow_left₀ (add_nonneg (mul_nonneg hn'.le hmass) zero_le_one) h1 2
      have h3 := hmean.trans (mul_le_mul_of_nonneg_left h2 hM₀.le)
      calc _ ≤ M*((S+1)*(n*r))^2*n^2 := mul_le_mul_of_nonneg_right h3 n2.le
        _ = _ := by ring
    · filter_upwards [hbound] with X hX a b h1 h2 h3
      rw [le_div_iff₀ n4]
      calc _ = (n*massErr f X a b)^4 := by ring
        _ ≤ _ := hX a b h1 h2 h3
  choose K hK0 hKi hKe hKb using key
  refine ⟨fun X => ∑ j, K j X, integrable_finsetSum _ fun j _ => hKi j, ?_, ?_⟩
  · rw [integral_finsetSum _ fun j _ => hKi j]
    refine (Finset.sum_le_sum fun j _ => hKe j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr]
    field_simp
  · filter_upwards [ae_all_iff.mpr hKb] with X hX
    refine ⟨fun j => if hj : j < m then √√(K ⟨j, hj⟩ X) else 0, fun j hj a b h1 h2 h3 => ?_, ?_⟩
    · dsimp only
      rw [dite_eq_left hj]
      refine Real.abs_le_sqrt (Real.le_sqrt_of_sq_le ?_)
      have := hX ⟨j, hj⟩ a b h1 h2 h3
      rwa [← pow_mul]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.is_lt, dite_true, Fin.eta]
      rw [show (√√(K j X))^4 = ((√√(K j X))^2)^2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (hK0 j X)]

/-- The loss of one height on one bin. -/
theorem lin_bin (g l r : ℝ) : ∫ x in l..r, (g - (1/2+x))^2 =
    (r-l)^3/12 + (r-l)*(g - (1/2+(l+r)/2))^2 := by
  have h : ∀ x ∈ uIcc l r, HasDerivAt (fun x => -(g-(1/2+x))^3/3) ((g-(1/2+x))^2) x := fun x _ => by
    have := ((((hasDerivAt_id' x).const_add (1/2)).const_sub g).pow 3).neg.div_const 3
    refine this.congr_deriv ?_
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The density of the example. -/
abbrev lin : ℝ → ℝ := fun x => 1/2 + x

theorem lin_h1 : H1Density lin := linear_density.1.h1

theorem lin_prim (x : ℝ) : prim lin x = x/2 + x^2/2 := by
  unfold prim lin
  rw [intervalIntegral.integral_add (by simp) (by simp)]
  simp; ring

/-- The centred sum of f is minus the integral of the error of the distribution function. -/
theorem center_lin (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ a, X a ∈ Ico (0:ℝ) 1) :
    center lin X = -∫ t in (0:ℝ)..1, massErr lin X 0 t := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h1 : ∀ a, ∫ t in (0:ℝ)..1, (if X a < t then (1:ℝ) else 0) = 1 - X a := fun a => by
    have e : (fun t => if X a < t then (1:ℝ) else 0) = (Ioi (X a)).indicator fun _ => 1 := by
      ext t; simp [indicator]
    rw [intervalIntegral.integral_of_le zero_le_one, e, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      max_eq_right (hX a).1, setIntegral_const, Real.volume_real_Ioc_of_le (hX a).2.le]
    simp
  have hi : ∀ a, IntervalIntegrable (fun t => if X a < t then (1:ℝ) else 0) volume 0 1 := fun a => by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ (ae_of_all _ fun t => ?_)
    · exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable
    · dsimp only; split_ifs <;> simp
  have e1 : ∫ t in (0:ℝ)..1, massErr lin X 0 t =
      ∫ t in (0:ℝ)..1, ((∑ a, if X a < t then (1:ℝ) else 0)/n - (t/2 + t^2/2)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold massErr sampleMass
    simp only [(hX _).1, true_and, lin_prim]
    ring
  have hs : IntervalIntegrable (fun t => (∑ a, if X a < t then (1:ℝ) else 0)/n) volume 0 1 := by
    have := (IntervalIntegrable.sum Finset.univ fun a _ => hi a).div_const (n:ℝ)
    refine this.congr fun t _ => ?_
    simp
  rw [e1, intervalIntegral.integral_sub hs
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum fun a _ => hi a]
  simp only [h1]
  have e2 : ∀ x ∈ Icc (0:ℝ) 1, ext lin x = 1/2 + x := fun x hx => ext_eq hx
  unfold center
  rw [Finset.sum_congr rfl fun a _ => e2 (X a) ⟨(hX a).1, (hX a).2.le⟩]
  have e3 : ∫ x in (0:ℝ)..1, ext lin x^2 = 13/12 := by
    have : ∫ x in (0:ℝ)..1, ext lin x^2 = ∫ x in (0:ℝ)..1, (0 - (1/2+x))^2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [e2 x hx]; ring
    rw [this, lin_bin]; norm_num
  have e4 : ∫ t in (0:ℝ)..1, (t/2 + t^2/2) = 5/12 := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
      intervalIntegral.integral_div]
    simp; norm_num
  rw [e3, e4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end OracleCount.CountCurve
