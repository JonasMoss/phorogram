import Greedy.Candidates
import RegularSecond.Spline.Fourth

/-! # A cut that removes little bias often does not lower the loss

`tilt f a u c` is (c-u)(u-a) times the difference of the mean heights of f on the two sides of u, and
`emp X a u c` is the same for the sample. A cut at u lowers the loss only if the error of `emp` is
smaller than |tilt|. That error has the order n^(-1/2) with probability at least 1/64. -/

open MeasureTheory Set Filter OracleCount OracleCount.GeneralPilot
open scoped Topology ENNReal
noncomputable section
namespace GreedyCandidates
variable {n : ℕ} {f g : ℝ → ℝ} {a u c ρ m : ℝ}

/-- Mass of (a,u] times c-a, minus mass of (a,c] times u-a. It is zero if a cut at u removes no bias. -/
def tilt (f : ℝ → ℝ) (a u c : ℝ) : ℝ := (∫ x in a..u, f x)*(c-a) - (∫ x in a..c, f x)*(u-a)

/-- The same for the sample. -/
def emp (X : Fin n → ℝ) (a u c : ℝ) : ℝ := mass X a u*(c-a) - mass X a c*(u-a)

/-- A cut is useless if the noise is larger than the bias it removes. -/
theorem noise_useless (hf : ContinuousOn f (Icc a c)) (h1 : a < u) (h2 : u < c) (X : Fin n → ℝ)
    (h : |tilt f a u c| ≤ |emp X a u c - tilt f a u c|) : cell f X a c ≤ after f X a c u := by
  have c1 := hf.mono (Icc_subset_Icc le_rfl h2.le)
  have c2 := hf.mono (Icc_subset_Icc h1.le le_rfl)
  have hs := sq_le_sq.mpr h
  have p1 := sub_pos.mpr h1
  have p2 := sub_pos.mpr h2
  have p3 : 0 < c-a := by linarith
  rw [after, cell_eq X (h1.trans h2) hf, cell_eq X h1 c1, cell_eq X h2 c2]
  have e0 := mass_add X h1.le h2.le
  unfold tilt emp at hs
  rw [← e0] at hs ⊢
  rw [← uIcc_of_le h1.le] at c1
  rw [← uIcc_of_le h2.le] at c2
  have e1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) c1.intervalIntegrable c2.intervalIntegrable
  have e2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c1.pow 2).intervalIntegrable (c2.pow 2).intervalIntegrable
  simp only [Pi.pow_apply] at e2
  rw [← e1] at hs ⊢
  rw [← e2]
  generalize mass X a u = p at *
  generalize mass X u c = q at *
  generalize (∫ x in a..u, f x) = A at *
  generalize (∫ x in u..c, f x) = B at *
  have key : 0 ≤ (p*(c-u) - q*(u-a))*((p*(c-u) - q*(u-a)) - 2*(A*(c-u) - B*(u-a)))/((u-a)*(c-u)*(c-a)) := by
    refine div_nonneg ?_ (by positivity)
    nlinarith
  have e : (p*(c-u) - q*(u-a))*((p*(c-u) - q*(u-a)) - 2*(A*(c-u) - B*(u-a)))/((u-a)*(c-u)*(c-a)) =
      p^2/(u-a) - 2*(p/(u-a))*A + (q^2/(c-u) - 2*(q/(c-u))*B) - ((p+q)^2/(c-a) - 2*((p+q)/(c-a))*(A+B)) := by
    field_simp; ring
  linarith

/-- A centred bounded sum is often as large as its standard deviation. -/
theorem sum_large {P : Measure ℝ} [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hb : ∀ x, |φ x| ≤ 2) (h0 : ∫ x, φ x ∂P = 0) {v : ℝ} (hv : v = ∫ x, φ x^2 ∂P) (hn : 1 ≤ n*v) :
    1/64 ≤ (Measure.pi fun _ : Fin n => P).real {X | n*v/2 ≤ (∑ i, φ (X i))^2} := by
  set μ := Measure.pi fun _ : Fin n => P
  set N := n*v
  have N0 : 0 < N := by linarith
  let S : (Fin n → ℝ) → ℝ := fun X => ∑ i, φ (X i)
  have mS : Measurable S := by fun_prop
  have hA : MeasurableSet {X | N/2 ≤ S X^2} := measurableSet_le measurable_const (mS.pow_const 2)
  have sb (X) : |S X| ≤ n*2 := RegularSecond.Spline.sum_abs_le hb X
  have ib (k : ℕ) : Integrable (fun X => S X^k) μ := Integrable.of_bound (mS.pow_const k).aestronglyMeasurable
    ((n*2)^k) (ae_of_all _ fun X => by rw [norm_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (sb X) k)
  have two : ∫ X, S X^2 ∂μ = N := by rw [RegularSecond.Spline.sum_two hφ hb h0 n, ← hv]
  have i2 : Integrable (fun x => φ x^2) P := Integrable.of_bound (hφ.pow_const 2).aestronglyMeasurable
    (2^2) (ae_of_all _ fun x => by rw [norm_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have four : ∫ X, S X^4 ∂μ ≤ 16*N^2 := by
    refine (RegularSecond.Spline.sum_four hφ hb h0 n).trans ?_
    have h4 : ∫ x, φ x^4 ∂P ≤ 4*v := by
      rw [hv, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (i2.const_mul 4) (ae_of_all _ fun x => ?_)
      have := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      rw [sq_abs] at this
      change φ x^4 ≤ 4*φ x^2
      nlinarith [sq_nonneg (φ x)]
    rw [← hv]
    have : 3*(n:ℝ)*∫ x, φ x^4 ∂P ≤ 3*n*(4*v) := by gcongr
    have : N ≤ N^2 := by nlinarith
    simp only [N] at *
    nlinarith
  have ii : Integrable ({X | N/2 ≤ S X^2}.indicator fun _ => (1:ℝ)) μ := (integrable_const _).indicator hA
  have point : ∀ X, S X^2 ≤ N/2 + (S X^4/(64*N) + 16*N*{X | N/2 ≤ S X^2}.indicator (fun _ => (1:ℝ)) X) := by
    intro X
    by_cases h : N/2 ≤ S X^2
    · rw [indicator_of_mem (by exact h)]
      have : S X^2 = S X^4/(64*N) + 16*N - (S X^2 - 32*N)^2/(64*N) := by field_simp; ring
      have : 0 ≤ (S X^2 - 32*N)^2/(64*N) := by positivity
      linarith
    · rw [indicator_of_notMem (by exact h)]
      have : 0 ≤ S X^4/(64*N) := by positivity
      linarith
  have h1 := integral_mono (ib 2) ((integrable_const (N/2)).add (((ib 4).div_const (64*N)).add (ii.const_mul (16*N)))) point
  have h2 : ∫ X, (N/2 + (S X^4/(64*N) + 16*N*{X | N/2 ≤ S X^2}.indicator (fun _ => (1:ℝ)) X)) ∂μ =
      N/2 + ((∫ X, S X^4 ∂μ)/(64*N) + 16*N*μ.real {X | N/2 ≤ S X^2}) := by
    refine (integral_add (integrable_const _) (((ib 4).div_const _).add (ii.const_mul _))).trans ?_
    congr 1
    · simp
    · refine (integral_add ((ib 4).div_const _) (ii.const_mul _)).trans ?_
      rw [integral_div, integral_const_mul, integral_indicator hA]; simp
  have h3 : (∫ X, S X^4 ∂μ)/(64*N) ≤ N/4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : N ≤ N/2 + ((∫ X, S X^4 ∂μ)/(64*N) + 16*N*μ.real {X | N/2 ≤ S X^2}) := by
    exact two.symm.trans_le (h1.trans_eq h2)
  have h5 : N*1 ≤ N*(64*μ.real {X | N/2 ≤ S X^2}) := by linarith
  have := le_of_mul_le_mul_left h5 N0
  change 1/64 ≤ μ.real {X | N/2 ≤ S X^2}
  linarith

/-- The mean of a function under the density f. -/
theorem dens_mean (hf : Continuous f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h : ℝ → ℝ) :
    ∫ x, h x ∂densLaw f = ∫ x in (0:ℝ)..1, f x * h x := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    simp [ENNReal.toReal_ofReal (h0 x ⟨hx.1.le, hx.2⟩)]

theorem dens_prob (hf : Continuous f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1) :
    IsProbabilityMeasure (densLaw f) := ⟨by
  rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun x hx => h0 x ⟨hx.1.le, hx.2⟩)),
    ← intervalIntegral.integral_of_le zero_le_one, h1, ENNReal.ofReal_one]⟩

theorem dens_Ioc (hf : Continuous f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) (k : ℝ) :
    ∫ x, (Ioc a c).indicator (fun _ => k) x ∂densLaw f = (∫ x in a..c, f x)*k := by
  rw [dens_mean hf h0, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hac]
  have : (fun x => f x * (Ioc a c).indicator (fun _ => k) x) = (Ioc a c).indicator fun x => f x * k := by
    ext x; by_cases h : x ∈ Ioc a c <;> simp [h]
  rw [this, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hc), integral_mul_const]

/-- **The chance that a cut does not lower the loss.** -/
theorem useless_often (hf : Continuous f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hau : a+ρ ≤ u) (huc : u+ρ ≤ c) (hc : c ≤ 1) (hm : m ≤ ∫ x in a..c, f x)
    (hn : 2 ≤ n*(ρ^2*m)) (ht : tilt f a u c^2 ≤ ρ^2*m/(4*n)) :
    1/64 ≤ (sampleLaw f n).real {X | |tilt f a u c| ≤ |emp X a u c - tilt f a u c|} := by
  have := dens_prob hf h0 h1
  have n0 : (0:ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0:ℝ) ≤ n).eq_or_lt with h | h
    · rw [← h] at hn; linarith
    · exact h
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n0
  have m0 : 0 < ρ^2*m := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos n0.le (not_lt.mp h)
    linarith
  set T := tilt f a u c with hT
  let y : ℝ → ℝ := fun x => (Ioc a u).indicator (fun _ => c-u) x + (Ioc u c).indicator (fun _ => -(u-a)) x
  have hy : Measurable y := (measurable_const.indicator measurableSet_Ioc).add (measurable_const.indicator measurableSet_Ioc)
  have yb (x) : |y x| ≤ 1 := by
    rw [abs_le]
    by_cases h1 : x ∈ Ioc a u
    · have : x ∉ Ioc u c := fun h => by linarith [h1.2, h.1]
      simp only [y, indicator_of_mem h1, indicator_of_notMem this]; constructor <;> linarith
    · by_cases h2 : x ∈ Ioc u c
      · simp only [y, indicator_of_mem h2, indicator_of_notMem h1]; constructor <;> linarith
      · simp only [y, indicator_of_notMem h2, indicator_of_notMem h1]; constructor <;> linarith
  have ii (s t k : ℝ) : Integrable ((Ioc s t).indicator fun _ => k) (densLaw f) :=
    (integrable_const _).indicator measurableSet_Ioc
  have iy : Integrable y (densLaw f) := (ii _ _ _).add (ii _ _ _)
  have adj : (∫ x in a..u, f x) + ∫ x in u..c, f x = ∫ x in a..c, f x :=
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have ey : ∫ x, y x ∂densLaw f = T := by
    refine (integral_add (ii _ _ _) (ii _ _ _)).trans ?_
    rw [dens_Ioc hf h0 ha (by linarith) (by linarith), dens_Ioc hf h0 (by linarith) (by linarith) hc, hT, tilt, ← adj]
    ring
  have ey2 : ρ^2*m ≤ ∫ x, y x^2 ∂densLaw f := by
    have e : (fun x => y x^2) = fun x => (Ioc a u).indicator (fun _ => (c-u)^2) x +
        (Ioc u c).indicator (fun _ => (u-a)^2) x := by
      ext x
      by_cases h1 : x ∈ Ioc a u
      · have : x ∉ Ioc u c := fun h => by linarith [h1.2, h.1]
        simp [y, h1, this]
      · by_cases h2 : x ∈ Ioc u c <;> simp [y, h1, h2]
        ring
    have pos {s t : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ t) (h3 : t ≤ 1) : 0 ≤ ∫ x in s..t, f x :=
      intervalIntegral.integral_nonneg h2 fun x hx => h0 x ⟨h1.trans hx.1, hx.2.trans h3⟩
    rw [e]
    refine le_of_le_of_eq ?_ (integral_add (ii _ _ _) (ii _ _ _)).symm
    rw [dens_Ioc hf h0 ha (by linarith) (by linarith), dens_Ioc hf h0 (by linarith) (by linarith) hc]
    have q1 := pos ha (show a ≤ u by linarith) (by linarith)
    have q2 := pos (show 0 ≤ u by linarith) (show u ≤ c by linarith) hc
    have r1 : ρ^2 ≤ (c-u)^2 := pow_le_pow_left₀ hρ.le (by linarith) 2
    have r2 : ρ^2 ≤ (u-a)^2 := pow_le_pow_left₀ hρ.le (by linarith) 2
    calc _ ≤ ρ^2*∫ x in a..c, f x := by gcongr
      _ = (∫ x in a..u, f x)*ρ^2 + (∫ x in u..c, f x)*ρ^2 := by rw [← adj]; ring
      _ ≤ _ := by gcongr
  have Tb : |T| ≤ 1 := by
    rw [← ey]
    refine (norm_integral_le_of_norm_le_const (f := y) (C := 1) (ae_of_all _ fun x => yb x)).trans ?_
    simp
  let φ : ℝ → ℝ := fun x => y x - T
  have hφ : Measurable φ := hy.sub_const T
  have φb (x) : |φ x| ≤ 2 := (abs_sub _ _).trans (by linarith [yb x])
  have φ0 : ∫ x, φ x ∂densLaw f = 0 := by
    refine (integral_sub iy (integrable_const _)).trans ?_
    rw [ey]; simp
  have iy2 : Integrable (fun x => y x^2) (densLaw f) := Integrable.of_bound (hy.pow_const 2).aestronglyMeasurable
    1 (ae_of_all _ fun x => by rw [norm_pow]; exact pow_le_one₀ (abs_nonneg _) (yb x))
  have var : ∫ x, φ x^2 ∂densLaw f = (∫ x, y x^2 ∂densLaw f) - T^2 := by
    have e : (fun x => φ x^2) = fun x => y x^2 - (2*T*y x - T^2) := by ext x; simp only [φ]; ring
    rw [e]
    have i' : Integrable (fun x => 2*T*y x - T^2) (densLaw f) := (iy.const_mul _).sub (integrable_const _)
    refine (integral_sub iy2 i').trans ?_
    rw [show ∫ x, (2*T*y x - T^2) ∂densLaw f = 2*T*T - T^2 from
      (integral_sub (iy.const_mul _) (integrable_const _)).trans (by rw [integral_const_mul, ey]; simp)]
    ring
  have q0 : ρ^2*m/(4*n) ≤ ρ^2*m/4 := by
    gcongr; linarith
  have vlow : ρ^2*m/2 ≤ ∫ x, φ x^2 ∂densLaw f := by rw [var]; linarith
  have big := sum_large (n := n) hφ φb φ0 rfl (by
    have := mul_le_mul_of_nonneg_left vlow n0.le
    linarith)
  refine big.trans (measureReal_mono fun X hX => ?_)
  -- the sum is n times the error
  have sumind (s t : ℝ) (k : ℝ) : ∑ i, (Ioc s t).indicator (fun _ => k) (X i) = n*mass X s t*k := by
    classical
    unfold mass
    rw [mul_div_cancel₀ _ n0.ne', Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s < X i ∧ X i ≤ t
    · rw [indicator_of_mem (by exact h), ite_eq_left h]; simp
    · rw [indicator_of_notMem (by exact h), ite_eq_right h]; simp
  have es : ∑ i, φ (X i) = n*(emp X a u c - T) := by
    simp only [φ, y, Finset.sum_sub_distrib, Finset.sum_add_distrib, sumind]
    rw [emp, ← mass_add X (show a ≤ u by linarith) (show u ≤ c by linarith)]
    simp; ring
  have h2 : n*(∫ x, φ x^2 ∂densLaw f)/2 ≤ (∑ i, φ (X i))^2 := hX
  rw [es] at h2
  refine sq_le_sq.mp (ht.trans ?_)
  have h3 : n*(ρ^2*m/2)/2 ≤ n^2*(emp X a u c - T)^2 := by
    have := mul_le_mul_of_nonneg_left vlow n0.le
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : n*(ρ^2*m) ≤ n*((emp X a u c - T)^2*(4*n)) := by nlinarith
  exact le_of_mul_le_mul_left this n0

end GreedyCandidates
