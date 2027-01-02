module

public import RegularSecond.Noise.StripLimit

/-! # Variance and covariance of the quadratic part

`quadJ` tends to $\|f\|^2\int(\int g_t)^2dt$ for two grids far apart and to
$\|f\|^2\iint g_t^2$ for one grid. The difference is $\frac13\|f\|^2\sum_{l\ge0}(a_l-a_{l+1})^2$:
for t = l + τ the phase function is a_{l+1} with probability τ and a_l otherwise. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {K : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ} {F : ℝ} {ι : Type*} {l : Filter ι}

/-- The integral over the strip of a function of t. -/
def farLimit (K : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∫ t in (-(K + 1 : ℝ))..(K + 1), (∫ θ in (0:ℝ)..1, phase a t θ) ^ 2
def sameLimit (K : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∫ t in (-(K + 1 : ℝ))..(K + 1), ∫ θ in (0:ℝ)..1, phase a t θ ^ 2

theorem quadJ_limit [l.IsCountablyGenerated] (ha : ∀ l, K < l → a l = 0) (hf : Flat f F)
    (hc : ContinuousOn f (Icc 0 1)) {m m' : ι → ℕ} (hm : Tendsto m l atTop)
    (hm' : Tendsto m' l atTop) (hr : Tendsto (fun i => (m' i : ℝ) / m i) l (𝓝 1)) {L : ℝ → ℝ}
    (h : ∀ t, Tendsto (fun i => ∫ x in (0:ℝ)..1, f x ^ 2 * phase a t (Int.fract (m i * x)) *
      phase a t (Int.fract (m' i * x))) l (𝓝 (L t))) :
    Tendsto (fun i => quadJ K a f (m i) (m' i)) l (𝓝 (∫ t in (-(K + 1 : ℝ))..(K + 1), L t)) := by
  have h1 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun i t => ∫ x in (0:ℝ)..1, stripF K a f (m i) (m' i) t x) (f := L) (μ := volume)
    (a := -(K + 1 : ℝ)) (b := K + 1) (l := l) (fun _ => coefB K a * coefB K a * F * F)
    ?_ ?_ (by simp) (.of_forall fun t _ => strip_limit ha hf hc hm hm' hr t (h t))
  · refine h1.congr' ?_
    filter_upwards [hm.eventually_ge_atTop 1] with i hi
    exact (quadJ_eq ha hf hi _).symm
  · refine .of_forall fun i => ?_
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact ((stripF_measurable hf (m i) (m' i)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 1))).aestronglyMeasurable
  · refine .of_forall fun i => .of_forall fun t _ => ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := coefB K a * coefB K a * F * F) fun x _ => stripF_le ha hf _ _ _ _).trans_eq (by simp)

theorem flat_sq_integrable (hf : Flat f F) : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 := by
  refine (intervalIntegrable_const (c := F ^ 2)).mono_fun (hf.meas.pow_const 2).aestronglyMeasurable
    (.of_forall fun x => ?_)
  simp only [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hf.bdd x).trans (le_abs_self F)) 2

/-- Two grids far apart. -/
theorem quadJ_far [l.IsCountablyGenerated] (ha : ∀ l, K < l → a l = 0) (hf : Flat f F)
    (hc : ContinuousOn f (Icc 0 1)) {m m' : ι → ℕ} (hm : Tendsto m l atTop)
    (hm' : Tendsto m' l atTop) (hr : Tendsto (fun i => (m' i : ℝ) / m i) l (𝓝 1))
    (hfr : Free l (fun i => (m i : ℤ)) (fun i => (m' i : ℤ))) :
    Tendsto (fun i => quadJ K a f (m i) (m' i)) l
      (𝓝 ((∫ x in (0:ℝ)..1, f x ^ 2) * farLimit K a)) := by
  rw [farLimit, ← intervalIntegral.integral_const_mul]
  refine quadJ_limit ha hf hc hm hm' hr fun t => ?_
  have h := equidist hfr (flat_sq_integrable hf) (phase_measurable_right a t)
    (phase_measurable_right a t) (phase_le ha t) (phase_le ha t)
  simp only [Int.cast_natCast] at h
  rwa [mul_assoc, ← pow_two] at h

theorem free_square {m : ι → ℕ} (hm : Tendsto m l atTop) :
    Free l (fun i => (m i : ℤ)) (fun i => ((m i ^ 2 : ℕ) : ℤ)) := by
  refine ⟨?_, ?_, fun c d hcd e => ?_⟩
  · filter_upwards [hm.eventually_ge_atTop 1] with i hi; omega
  · filter_upwards [hm.eventually_ge_atTop 1] with i hi; positivity
  · filter_upwards [hm.eventually_ge_atTop (c.natAbs + e.natAbs + 1)] with i hi h
    push_cast at h
    have h1 : (c.natAbs + e.natAbs + 1 : ℤ) ≤ m i := by exact_mod_cast hi
    have h2 : (m i : ℤ) * (c + d * m i) = e := by rw [← h]; ring
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at h1
    have h3 : c + d * m i = 0 := by
      by_contra h0
      have := Int.one_le_abs h0
      have h4 : |(m i : ℤ)| * |c + d * m i| = |e| := by rw [← abs_mul, h2]
      rw [Nat.abs_cast] at h4
      nlinarith [abs_nonneg c]
    have hd : d ≠ 0 := by rintro rfl; simp_all
    have h5 : |d| * m i = |c| := by
      rw [← Nat.abs_cast (m i), ← abs_mul, show d * (m i : ℤ) = -c by linarith, abs_neg]
    nlinarith [Int.one_le_abs hd, abs_nonneg e]

/-- One grid. -/
theorem quadJ_same [l.IsCountablyGenerated] (ha : ∀ l, K < l → a l = 0) (hf : Flat f F)
    (hc : ContinuousOn f (Icc 0 1)) {m : ι → ℕ} (hm : Tendsto m l atTop) :
    Tendsto (fun i => quadJ K a f (m i) (m i)) l
      (𝓝 ((∫ x in (0:ℝ)..1, f x ^ 2) * sameLimit K a)) := by
  rw [sameLimit, ← intervalIntegral.integral_const_mul]
  refine quadJ_limit ha hf hc hm hm (tendsto_const_nhds.congr' ?_) fun t => ?_
  · filter_upwards [hm.eventually_ge_atTop 1] with i hi
    exact (div_self (by positivity)).symm
  have hB (x : ℝ) : |phase a t x ^ 2| ≤ coefB K a ^ 2 + 1 := by
    rw [abs_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (phase_le ha t x) 2]
  have h := equidist (free_square hm) (flat_sq_integrable hf)
    ((phase_measurable_right a t).pow_const 2) (g' := fun _ => 1) measurable_const hB
    (fun x => by rw [abs_one]; linarith [sq_nonneg (coefB K a)])
  simp only [Int.cast_natCast, mul_one, intervalIntegral.integral_const, sub_zero, one_smul] at h
  refine h.congr fun i => intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- For t = k + τ the phase function takes two values. -/
theorem phase_split (a : ℕ → ℝ) (g : ℝ → ℝ) (k : ℤ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∫ θ in (0:ℝ)..1, g (phase a (k + τ) θ) =
      (1 - τ) * g (a k.natAbs) + τ * g (a (k + 1).natAbs) := by
  have e1 : ∀ θ ∈ Ioo (0:ℝ) (1 - τ), g (phase a (k + τ) θ) = g (a k.natAbs) := fun θ hθ => by
    rw [phase, show ⌊θ + (k + τ)⌋ = k from Int.floor_eq_iff.mpr
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
  have e2 : ∀ θ ∈ Ioo (1 - τ) (1:ℝ), g (phase a (k + τ) θ) = g (a (k + 1).natAbs) := fun θ hθ => by
    rw [phase, show ⌊θ + (k + τ)⌋ = k + 1 from Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [hθ.1], by push_cast; linarith [hθ.2]⟩]
  have hi {u v : ℝ} (huv : u ≤ v) {c : ℝ} (h : ∀ θ ∈ Ioo u v, g (phase a (k + τ) θ) = c) :
      IntervalIntegrable (fun θ => g (phase a (k + τ) θ)) volume u v ∧
        ∫ θ in u..v, g (phase a (k + τ) θ) = (v - u) * c := by
    have hne : ∀ᵐ x : ℝ, x ≠ v := by simp [ae_iff, measure_singleton]
    have hae : ∀ᵐ θ, θ ∈ uIoc u v → g (phase a (k + τ) θ) = c := by
      filter_upwards [hne] with θ hθ hx
      rw [uIoc_of_le huv] at hx
      exact h θ ⟨hx.1, hx.2.lt_of_ne hθ⟩
    refine ⟨(intervalIntegrable_const (c := c)).congr_ae ?_, ?_⟩
    · exact (ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun x hx h => (hx h).symm)
    · rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  obtain ⟨i1, j1⟩ := hi (by linarith) e1
  obtain ⟨i2, j2⟩ := hi (by linarith) e2
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, j1, j2]
  ring

/-- The strip as a union of unit intervals. -/
theorem strip_sum (K : ℕ) {G : ℝ → ℝ} (hG : ∀ u v : ℝ, IntervalIntegrable G volume u v) :
    ∫ t in (-(K + 1 : ℝ))..(K + 1), G t =
      ∑ i ∈ Finset.range (2 * (K + 1)), ∫ τ in (0:ℝ)..1, G (((i:ℤ) - (K + 1) : ℤ) + τ) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume)
    (a := fun i : ℕ => (i:ℝ) - (K + 1)) (n := 2 * (K + 1)) fun i _ => hG _ _
  convert! h.symm using 1
  · push_cast; congr 1 <;> ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_comp_add_left]
    push_cast; congr 1 <;> ring

theorem same_sub_far (ha : ∀ l, K < l → a l = 0) :
    sameLimit K a - farLimit K a = (∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2) / 3 := by
  set B := coefB K a
  have hB : 0 ≤ B := coefB_nonneg K a
  let G1 (t : ℝ) := ∫ θ in (0:ℝ)..1, phase a t θ ^ 2
  let G2 (t : ℝ) := (∫ θ in (0:ℝ)..1, phase a t θ) ^ 2
  have m1 : Measurable G1 := by
    simp only [G1, intervalIntegral.integral_of_le zero_le_one]
    exact (((phase_measurable a).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 1))).measurable
  have m2 : Measurable G2 := by
    simp only [G2, intervalIntegral.integral_of_le zero_le_one]
    exact ((phase_measurable a).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 1))).measurable.pow_const 2
  have b1 (t) : ‖G1 t‖ ≤ B ^ 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B ^ 2) fun x _ => ?_).trans_eq
      (by simp)
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (phase_le ha t x) 2
  have b2 (t) : ‖G2 t‖ ≤ B ^ 2 := by
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      fun x _ => phase_le ha t x).trans_eq (by simp)
  have hi {G : ℝ → ℝ} (hm : Measurable G) (hb : ∀ t, ‖G t‖ ≤ B ^ 2) (u v : ℝ) :
      IntervalIntegrable G volume u v :=
    (intervalIntegrable_const (c := B ^ 2)).mono_fun hm.aestronglyMeasurable
      (.of_forall fun x => (hb x).trans (le_abs_self _))
  have e (k : ℤ) : ∫ τ in (0:ℝ)..1, (G1 (k + τ) - G2 (k + τ)) =
      (a k.natAbs - a (k + 1).natAbs) ^ 2 / 6 := by
    have e1 : ∫ τ in (0:ℝ)..1, (G1 (k + τ) - G2 (k + τ)) =
        ∫ τ in (0:ℝ)..1, (a k.natAbs - a (k + 1).natAbs) ^ 2 * (τ - τ ^ 2) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le zero_le_one] at hτ
      have h1 := phase_split a (fun x => x ^ 2) k hτ.1 hτ.2
      have h2 := phase_split a (fun x => x) k hτ.1 hτ.2
      simp only [G1, G2, h1, h2]; ring
    rw [e1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by simp) (by simp), integral_id, integral_pow]
    ring
  rw [sameLimit, farLimit, ← intervalIntegral.integral_sub (hi m1 b1 _ _) (hi m2 b2 _ _),
    strip_sum K fun u v => (hi m1 b1 u v).sub (hi m2 b2 u v)]
  rw [Finset.sum_congr rfl fun i _ => e _, two_mul, Finset.sum_range_add]
  have s1 : ∑ i ∈ Finset.range (K + 1), (a ((i:ℤ) - (K + 1)).natAbs -
      a ((i:ℤ) - (K + 1) + 1).natAbs) ^ 2 / 6 =
      ∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2 / 6 := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show ((K + 1 - 1 - i : ℕ) - (K + 1) : ℤ).natAbs = i + 1 by omega,
      show ((K + 1 - 1 - i : ℕ) - (K + 1) + 1 : ℤ).natAbs = i by omega]
    ring
  have s2 : ∑ i ∈ Finset.range (K + 1), (a (((K + 1 + i : ℕ):ℤ) - (K + 1)).natAbs -
      a (((K + 1 + i : ℕ):ℤ) - (K + 1) + 1).natAbs) ^ 2 / 6 =
      ∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2 / 6 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show (((K + 1 + i : ℕ):ℤ) - (K + 1)).natAbs = i by omega,
      show (((K + 1 + i : ℕ):ℤ) - (K + 1) + 1).natAbs = i + 1 by omega]
  rw [s1, s2, ← Finset.sum_div]
  ring

end OracleCount.RegularSecond.Noise
