module

public import KernelSlope.Variation
public import KernelSlope.Series

/-! # Condition (S)

`CondS` is condition (S) of notes/grid-pilots.md: |e'| ≤ r_n + ν_n for the error e of the pilot, with r_n
deterministic and small in L², and the squares of the suprema of ν_n over J_n blocks of equal length
have a small mean, in probability. The suprema are taken in [0,∞], so no bound is hidden.

* `CondS.slope_prob`: (S) gives a slope that is consistent in probability, so `CondS.variation` gives
  the hypothesis of Theorem 1.
* `sup_sq_le`: the supremum of a C¹ function over an interval in terms of two L² norms. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot
variable {f u u' ν ρ : ℝ → ℝ} {J n : ℕ} {a l x : ℝ}

/-- The mean over the J blocks [j/J, (j+1)/J] of the squared supremum of ν. -/
def blockSq (J : ℕ) (ν : ℝ → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range J, (⨆ x ∈ Icc ((j:ℝ)/J) (((j:ℝ)+1)/J), ENNReal.ofReal (ν x)) ^ 2) / J

/-- **Condition (S)** for the pilot g with J_n blocks. -/
structure CondS (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (J : ℕ → ℕ) (r : ℕ → ℝ → ℝ)
    (ν : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop where
  ac : ∀ n X, AbsolutelyContinuousOnInterval (g n X) 0 1
  r_nonneg : ∀ n x, 0 ≤ r n x
  r_l2 : ∀ n, MemLp (r n) 2 unitVol
  r_lim : Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x ^ 2) atTop (𝓝 0)
  ν_nonneg : ∀ n X x, 0 ≤ ν n X x
  bound : ∀ᶠ n in atTop, ∀ X, ∀ᵐ x ∂unitVol,
    |deriv (fun y => g n X y - f y) x| ≤ r n x + ν n X x
  small : ∀ η : ℝ, 0 < η → Tendsto (fun n => sampleLaw f n
    {X | ENNReal.ofReal η < blockSq (J n) (ν n X)}) atTop (𝓝 0)

/-! ### Suprema over blocks -/

theorem iSup_sq_le {s : Set ℝ} {S : ℝ≥0∞} (h : ∀ x ∈ s, ENNReal.ofReal (ν x) ^ 2 ≤ S) :
    (⨆ x ∈ s, ENNReal.ofReal (ν x)) ^ 2 ≤ S := by
  have e (a : ℝ≥0∞) : a ≤ S ^ ((2:ℝ)⁻¹) ↔ a ^ 2 ≤ S := by
    rw [ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_ofNat]
  exact (e _).1 (iSup₂_le fun x hx => (e _).2 (h x hx))

/-- On an interval of length l, sup u² ≤ (2/l) ∫ u² + 2 l ∫ u'². -/
theorem sup_sq_le (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') (hl : 0 < l)
    (hx : x ∈ Icc a (a+l)) :
    l * u x ^ 2 ≤ 2 * (∫ y in a..(a+l), u y ^ 2) + 2 * l ^ 2 * ∫ y in a..(a+l), u' y ^ 2 := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  set D := ∫ y in a..(a+l), u' y ^ 2
  have key {y z : ℝ} (hy : a ≤ y) (hyz : y ≤ z) (hz : z ≤ a+l) : (u z - u y) ^ 2 ≤ l * D := by
    rcases hyz.eq_or_lt with rfl | h
    · have : 0 ≤ D := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      rw [sub_self, zero_pow two_ne_zero]; positivity
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x)
      (hc.intervalIntegrable _ _)]
    have h0 : 0 ≤ ∫ t in y..z, u' t ^ 2 :=
      intervalIntegral.integral_nonneg h.le fun _ _ => sq_nonneg _
    have h1 : ∫ t in y..z, u' t ^ 2 ≤ D :=
      intervalIntegral.integral_mono_interval hy h.le hz (ae_of_all _ fun _ => sq_nonneg _)
        ((hc.pow 2).intervalIntegrable _ _)
    exact (integral_cauchy h (hc.intervalIntegrable _ _)
      ((hc.pow 2).intervalIntegrable _ _)).trans (mul_le_mul (by linarith) h1 h0 hl.le)
  have h2 (y : ℝ) (hy : y ∈ Icc a (a+l)) : u x ^ 2 ≤ 2 * u y ^ 2 + 2 * (l * D) := by
    have h3 : (u x - u y) ^ 2 ≤ l * D := by
      rcases le_total y x with h | h
      · exact key hy.1 h hx.2
      · have := key hx.1 h hy.2; nlinarith
    nlinarith [sq_nonneg (u x - 2 * u y)]
  have h4 := intervalIntegral.integral_mono_on (show a ≤ a+l by linarith)
    (intervalIntegrable_const (μ := volume))
    ((by fun_prop : Continuous fun y => 2 * u y ^ 2 + 2 * (l * D)).intervalIntegrable a (a+l)) h2
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun y => 2 * u y ^ 2).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at h4
  simp only [add_sub_cancel_left, smul_eq_mul] at h4
  linarith

theorem block_step (J j : ℕ) : (j:ℝ)/J + 1/J = ((j+1 : ℕ):ℝ)/J := by
  push_cast; ring

/-- The bound of `sup_sq_le` for the block j. -/
def blockEnergy (J : ℕ) (u u' : ℝ → ℝ) (j : ℕ) : ℝ :=
  J * (2 * (∫ y in ((j:ℝ)/J)..(((j+1 : ℕ):ℝ)/J), u y ^ 2) +
    2 / J ^ 2 * ∫ y in ((j:ℝ)/J)..(((j+1 : ℕ):ℝ)/J), u' y ^ 2)

theorem blockEnergy_ge (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') (hJ : 0 < J) {j : ℕ}
    (hx : x ∈ Icc ((j:ℝ)/J) (((j:ℝ)+1)/J)) : u x ^ 2 ≤ blockEnergy J u u' j := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have h := sup_sq_le (l := 1/J) hu hc (by positivity) (x := x) (a := (j:ℝ)/J)
    ⟨hx.1, by rw [block_step J]; push_cast; exact hx.2⟩
  rw [block_step J, one_div_mul_eq_div, div_le_iff₀ hJ'] at h
  unfold blockEnergy
  refine h.trans_eq ?_
  field_simp

theorem sum_blocks (hJ : 0 < J) (hc : Continuous u) :
    ∑ j ∈ Finset.range J, ∫ y in ((j:ℝ)/J)..(((j+1 : ℕ):ℝ)/J), u y = ∫ y in (0:ℝ)..1, u y := by
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/J)
    fun j _ => hc.intervalIntegrable _ _]
  have : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp [div_self this]

theorem blockEnergy_sum (hu : Continuous u) (hc : Continuous u') (hJ : 0 < J) :
    ∑ j ∈ Finset.range J, blockEnergy J u u' j = J * (2 * (∫ y in (0:ℝ)..1, u y ^ 2) +
      2 / J ^ 2 * ∫ y in (0:ℝ)..1, u' y ^ 2) := by
  simp only [blockEnergy]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_blocks hJ (u := fun y => u y ^ 2) (hu.pow 2),
    sum_blocks hJ (u := fun y => u' y ^ 2) (hc.pow 2)]

theorem lintegral_cover_le (s : Finset ℕ) (t : ℕ → Set ℝ) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ x in ⋃ j ∈ s, t j, φ x ≤ ∑ j ∈ s, ∫⁻ x in t j, φ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- The squared norm is at most the mean of the squared suprema. -/
theorem lintegral_le_blockSq (hJ : 0 < J) (ν : ℝ → ℝ) :
    ∫⁻ x, ENNReal.ofReal (ν x) ^ 2 ∂unitVol ≤ blockSq J ν := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hs : Ioc (0:ℝ) 1 ⊆ ⋃ j ∈ Finset.range J, Icc ((j:ℝ)/J) (((j:ℝ)+1)/J) := by
    intro x hx
    have h0 : 0 < x * J := mul_pos hx.1 hJ'
    have h1 : 0 < ⌈x * J⌉₊ := Nat.ceil_pos.2 h0
    have h2 : ⌈x * J⌉₊ ≤ J := Nat.ceil_le.2 (by nlinarith [hx.2])
    have h3 := Nat.ceil_lt_add_one h0.le
    refine mem_iUnion₂.2 ⟨⌈x * J⌉₊ - 1, Finset.mem_range.2 (by omega), ?_⟩
    rw [Nat.cast_sub h1, Nat.cast_one]
    constructor
    · rw [div_le_iff₀ hJ']; linarith
    · rw [le_div_iff₀ hJ']; linarith [Nat.le_ceil (x * J)]
  calc ∫⁻ x, ENNReal.ofReal (ν x) ^ 2 ∂unitVol
      ≤ ∫⁻ x in ⋃ j ∈ Finset.range J, Icc ((j:ℝ)/J) (((j:ℝ)+1)/J), ENNReal.ofReal (ν x) ^ 2 :=
        lintegral_mono_set hs
    _ ≤ ∑ j ∈ Finset.range J, ∫⁻ x in Icc ((j:ℝ)/J) (((j:ℝ)+1)/J), ENNReal.ofReal (ν x) ^ 2 :=
        lintegral_cover_le _ _ _
    _ ≤ ∑ j ∈ Finset.range J,
          (⨆ x ∈ Icc ((j:ℝ)/J) (((j:ℝ)+1)/J), ENNReal.ofReal (ν x)) ^ 2 * (J:ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (setLIntegral_mono' measurableSet_Icc fun x hx =>
          pow_le_pow_left₀ zero_le (le_iSup₂ (f := fun x _ => ENNReal.ofReal (ν x)) x hx) 2).trans ?_
        rw [setLIntegral_const, Real.volume_Icc,
          show ((j:ℝ)+1)/J - (j:ℝ)/J = (J:ℝ)⁻¹ by ring, ENNReal.ofReal_inv_of_pos hJ',
          ENNReal.ofReal_natCast]
    _ = _ := by rw [blockSq, ← Finset.sum_mul, div_eq_mul_inv]

/-! ### What (S) gives -/

section
variable {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {J : ℕ → ℕ} {r : ℕ → ℝ → ℝ}
  {ν : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}

/-- **Condition (S) gives a consistent slope.** -/
theorem CondS.slope_prob (hS : CondS f g J r ν) (h : H1Density f) (hJ : ∀ᶠ n in atTop, 0 < J n)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => sampleLaw f n {X | η < sqDist (deriv (g n X)) (deriv f)}) atTop (𝓝 0) := by
  have h1 : ∀ᶠ n in atTop, ∫ x in (0:ℝ)..1, r n x ^ 2 < η / 4 :=
    hS.r_lim.eventually (gt_mem_nhds (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hS.small (η/4) (by positivity)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h1, hJ, hS.bound] with n hr hJn hb
  refine measure_mono fun X (hX : η < _) => ?_
  change ENNReal.ofReal (η/4) < _
  by_contra! hn
  have hν := (lintegral_le_blockSq hJn (ν n X)).trans hn
  have hd := (hS.ac n X).ae_differentiableAt
  have hd' := h.ac.ae_differentiableAt
  have hle : ∀ᵐ x ∂unitVol, ENNReal.ofReal ((deriv (g n X) x - deriv f x) ^ 2) ≤
      2 * ENNReal.ofReal (r n x ^ 2) + 2 * ENNReal.ofReal (ν n X x) ^ 2 := by
    filter_upwards [hb X, ae_restrict_of_ae hd, ae_restrict_of_ae hd',
      ae_restrict_mem measurableSet_Ioc] with x h1 h2 h3 hx
    have hx' : x ∈ uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx
    rw [deriv_fun_sub (h2 hx') (h3 hx')] at h1
    have h4 : (deriv (g n X) x - deriv f x) ^ 2 ≤ 2 * r n x ^ 2 + 2 * ν n X x ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (deriv (g n X) x - deriv f x), sq_nonneg (r n x - ν n X x)]
    refine (ENNReal.ofReal_le_ofReal h4).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (hS.ν_nonneg n X x)]
  have h5 : ∫⁻ x, ENNReal.ofReal ((deriv (g n X) x - deriv f x) ^ 2) ∂unitVol ≤
      ENNReal.ofReal η := by
    refine (lintegral_mono_ae hle).trans ?_
    have hrm : AEMeasurable (fun x => 2 * ENNReal.ofReal (r n x ^ 2)) unitVol :=
      ((hS.r_l2 n).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal.const_mul 2
    rw [lintegral_add_left' hrm, lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num),
      ← ofReal_integral_eq_lintegral_ofReal (hS.r_l2 n).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    have e : ∫ x, r n x ^ 2 ∂unitVol = ∫ x in (0:ℝ)..1, r n x ^ 2 := by
      rw [unitVol, intervalIntegral.integral_of_le zero_le_one]
    rw [e]
    calc _ ≤ 2 * ENNReal.ofReal (η/4) + 2 * ENNReal.ofReal (η/4) := by gcongr
      _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have h6 : sqDist (deriv (g n X)) (deriv f) ≤ η := by
    rw [sqDist_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      ((by fun_prop : Measurable fun x => (deriv (g n X) x - deriv f x) ^ 2).aestronglyMeasurable)]
    exact ENNReal.toReal_le_of_le_ofReal hη.le h5
  exact absurd hX (not_lt.2 h6)

/-- **Condition (S) gives the hypothesis of Theorem 1.** -/
theorem CondS.variation (hS : CondS f g J r ν) (h : H1Density f) (hJ : ∀ᶠ n in atTop, 0 < J n)
    (hsq : ∀ n X, MemLp (deriv (g n X)) 2 unitVol) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => sampleLaw f n
      {X | ENNReal.ofReal η < eVariationOn (fun y => g n X y - f y) (Icc 0 1)}) atTop (𝓝 0) :=
  variation_small h hS.ac hsq (fun _ hη => hS.slope_prob h hJ hη) hη

end

end OracleCount.KernelSlope
