module

public import RegularSecond.Sharp.Moment
public import RegularSecond.GoalsHalf

/-! # The same example in $H^{3/2}$, and the sharpness of 1/6

The Gagliardo seminorm of order 1/2 is invariant under scaling, so bump j contributes a constant
times $p_j^2/w_j^4$. Bumps have disjoint supports, so cross terms cost a factor two. -/

open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The Gagliardo integrand. -/
def gag (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ((g p.1 - g p.2) / (p.1 - p.2)) ^ 2

theorem gag_nonneg (g : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ gag g p := sq_nonneg _

theorem measurable_gag {g : ℝ → ℝ} (hg : Measurable g) : Measurable (gag g) :=
  (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).div
    (measurable_fst.sub measurable_snd)).pow_const 2

theorem integrable_strip :
    Integrable fun p : ℝ × ℝ => (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) p.1 *
      (1 + (p.1 - p.2) ^ 2)⁻¹ := by
  have hm : Measurable fun p : ℝ × ℝ => (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) p.1 *
      (1 + (p.1 - p.2) ^ 2)⁻¹ :=
    ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul (by fun_prop)
  rw [Measure.volume_eq_prod, integrable_prod_iff hm.aestronglyMeasurable]
  have h1 (x : ℝ) : Integrable fun y => (1 + (x - y) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_sub_left x
  refine ⟨.of_forall fun x =>
    (h1 x).const_mul ((Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x), ?_⟩
  have h2 (x : ℝ) : ∫ y, ‖(Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x * (1 + (x - y) ^ 2)⁻¹‖ =
      (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x * ∫ z : ℝ, (1 + z ^ 2)⁻¹ := by
    have h3 (y : ℝ) : ‖(Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x * (1 + (x - y) ^ 2)⁻¹‖ =
        (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x * (1 + (x - y) ^ 2)⁻¹ :=
      Real.norm_of_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity))
    simp only [h3]
    rw [integral_const_mul, integral_sub_left_eq_self (fun z : ℝ => (1 + z ^ 2)⁻¹) volume x]
  simp only [h2]
  exact ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)).mul_const _

theorem integrable_gag_psi : Integrable (gag psi') := by
  have h1 := integrable_strip
  have h2 := h1.swap
  refine ((h1.add h2).const_mul 15300).mono'
    (measurable_gag continuous_psi'.measurable).aestronglyMeasurable (.of_forall fun ⟨x, y⟩ => ?_)
  rw [Real.norm_of_nonneg (gag_nonneg _ _)]
  simp only [Pi.add_apply, Function.comp, Prod.swap, gag]
  have e0 : (1 + (y - x) ^ 2)⁻¹ = (1 + (x - y) ^ 2)⁻¹ := by congr 2; ring
  rw [e0, ← add_mul]
  by_cases hxy : x ∈ Icc (0:ℝ) 1 ∨ y ∈ Icc (0:ℝ) 1
  · have h3 : (1:ℝ) ≤ (Icc (0:ℝ) 1).indicator (fun _ => 1) x +
        (Icc (0:ℝ) 1).indicator (fun _ => 1) y := by
      rcases hxy with h | h
      · rw [indicator_of_mem h]
        linarith [indicator_nonneg (s := Icc (0:ℝ) 1) (f := fun _ => (1:ℝ))
          (fun _ _ => zero_le_one) y]
      · rw [indicator_of_mem h]
        linarith [indicator_nonneg (s := Icc (0:ℝ) 1) (f := fun _ => (1:ℝ))
          (fun _ _ => zero_le_one) x]
    have h4 : ((psi' x - psi' y) / (x - y)) ^ 2 ≤ 15300 * (1 + (x - y) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      by_cases h0 : x - y = 0
      · rw [h0]; norm_num
      have hs : 0 < (x - y) ^ 2 := by positivity
      have a1 : (psi' x - psi' y) ^ 2 ≤ 14400 * (x - y) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (psi'_lip x y) 2
        rw [sq_abs, mul_pow, sq_abs] at this
        linarith
      have a2 : (psi' x - psi' y) ^ 2 ≤ 900 := by
        have b1 := abs_le.mp (abs_psi'_le x)
        have b2 := abs_le.mp (abs_psi'_le y)
        nlinarith
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hs]
      nlinarith
    refine h4.trans ?_
    have : (0:ℝ) < (1 + (x - y) ^ 2)⁻¹ := by positivity
    nlinarith
  · push Not at hxy
    rw [psi'_eq_zero fun h => hxy.1 (Ioo_subset_Icc_self h),
      psi'_eq_zero fun h => hxy.2 (Ioo_subset_Icc_self h), indicator_of_notMem hxy.1,
      indicator_of_notMem hxy.2]
    simp

namespace Layout
variable (L : Layout)

theorem gag_bump (j : ℕ) (p : ℝ × ℝ) : gag (L.bump' j) p =
    (L.p j / L.w j ^ 3) ^ 2 * gag psi' ((L.w j)⁻¹ • (p - (L.x j, L.x j))) := by
  have hw := L.w_pos j
  simp only [gag, bump', Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    ← div_eq_inv_mul]
  rw [← sub_div, sub_sub_sub_cancel_right, ← mul_sub, ← mul_pow]
  congr 1
  rcases eq_or_ne (p.1 - p.2) 0 with h | h
  · simp [h]
  · field_simp

theorem integrable_gag_bump (j : ℕ) : Integrable (gag (L.bump' j)) := by
  have h1 : gag (L.bump' j) = fun p =>
    (L.p j / L.w j ^ 3) ^ 2 * gag psi' ((L.w j)⁻¹ • (p - (L.x j, L.x j))) := by
    ext p; exact L.gag_bump j p
  rw [h1]
  exact ((integrable_gag_psi.comp_smul (inv_ne_zero (L.w_pos j).ne')).comp_sub_right _).const_mul _

theorem integral_gag_bump (j : ℕ) : ∫ p, gag (L.bump' j) p =
    L.p j ^ 2 / L.w j ^ 4 * ∫ p, gag psi' p := by
  have hw := L.w_pos j
  simp only [L.gag_bump j]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun p : ℝ × ℝ => gag psi' ((L.w j)⁻¹ • p)) (L.x j, L.x j),
    Measure.integral_comp_smul]
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [h2, smul_eq_mul, inv_pow, inv_inv, abs_of_pos (by positivity)]
  field_simp

/-- Disjoint supports: cross terms cost a factor two. -/
theorem gag_le (p : ℝ × ℝ) : (Summable fun j => gag (L.bump' j) p) ∧
    gag L.f' p ≤ 2 * ∑' j, gag (L.bump' j) p := by
  obtain ⟨x, y⟩ := p
  have hz {z : ℝ} {i : ℕ} (hz : ∀ j, j ≠ i → z ∉ L.S j) (j : ℕ) (hj : j ≠ i) : L.bump' j z = 0 :=
    L.bump'_zero (hz j hj)
  have loc (z : ℝ) : ∃ i, (∀ j, j ≠ i → z ∉ L.S j) := by
    by_cases h : ∃ i, z ∈ L.S i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj => L.not_mem hj.symm hi⟩
    · push Not at h; exact ⟨0, fun j _ => h j⟩
  obtain ⟨i, hi⟩ := loc x
  obtain ⟨k, hk⟩ := loc y
  have ex : L.f' x = L.bump' i x := tsum_eq_single i fun j hj => hz hi j hj
  have ey : L.f' y = L.bump' k y := tsum_eq_single k fun j hj => hz hk j hj
  have hs0 : ∀ j ∉ ({i, k} : Finset ℕ), gag (L.bump' j) (x, y) = 0 := fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [gag, hz hi j hj.1, hz hk j hj.2]
  refine ⟨summable_of_ne_finset_zero hs0, ?_⟩
  rw [tsum_eq_sum hs0]
  simp only [gag, ex, ey, div_pow]
  rw [← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hik : i = k
  · subst hik
    simp only [Finset.pair_eq_singleton, Finset.sum_singleton]
    nlinarith [sq_nonneg (L.bump' i x - L.bump' i y)]
  · rw [Finset.sum_pair hik, hz hi k (Ne.symm hik), hz hk i hik]
    nlinarith [sq_nonneg (L.bump' i x + L.bump' k y)]

theorem half (hs : Summable fun j => L.p j ^ 2 / L.w j ^ 4) : Integrable (gag L.f') := by
  have mj (j : ℕ) : Measurable (gag (L.bump' j)) := measurable_gag (L.continuous_bump' j).measurable
  have hm : Measurable fun p => ∑' j, gag (L.bump' j) p := by
    refine measurable_of_tendsto_metrizable
      (f := fun n p => ∑ j ∈ Finset.range n, gag (L.bump' j) p)
      (fun n => Finset.measurable_sum _ fun j _ => mj j) (tendsto_pi_nhds.mpr fun p => ?_)
    exact (L.gag_le p).1.hasSum.tendsto_sum_nat
  have h1 := integrable_tsum_nonneg (fun j p => gag_nonneg (L.bump' j) p) L.integrable_gag_bump
    (by simp only [L.integral_gag_bump]; exact hs.mul_right _) hm.aestronglyMeasurable
  refine (h1.const_mul 2).mono' (measurable_gag L.continuous_f'.measurable).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (gag_nonneg _ _)]
  exact (L.gag_le p).2

end Layout

theorem example_half {t d : ℝ} (hd : 0 < d) (hdt : d < t) (ht : t ≤ 1/6) :
    Integrable (gag (exampleLayout hd hdt (ht.trans (by norm_num))).f') := by
  refine Layout.half _ ?_
  change Summable fun j => (rawMass t d j / rawTotal t d) ^ 2 / width t d j ^ 4
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    (summable_shift (s := -(1 + d)) (by linarith))
  · positivity
  · have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
    have h1 := pow_le_pow_left₀ (div_pos (rawMass_pos t d j)
      (zero_lt_one.trans_le (one_le_total hd hdt))).le (mass_le_raw hd hdt j) 2
    refine (div_le_div_of_nonneg_right h1 (pow_pos (width_pos t d j) 4).le).trans ?_
    rw [width, rawMass, pow_rpow hj, pow_rpow hj, ← rpow_sub hj]
    refine rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) ?_
    push_cast; linarith

/-- **The order 1/6 is sharp in $H^{3/2}$.** -/
theorem threshold_sharp_half : ThresholdSharpHalf := by
  intro θ hθ hθ0
  have hd : 0 < 1/6 - θ := by linarith
  have hdt : 1/6 - θ < 1/6 := by linarith
  have ht : (1/6 : ℝ) ≤ 1/4 := by norm_num
  let L := exampleLayout hd hdt ht
  refine ⟨L.f, L.f', { toDensity := L.density, half := example_half hd hdt le_rfl },
    fun x hx => L.f_zero hx, example_moment hd hdt ht (by ring),
    (1/6 - θ) / 4 / 24, by positivity, fun 𝒢 h𝒢 => ⟨fun n => aemeasurable_bestLoss L.density h𝒢 n,
      L.gain_eventually (example_growth hd hdt ht) 𝒢 h𝒢⟩⟩

end OracleCount.RegularSecond
