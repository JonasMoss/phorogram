module

public import RegularSecond.LineFormula.Overlap

/-! # The overlap of fine grids, far apart and close together

If the reciprocal widths differ by a large constant, the overlap is 2/3 of the full one, uniformly in
the origins. If the phase is small on a long interval the overlap is almost full. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

variable {f : ℝ → ℝ} {h a h' a' : ℝ}

/-- ψ has mean 2/3 over a period. -/
theorem psi_mean {ν c : ℝ} (hν : 0 < ν) (i : ℤ) :
    ∫ x in cell (1 / ν) (c / ν) i, (psi (ν * x - c) - 2 / 3) = 0 := by
  have h1 : c / ν + i * (1 / ν) ≤ c / ν + (i + 1) * (1 / ν) := by
    have : 0 < 1 / ν := by positivity
    nlinarith
  have e : EqOn (fun x => psi (ν * x - c) - 2 / 3)
      (fun x => 1 / 3 - 2 * ((ν * x - c - i) * (i + 1 - (ν * x - c))))
      (cell (1 / ν) (c / ν) i) := fun x hx => by
    have h2 := hx.1; have h3 := hx.2
    have h4 : (i:ℝ) ≤ ν * x - c := by
      have : ν * (c / ν + i * (1 / ν)) = c + i := by field_simp
      nlinarith
    have h5 : ν * x - c ≤ i + 1 := by
      have : ν * (c / ν + (i + 1) * (1 / ν)) = c + (i + 1) := by field_simp
      nlinarith
    dsimp only
    rw [psi, bump_eq _ i h4 h5]; ring
  rw [setIntegral_congr_fun (measurableSet_cell _ _ _) e, cell,
    ← intervalIntegral.integral_of_le h1]
  have h2 : ∀ x ∈ uIcc (c / ν + i * (1 / ν)) (c / ν + (i + 1) * (1 / ν)), HasDerivAt
      (fun x => x / 3 - 2 * ((ν * x - c - i) ^ 2 / 2 - (ν * x - c - i) ^ 3 / 3) / ν)
      (1 / 3 - 2 * ((ν * x - c - i) * (i + 1 - (ν * x - c)))) x := fun x _ => by
    have d1 : HasDerivAt (fun x => ν * x - c - i) ν x := by
      simpa using (((hasDerivAt_id' x).const_mul ν).sub_const c).sub_const (i:ℝ)
    have := ((hasDerivAt_id' x).div_const 3).sub
      (((((d1.pow 2).div_const 2).sub ((d1.pow 3).div_const 3)).const_mul 2).div_const ν)
    convert this using 1
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : ν * (c / ν + (i + 1) * (1 / ν)) - c - i = 1 := by field_simp; ring
  have e2 : ν * (c / ν + i * (1 / ν)) - c - i = 0 := by field_simp; ring
  rw [e1, e2]; field_simp; ring

/-- Equidistribution of a fast phase. -/
theorem equidist (hf : WeakDensity f) {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    |(∫ x, f x ^ 2 * psi (ν * x - c)) - 2 / 3 * ∫ x, f x ^ 2| ≤
      2 * (√(∫ x, f x ^ 2) * √(bias f (1 / ν) (c / ν))) := by
  have hh : 0 < 1 / ν := by positivity
  have ma := memLp_avg (a := c / ν) hh hf.sq
  have pm : Measurable fun x => psi (ν * x - c) - 2 / 3 :=
    (measurable_psi.comp (by fun_prop)).sub_const _
  have pm' : Measurable fun x => psi (ν * x - c) := measurable_psi.comp (by fun_prop)
  have pa (x) : |psi (ν * x - c) - 2 / 3| ≤ 1 := by
    obtain ⟨h2, h3⟩ := psi_mem (ν * x - c)
    rw [abs_le]; constructor <;> linarith
  have pa' (x) : |psi (ν * x - c)| ≤ 1 := by
    obtain ⟨h2, h3⟩ := psi_mem (ν * x - c)
    rw [abs_le]; constructor <;> linarith
  have h1 := sq_replace (a := c / ν) hf hh _ pa pm
  have i1 : Integrable fun x => avg f (1 / ν) (c / ν) x ^ 2 * (psi (ν * x - c) - 2 / 3) :=
    ma.integrable_sq.mul_bdd (c := 1) pm.aestronglyMeasurable (.of_forall pa)
  have z : ∫ x, avg f (1 / ν) (c / ν) x ^ 2 * (psi (ν * x - c) - 2 / 3) = 0 := by
    refine (hasSum_cells (a := c / ν) hh i1).unique ?_
    convert hasSum_zero using 1
    ext i
    have e : EqOn (fun x => avg f (1 / ν) (c / ν) x ^ 2 * (psi (ν * x - c) - 2 / 3))
        (fun x => (mass f (1 / ν) (c / ν) i / (1 / ν)) ^ 2 * (psi (ν * x - c) - 2 / 3))
        (cell (1 / ν) (c / ν) i) := fun x hx => by
      simp only [avg, (bin_eq_iff hh).mpr hx]
    rw [setIntegral_congr_fun (measurableSet_cell _ _ _) e, integral_const_mul, psi_mean hν, mul_zero]
  have i2 : Integrable fun x => f x ^ 2 * psi (ν * x - c) :=
    hf.sq.integrable_sq.mul_bdd (c := 1) pm'.aestronglyMeasurable (.of_forall pa')
  have e2 : ∫ x, f x ^ 2 * (psi (ν * x - c) - 2 / 3) =
      (∫ x, f x ^ 2 * psi (ν * x - c)) - 2 / 3 * ∫ x, f x ^ 2 := by
    simp_rw [mul_sub]
    rw [integral_sub i2 (hf.sq.integrable_sq.mul_const _), integral_mul_const]; ring
  rw [z, zero_sub, abs_neg, e2] at h1
  exact h1

/-- **All overlaps.** -/
theorem overlaps (hf : WeakDensity f) {δ : ℝ} (hδ : 0 < δ) : ∃ h₀ > (0:ℝ), h₀ ≤ 1 / 4 ∧
    ∃ T > (0:ℝ), ∃ η > (0:ℝ), ∃ R > (0:ℝ), ∀ h a h' a', 0 < h → h ≤ h₀ → 0 < h' → |h' - h| ≤ h₀ * h →
      ovl f h a h' a' / h ≤ (∫ x, f x ^ 2) + δ ∧
      (T ≤ |1 / h' - 1 / h| → |ovl f h a h' a' / h - 2 / 3 * ∫ x, f x ^ 2| ≤ δ) ∧
      ((∀ x ∈ Icc (-R) R, |phase h a h' a' x| ≤ η) →
        (∫ x, f x ^ 2) - δ ≤ ovl f h a h' a' / h) := by
  set Q := ∫ x, f x ^ 2 with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  set b := (δ / (16 * (√Q + 1))) ^ 2 with hb
  have hsQ := sqrt_nonneg Q
  have hb0 : 0 < b := by positivity
  have hsb {y : ℝ} (hy : y ≤ b) : √Q * √y ≤ δ / 16 := by
    have : √y ≤ δ / (16 * (√Q + 1)) := (sqrt_le_sqrt hy).trans_eq (sqrt_sq (by positivity))
    calc _ ≤ √Q * (δ / (16 * (√Q + 1))) := by gcongr
      _ = δ / 16 * (√Q / (√Q + 1)) := by field_simp
      _ ≤ δ / 16 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  obtain ⟨h₀, h0, h1, hbias⟩ := bias_small hf.sq hb0
  -- a long interval
  obtain ⟨R, hR, hRt⟩ : ∃ R > (0:ℝ), Q - ∫ x in Icc (-R) R, f x ^ 2 ≤ δ / 4 := by
    have ht : Tendsto (fun i : ℕ => ∫ x in Icc (-(i:ℝ)) i, f x ^ 2) atTop
        (𝓝 (∫ x in ⋃ i : ℕ, Icc (-(i:ℝ)) i, f x ^ 2)) :=
      tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc)
        (fun i j hij => Icc_subset_Icc (by simpa using hij) (by simpa using hij))
        hf.sq.integrable_sq.integrableOn
    have hu : ⋃ i : ℕ, Icc (-(i:ℝ)) i = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
      obtain ⟨i, hi⟩ := exists_nat_ge |x|
      exact ⟨i, abs_le.mp hi⟩
    rw [hu, setIntegral_univ, ← hQ] at ht
    obtain ⟨i, h2, h3⟩ := ((ht.eventually (lt_mem_nhds (show Q - δ / 4 < Q by linarith))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨i, by exact_mod_cast h3, by linarith⟩
  refine ⟨min (min h₀ (1 / 4)) (δ / (120 * (Q + 1))), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), 1 / h₀, by positivity,
    min 1 (δ / (16 * (Q + 1))), by positivity, R, hR, fun h a h' a' hh hh0 hh' hhh => ?_⟩
  set e := min (min h₀ (1 / 4)) (δ / (120 * (Q + 1)))
  have he0 : 0 < e := by positivity
  have he1 : e ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : e ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have he3 : 30 * e * Q ≤ δ / 4 := by
    have : e ≤ δ / (120 * (Q + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have main := ovl_main (a := a) (a' := a') hf hh hh' he2 hhh
  have m2 := hsb (hbias h a hh (hh0.trans he1))
  have pm := measurable_psi_phase (h := h) (a := a) (h' := h') (a' := a')
  have pa (x) : |psi (phase h a h' a' x)| ≤ 1 := by
    obtain ⟨h2, h3⟩ := psi_mem (phase h a h' a' x)
    rw [abs_le]; constructor <;> linarith
  have i1 : Integrable fun x => f x ^ 2 * psi (phase h a h' a' x) :=
    hf.sq.integrable_sq.mul_bdd (c := 1) pm.aestronglyMeasurable (.of_forall pa)
  obtain ⟨main1, main2⟩ := abs_le.mp main
  refine ⟨?_, fun hT => ?_, fun hη => ?_⟩
  · have : ∫ x, f x ^ 2 * psi (phase h a h' a' x) ≤ Q := integral_mono i1 hf.sq.integrable_sq
      fun x => mul_le_of_le_one_right (sq_nonneg _) (psi_mem _).2
    linarith
  · set ν := |1 / h' - 1 / h| with hν
    have hν0 : 0 < ν := lt_of_lt_of_le (by positivity) hT
    obtain ⟨c, hc⟩ : ∃ c, ∀ x, psi (phase h a h' a' x) = psi (ν * x - c) := by
      rcases abs_cases (1 / h' - 1 / h) with ⟨h2, _⟩ | ⟨h2, _⟩
      · refine ⟨a' / h' - a / h, fun x => ?_⟩
        rw [hν, h2]; congr 1; unfold phase; field_simp; ring
      · refine ⟨-(a' / h' - a / h), fun x => ?_⟩
        rw [hν, h2, ← psi_neg]; congr 1; unfold phase; field_simp; ring
    have h3 := equidist hf hν0 c
    have h4 : 1 / ν ≤ h₀ := by
      rw [div_le_iff₀ hν0]
      calc (1:ℝ) = h₀ * (1 / h₀) := by field_simp
        _ ≤ _ := by gcongr
    have h5 := hsb (hbias (1 / ν) (c / ν) (by positivity) h4)
    simp_rw [← hc] at h3
    obtain ⟨h6, h7⟩ := abs_le.mp h3
    rw [abs_le]; constructor <;> linarith
  · set I := Icc (-R) R
    set η := min 1 (δ / (16 * (Q + 1)))
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : 4 * η * Q ≤ δ / 4 := by
      have : η ≤ δ / (16 * (Q + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have hI : ∫ x in I, f x ^ 2 ≤ Q :=
      setIntegral_le_integral hf.sq.integrable_sq (.of_forall fun _ => sq_nonneg _)
    have hI0 : 0 ≤ ∫ x in I, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : (1 - 4 * η) * ∫ x in I, f x ^ 2 ≤ ∫ x, f x ^ 2 * psi (phase h a h' a' x) := by
      calc _ = ∫ x in I, (1 - 4 * η) * f x ^ 2 := (integral_const_mul _ _).symm
        _ ≤ ∫ x in I, f x ^ 2 * psi (phase h a h' a' x) := by
            refine setIntegral_mono_on (hf.sq.integrable_sq.const_mul _).integrableOn
              i1.integrableOn measurableSet_Icc fun x hx => ?_
            have h3 := hη x hx
            have h4 := (abs_le.mp (psi_close (phase h a h' a' x) 0)).1
            have h5 : psi 0 = 1 := by simp [psi, bump]
            rw [sub_zero, h5] at h4
            have h6 := abs_nonneg (phase h a h' a' x)
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            nlinarith
        _ ≤ _ := setIntegral_le_integral i1 (.of_forall fun x =>
            mul_nonneg (sq_nonneg _) (by have := (psi_mem (phase h a h' a' x)).1; linarith))
    nlinarith

end OracleCount.RegularSecond.LineFormula
