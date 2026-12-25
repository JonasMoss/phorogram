module

public import RegularSecond.Sharp.Select

/-! # The bias hardly depends on the phase

For a bump with slope at most b and slope of Lipschitz constant l, half a bin changes the
integrated squared bin mass by at most $\frac12blh^4$ times the length of the bump. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {g g' : ℝ → ℝ} {h a b l c d : ℝ}

/-- The integral of g times its bin mass. -/
def binSq (g : ℝ → ℝ) (h a : ℝ) : ℝ := ∫ x, g x * ∫ y, g y * eqb h a x y

/-- Twice the variance within bins. -/
def spread (g : ℝ → ℝ) (h a : ℝ) : ℝ := ∫ x, ∫ y, (g x - g y) ^ 2 * eqb h a x y

theorem integral_eqb (hh : 0 < h) (a x : ℝ) : ∫ y, eqb h a x y = h := by
  have h1 : (fun y => eqb h a x y) = (cell h a (bin h a x)).indicator 1 := by
    ext y
    by_cases hy : bin h a y = bin h a x
    · rw [indicator_of_mem ((bin_eq_iff hh).mp hy), eqb, ite_eq_left hy.symm]; rfl
    · rw [indicator_of_notMem (fun h' => hy ((bin_eq_iff hh).mpr h')), eqb,
        ite_eq_right (Ne.symm hy)]
  rw [h1, integral_indicator_one (measurableSet_cell _ _ _), volume_cell hh]

theorem integrable_eqb (hh : 0 < h) (a x : ℝ) : Integrable fun y => eqb h a x y := by
  by_contra h1
  have := integral_eqb hh a x
  rw [integral_undef h1] at this
  linarith

theorem integrable_mul_eqb (hg : Integrable g) (h a x : ℝ) :
    Integrable fun y => g y * eqb h a x y :=
  integrable_mul_bdd hg (measurable_eqb' h a x) (B := 1) fun y => by
    rw [abs_of_nonneg (eqb_nonneg _ _ _ _)]; exact eqb_le _ _ _ _

theorem abs_bin_mass_le (hg : Integrable g) (h a x : ℝ) :
    |∫ y, g y * eqb h a x y| ≤ ∫ y, |g y| := by
  refine abs_integral_le_integral_abs.trans (integral_mono (integrable_mul_eqb hg h a x).abs
    hg.abs fun y => ?_)
  simp only [abs_mul, abs_of_nonneg (eqb_nonneg h a x y)]
  exact mul_le_of_le_one_right (abs_nonneg _) (eqb_le _ _ _ _)

theorem integrable_binSq (hh : 0 < h) (hg : Integrable g) (a : ℝ) :
    Integrable fun x => g x * ∫ y, g y * eqb h a x y := by
  simp only [← mass_bin hh]
  refine integrable_mul_bdd hg (measurable_step h a _) (B := ∫ y, |g y|) fun x => ?_
  rw [mass_bin hh]; exact abs_bin_mass_le hg h a x

/-- The average over bins keeps the integral. -/
theorem integral_smooth (hh : 0 < h) (hg : Integrable g) (a : ℝ) :
    Integrable (fun x => ∫ y, g y * eqb h a x y) ∧
      ∫ x, ∫ y, g y * eqb h a x y = h * ∫ y, g y := by
  have h1 : (fun x => ∫ y, g y * eqb h a x y) = fun x => h * avg g h a x := by
    ext x; rw [← mass_bin hh, avg]; field_simp
  rw [h1, integral_const_mul, integral_avg hh hg]
  exact ⟨(integrable_avg hh hg).const_mul h, rfl⟩

theorem spread_inner (hh : 0 < h) (hg : Integrable g) (hg2 : Integrable fun x => g x ^ 2)
    (a x : ℝ) : ∫ y, (g x - g y) ^ 2 * eqb h a x y =
      h * g x ^ 2 - 2 * (g x * ∫ y, g y * eqb h a x y) + ∫ y, g y ^ 2 * eqb h a x y := by
  have i1 := (integrable_eqb hh a x).const_mul (g x ^ 2)
  have i2 := (integrable_mul_eqb hg h a x).const_mul (2 * g x)
  have i3 := integrable_mul_eqb hg2 h a x
  have e (y : ℝ) : (g x - g y) ^ 2 * eqb h a x y =
      g x ^ 2 * eqb h a x y - 2 * g x * (g y * eqb h a x y) + g y ^ 2 * eqb h a x y := by ring
  simp only [e]
  rw [integral_add (f := fun y => g x ^ 2 * eqb h a x y - 2 * g x * (g y * eqb h a x y))
    (i1.sub i2) i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_eqb hh]
  ring

theorem spread_eq (hh : 0 < h) (hg : Integrable g) (hg2 : Integrable fun x => g x ^ 2) (a : ℝ) :
    Integrable (fun x => ∫ y, (g x - g y) ^ 2 * eqb h a x y) ∧
      spread g h a = 2 * h * (∫ x, g x ^ 2) - 2 * binSq g h a := by
  have i1 := hg2.const_mul h
  have i2 := (integrable_binSq hh hg a).const_mul 2
  obtain ⟨i3, e3⟩ := integral_smooth hh hg2 a
  simp only [spread, spread_inner hh hg hg2]
  refine ⟨(i1.sub i2).add i3, ?_⟩
  rw [integral_add (f := fun x => h * g x ^ 2 - 2 * (g x * ∫ y, g y * eqb h a x y)) (i1.sub i2) i3,
    integral_sub i1 i2, integral_const_mul, integral_const_mul, e3, binSq]
  ring

theorem eqb_shift (h a s x y : ℝ) : eqb h (a - s) (x - s) (y - s) = eqb h a x y := by
  unfold eqb bin; rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

theorem binSq_shift (g : ℝ → ℝ) (h a s : ℝ) :
    binSq g h (a - s) = binSq (fun y => g (y - s)) h a := by
  rw [binSq, ← integral_sub_right_eq_self (fun x => g x * ∫ y, g y * eqb h (a - s) x y) s]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [← integral_sub_right_eq_self (fun y => g y * eqb h (a - s) (x - s) y) s]
  simp only [eqb_shift]

/-- **The change of the squared bin masses under half a shift.** -/
theorem binSq_drift (hh : 0 < h) (hb : 0 ≤ b) (hl : 0 ≤ l) (hcd : c ≤ d)
    (hd : ∀ x, HasDerivAt g (g' x) x)
    (h1 : ∀ x, |g' x| ≤ b) (h2 : ∀ x y, |g' x - g' y| ≤ l * |x - y|)
    (h0 : ∀ x ∉ Icc c d, g x = 0) (hg : Integrable g) (hg2 : Integrable fun x => g x ^ 2) (a : ℝ) :
    binSq g h a - binSq g h (a - h / 2) ≤ b * l * h ^ 4 * (d - c + 3 * h) / 2 := by
  set k : ℝ → ℝ := fun y => g (y - h / 2) with hk
  have hk1 : Integrable k := hg.comp_sub_right (h / 2)
  have hk2 : Integrable fun x => k x ^ 2 := hg2.comp_sub_right (h / 2)
  obtain ⟨i1, e1⟩ := spread_eq hh hg hg2 a
  obtain ⟨i2, e2⟩ := spread_eq hh hk1 hk2 a
  have e3 : ∫ x, k x ^ 2 = ∫ x, g x ^ 2 :=
    integral_sub_right_eq_self (fun x => g x ^ 2) (h / 2)
  rw [binSq_shift, ← hk]
  have e4 : binSq g h a - binSq k h a = (spread k h a - spread g h a) / 2 := by
    rw [e1, e2, e3]; ring
  rw [e4]
  have lip (x y : ℝ) : |g x - g y| ≤ b * |x - y| := by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => h1 z) (mem_univ y) (mem_univ x)
    simpa using this
  have lip2 (x y : ℝ) : |(g x - k x) - (g y - k y)| ≤ l * (h / 2) * |x - y| := by
    have hd2 (z : ℝ) : HasDerivAt (fun z => g z - k z) (g' z - g' (z - h / 2)) z :=
      (hd z).sub (by simpa using (hd (z - h / 2)).comp_sub_const z (h / 2))
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => g z - k z)
      (C := l * (h / 2)) (fun z _ => (hd2 z).hasDerivWithinAt) (fun z _ => ?_)
      (mem_univ y) (mem_univ x)
    · simpa using this
    · refine (h2 _ _).trans_eq ?_
      rw [sub_sub_cancel, abs_of_pos (by positivity)]
  -- pointwise comparison inside a bin
  have pt (x y : ℝ) : (k x - k y) ^ 2 * eqb h a x y ≤ (g x - g y) ^ 2 * eqb h a x y +
      (Icc (c - h) (d + 2 * h)).indicator (fun _ => b * l * h ^ 3) x * eqb h a x y := by
    by_cases hxy : bin h a x = bin h a y
    swap
    · simp [eqb, hxy]
    have hlt : |x - y| < h := by
      have h3 := (bin_eq_iff hh).mp hxy
      have h4 := (bin_eq_iff (h := h) (a := a) (x := y) hh).mp rfl
      rw [cell, mem_Ioc] at h3 h4
      rw [abs_lt]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    have e5 : eqb h a x y = 1 := by simp [eqb, hxy]
    rw [e5, mul_one, mul_one, mul_one]
    by_cases hx : x ∈ Icc (c - h) (d + 2 * h)
    · rw [indicator_of_mem hx]
      have a1 := (lip x y).trans (mul_le_mul_of_nonneg_left hlt.le hb)
      have a2 := (lip (x - h / 2) (y - h / 2)).trans
        (mul_le_mul_of_nonneg_left (by simpa using hlt.le) hb)
      have a3 := (lip2 x y).trans (mul_le_mul_of_nonneg_left hlt.le (by positivity))
      have a4 : |(k x - k y) - (g x - g y)| ≤ l * (h / 2) * h := by
        rw [abs_sub_comm]; convert a3 using 2; ring
      have a5 : |(k x - k y) + (g x - g y)| ≤ 2 * (b * h) := by
        refine (abs_add_le _ _).trans ?_
        simp only [hk] at a2 ⊢; linarith
      have a6 : (k x - k y) ^ 2 - (g x - g y) ^ 2 ≤ l * (h / 2) * h * (2 * (b * h)) := by
        rw [show (k x - k y) ^ 2 - (g x - g y) ^ 2 =
          ((k x - k y) - (g x - g y)) * ((k x - k y) + (g x - g y)) by ring]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul a4 a5 (abs_nonneg _) (by positivity)
      linarith
    · rw [indicator_of_notMem hx, add_zero]
      have hz (z : ℝ) (hz : z ∉ Icc c d) := h0 z hz
      rw [abs_lt] at hlt
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      have b1 : x ∉ Icc c d := fun h' => by rcases hx with hx | hx <;> linarith [h'.1, h'.2]
      have b2 : y ∉ Icc c d := fun h' => by rcases hx with hx | hx <;> linarith [h'.1, h'.2]
      have b3 : x - h / 2 ∉ Icc c d := fun h' => by rcases hx with hx | hx <;> linarith [h'.1, h'.2]
      have b4 : y - h / 2 ∉ Icc c d := fun h' => by rcases hx with hx | hx <;> linarith [h'.1, h'.2]
      simp [hk, h0 _ b1, h0 _ b2, h0 _ b3, h0 _ b4]
  have inner (u : ℝ → ℝ) (hu : Integrable u) (hu2 : Integrable fun x => u x ^ 2) (x : ℝ) :
      Integrable fun y => (u x - u y) ^ 2 * eqb h a x y := by
    have := (((integrable_eqb hh a x).const_mul (u x ^ 2)).sub
      ((integrable_mul_eqb hu h a x).const_mul (2 * u x))).add (integrable_mul_eqb hu2 h a x)
    refine this.congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have i4 : Integrable ((Icc (c - h) (d + 2 * h)).indicator fun _ => b * l * h ^ 3 * h) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have key : spread k h a ≤ ∫ x, ((∫ y, (g x - g y) ^ 2 * eqb h a x y) +
      (Icc (c - h) (d + 2 * h)).indicator (fun _ => b * l * h ^ 3 * h) x) := by
    refine integral_mono i2 (i1.add i4) fun x => ?_
    have := integral_mono (inner k hk1 hk2 x) ((inner g hg hg2 x).add
      ((integrable_eqb hh a x).const_mul _)) (pt x)
    simp only [Pi.add_apply] at this ⊢
    rw [integral_add (inner g hg hg2 x) ((integrable_eqb hh a x).const_mul _), integral_const_mul,
      integral_eqb hh] at this
    refine this.trans_eq ?_
    congr 1
    by_cases hx : x ∈ Icc (c - h) (d + 2 * h) <;> simp [hx]
  rw [integral_add i1 i4, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at key
  change _ ≤ spread g h a + _ at key
  have : (d + 2 * h - (c - h)) * (b * l * h ^ 3 * h) = b * l * h ^ 4 * (d - c + 3 * h) := by ring
  linarith

end OracleCount.RegularSecond
