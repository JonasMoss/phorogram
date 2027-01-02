module

public import RegularSecond.LineFormula.Domain

/-! # The phase between two grids

Two grids of nearly equal widths drift past each other with phase $\theta(x)=(x-a')/h'-(x-a)/h$. In
a bin of the first, the squared lengths of the pieces cut out by the second add up to about
$h^2\psi(\theta)$, where $\psi(t)=1-2\{t\}(1-\{t\})$ has mean 2/3. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

variable {h a h' a' : ℝ} {i : ℤ} {s t x : ℝ}

/-- {t}(1-{t}) -/
def bump (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t)

/-- $1-2\{t\}(1-\{t\})$ -/
def psi (t : ℝ) : ℝ := 1 - 2 * bump t

theorem le_bump (k : ℤ) (t : ℝ) : (t - k) * (k + 1 - t) ≤ bump t := by
  have h1 := Int.fract_nonneg t
  have h2 := (Int.fract_lt_one t).le
  have h3 := Int.self_sub_floor t
  set m := ⌊t⌋
  have e : t = m + Int.fract t := by linarith
  set u := Int.fract t
  have e1 : (t - k) * (k + 1 - t) = (m + u - k) * (k + 1 - (m + u)) := by rw [e]
  rw [bump, e1]
  change _ ≤ u * (1 - u)
  rcases lt_trichotomy m k with h | rfl | h
  · have : (m:ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr h2)]
  · nlinarith
  · have : (k:ℝ) + 1 ≤ m := by exact_mod_cast h
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr h2)]

theorem bump_eq (t : ℝ) (k : ℤ) (h1 : (k:ℝ) ≤ t) (h2 : t ≤ k + 1) : bump t = (t - k) * (k + 1 - t) := by
  refine le_antisymm ?_ (le_bump k t)
  rcases h2.eq_or_lt with h | h
  · have : Int.fract t = 0 := by
      rw [h, show (k:ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
    rw [bump, this, h]; simp
  · have : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨h1, h⟩
    rw [bump, ← Int.self_sub_floor t, this]; apply le_of_eq; ring

theorem bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  mul_nonneg (Int.fract_nonneg t) (by linarith [Int.fract_lt_one t])

theorem bump_le (t : ℝ) : bump t ≤ 1 / 4 := by
  unfold bump; nlinarith [sq_nonneg (Int.fract t - 1 / 2)]

theorem psi_mem (t : ℝ) : 1 / 2 ≤ psi t ∧ psi t ≤ 1 := by
  have := bump_nonneg t; have := bump_le t; unfold psi; constructor <;> linarith

theorem bump_close (s t : ℝ) : |bump s - bump t| ≤ |s - t| * (1 + |s - t|) := by
  have key (s t : ℝ) : bump t - |s - t| * (1 + |s - t|) ≤ bump s := by
    refine le_trans ?_ (le_bump ⌊t⌋ s)
    have h1 := Int.fract_nonneg t
    have h2 := (Int.fract_lt_one t).le
    have h3 := Int.self_sub_floor t
    have h4 := bump_eq t ⌊t⌋ (by linarith) (by linarith)
    rw [h4]
    set m := (⌊t⌋:ℝ)
    set u := Int.fract t
    rcases abs_cases (s - t) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] <;> nlinarith
  have h1 := key s t
  have h2 := key t s
  rw [abs_sub_comm t s] at h2
  rw [abs_le]; constructor <;> linarith

theorem psi_close (s t : ℝ) : |psi s - psi t| ≤ 2 * (|s - t| * (1 + |s - t|)) := by
  have := bump_close s t
  rw [show psi s - psi t = -(2 * (bump s - bump t)) by unfold psi; ring, abs_neg, abs_mul]
  norm_num; linarith

theorem psi_neg (t : ℝ) : psi (-t) = psi t := by
  have h1 := Int.fract_nonneg t
  have h2 := (Int.fract_lt_one t).le
  have h3 := Int.self_sub_floor t
  rw [psi, psi, bump_eq t ⌊t⌋ (by linarith) (by linarith),
    bump_eq (-t) (-⌊t⌋ - 1) (by push_cast; linarith) (by push_cast; linarith)]
  push_cast; ring

theorem psi_sub_int (t : ℝ) (k : ℤ) : psi (t - k) = psi t := by
  unfold psi bump; rw [Int.fract_sub_intCast]

theorem measurable_psi : Measurable psi := by
  have : Measurable (fun t : ℝ => Int.fract t) := measurable_fract
  unfold psi bump; fun_prop

/-- The phase between two grids. -/
def phase (h a h' a' x : ℝ) : ℝ := (x - a') / h' - (x - a) / h

/-- The length of the common part of the two bins at x. -/
def common (h a h' a' x : ℝ) : ℝ :=
  volume.real (cell h a (bin h a x) ∩ cell h' a' (bin h' a' x))

theorem common_nonneg : 0 ≤ common h a h' a' x := measureReal_nonneg

theorem common_le (hh : 0 < h) : common h a h' a' x ≤ h :=
  (measureReal_mono inter_subset_left (volume_cell_ne_top _)).trans_eq (volume_cell hh _)

/-- The common part, as a function of the two indices. -/
def commonAt (h a h' a' : ℝ) (p : ℤ × ℤ) : ℝ := volume.real (cell h a p.1 ∩ cell h' a' p.2)

theorem measurable_common : Measurable (common h a h' a') := by
  have h1 : Measurable (commonAt h a h' a') := by
    intro s _
    exact MeasurableSet.of_discrete
  have h2 : Measurable fun x => (bin h a x, bin h' a' x) :=
    (measurable_bin h a).prodMk (measurable_bin h' a')
  have h3 : common h a h' a' = commonAt h a h' a' ∘ fun x => (bin h a x, bin h' a' x) := by
    ext x; rfl
  rw [h3]
  exact h1.comp h2

/-- The arithmetic behind `cell_common`. -/
theorem pieces_alg {h e τ A D r : ℝ} (hh : 0 < h) (he0 : 0 ≤ e) (he : e ≤ 1 / 4) (t0 : 0 ≤ τ)
    (t1 : τ ≤ 1) (eA : |A - (1 - τ) * h| ≤ e * h) (eD : h - 2 * (e * h) ≤ D) (Dh : D ≤ h)
    (r3 : 0 ≤ r) (r4 : r ≤ h * (h - D)) :
    |A ^ 2 + (D - A) ^ 2 + r - h ^ 2 * (1 - 2 * (τ * (1 - τ)))| ≤ 20 * e * h ^ 2 := by
  obtain ⟨g, rfl⟩ : ∃ g, A = (1 - τ) * h + g := ⟨A - (1 - τ) * h, by ring⟩
  obtain ⟨w, rfl⟩ : ∃ w, D = h - w := ⟨h - D, by ring⟩
  rw [add_sub_cancel_left] at eA
  obtain ⟨g1, g2⟩ := abs_le.mp eA
  have w0 : 0 ≤ w := by linarith
  have w1 : w ≤ 2 * (e * h) := by linarith
  have key : ((1 - τ) * h + g) ^ 2 + (h - w - ((1 - τ) * h + g)) ^ 2 + r -
      h ^ 2 * (1 - 2 * (τ * (1 - τ))) =
      2 * ((1 - τ) * h) * g + g ^ 2 - 2 * (τ * h) * (w + g) + (w + g) ^ 2 + r := by ring
  rw [key]
  have E0 : 0 ≤ e * h := by positivity
  have E1 : e * h ≤ h / 4 := by nlinarith
  have hτ : 0 ≤ (1 - τ) * h := mul_nonneg (by linarith) hh.le
  have hτ' : (1 - τ) * h ≤ h := by nlinarith
  have hτ2 : τ * h ≤ h := by nlinarith
  have b1 : |2 * ((1 - τ) * h) * g| ≤ 2 * h * (e * h) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) eA (abs_nonneg _) (by linarith)
  have b2 : |2 * (τ * h) * (w + g)| ≤ 2 * h * (3 * (e * h)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have b3 : g ^ 2 ≤ (e * h) * (h / 4) := by
    rw [← sq_abs, sq]; exact mul_le_mul eA (eA.trans E1) (abs_nonneg _) E0
  have b4 : (w + g) ^ 2 ≤ (3 * (e * h)) * (3 * (h / 4)) := by
    have : |w + g| ≤ 3 * (e * h) := by rw [abs_le]; constructor <;> linarith
    rw [← sq_abs, sq]; exact mul_le_mul this (by linarith) (abs_nonneg _) (by linarith)
  have b5 : r ≤ h * (2 * (e * h)) := r4.trans (by gcongr; linarith)
  obtain ⟨c1, c2⟩ := abs_le.mp b1
  obtain ⟨c3, c4⟩ := abs_le.mp b2
  have e1 : 20 * e * h ^ 2 = 20 * (h * (e * h)) := by ring
  have p : 0 ≤ h * (e * h) := by positivity
  rw [e1, abs_le]
  constructor <;> nlinarith [sq_nonneg g, sq_nonneg (w + g)]

/-- The pieces of one bin. -/
theorem cell_common (hh : 0 < h) (hh' : 0 < h') {e : ℝ} (he : e ≤ 1 / 4) (h1 : |h' - h| ≤ e * h)
    (i : ℤ) : |(∫ x in cell h a i, common h a h' a' x) - h ^ 2 * psi ((a + i * h - a') / h')| ≤
      20 * e * h ^ 2 := by
  have he0 : 0 ≤ e := by
    have := (abs_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left this hh
  obtain ⟨d1, d2⟩ := abs_le.mp h1
  set c := a + i * h with hc
  set k := ⌊(c - a') / h'⌋ with hk
  set τ := Int.fract ((c - a') / h') with hτ
  have t0 : 0 ≤ τ := Int.fract_nonneg _
  have t1 : τ < 1 := Int.fract_lt_one _
  have ec : c = a' + (k + τ) * h' := by
    have : (k:ℝ) + τ = (c - a') / h' := Int.floor_add_fract _
    rw [this]; field_simp; ring
  have hcell : cell h a i = Ioc c (c + h) := by rw [cell, hc]; congr 1; ring
  -- the first two pieces
  set A := min h ((1 - τ) * h') with hA
  set D := min h ((2 - τ) * h') with hD
  have a1 : (1 - τ) * h' ≤ (2 - τ) * h' := by nlinarith
  have A0 : 0 ≤ A := le_min hh.le (mul_nonneg (by linarith) hh'.le)
  have AD : A ≤ D := min_le_min le_rfl a1
  have Dh : D ≤ h := min_le_left _ _
  have eA : |A - (1 - τ) * h| ≤ e * h := by
    rw [abs_le]
    constructor
    · have : (1 - τ) * h - e * h ≤ A := le_min (by nlinarith) (by nlinarith)
      linarith
    · have := min_le_right h ((1 - τ) * h')
      nlinarith
  have eD : h - 2 * (e * h) ≤ D := le_min (by nlinarith) (by nlinarith)
  have p1 : Ioc c (c + A) = cell h a i ∩ cell h' a' k := by
    rw [hcell, cell, Ioc_inter_Ioc]
    congr 1
    · exact (max_eq_left (by rw [ec]; nlinarith)).symm
    · refine (min_add_add_left c h ((1 - τ) * h')).symm.trans (congrArg _ ?_); rw [ec]; ring
  have p2 : Ioc (c + A) (c + D) = cell h a i ∩ cell h' a' (k + 1) := by
    rcases le_or_gt h ((1 - τ) * h') with hcase | hcase
    · have e1 : A = h := min_eq_left hcase
      have e2 : D = h := le_antisymm Dh (e1 ▸ AD)
      rw [e1, e2, Ioc_self, eq_comm, ← Set.disjoint_iff_inter_eq_empty, hcell, cell]
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have h2 := hx.2; have h3 := hx'.1
      rw [ec] at h2; push_cast at h3; nlinarith
    · have e1 : A = (1 - τ) * h' := min_eq_right hcase.le
      rw [hcell, cell, Ioc_inter_Ioc]
      congr 1
      · rw [e1]
        have e3 : c + (1 - τ) * h' = a' + ((k + 1 : ℤ) : ℝ) * h' := by rw [ec]; push_cast; ring
        rw [e3]
        exact (max_eq_right (by rw [← e3]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - τ) hh'.le])).symm
      · refine (min_add_add_left c h ((2 - τ) * h')).symm.trans (congrArg _ ?_)
        rw [ec]; push_cast; ring
  have q (k' : ℤ) (l r : ℝ) (hlr : l ≤ r) (p : Ioc l r = cell h a i ∩ cell h' a' k') :
      ∫ x in Ioc l r, common h a h' a' x = (r - l) ^ 2 := by
    have : EqOn (common h a h' a') (fun _ => r - l) (Ioc l r) := fun x hx => by
      rw [p] at hx
      simp only [common]
      rw [(bin_eq_iff hh).mpr hx.1, (bin_eq_iff hh').mpr hx.2, ← p, Real.volume_real_Ioc_of_le hlr]
    rw [setIntegral_congr_fun measurableSet_Ioc this, setIntegral_const,
      Real.volume_real_Ioc_of_le hlr, smul_eq_mul]; ring
  have int (l r : ℝ) : IntegrableOn (common h a h' a') (Ioc l r) := by
    refine Measure.integrableOn_of_bounded (M := h) measure_Ioc_lt_top.ne
      measurable_common.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg common_nonneg]; exact common_le hh
  have r1 := q k c (c + A) (by linarith) p1
  have r2 := q (k + 1) (c + A) (c + D) (by linarith) p2
  have r3 : 0 ≤ ∫ x in Ioc (c + D) (c + h), common h a h' a' x :=
    integral_nonneg fun _ => common_nonneg
  have r4 : ∫ x in Ioc (c + D) (c + h), common h a h' a' x ≤ h * (h - D) := by
    calc _ ≤ ∫ _ in Ioc (c + D) (c + h), h := setIntegral_mono (int _ _)
          (integrableOn_const measure_Ioc_lt_top.ne) fun x => common_le hh
      _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
  have total : ∫ x in cell h a i, common h a h' a' x = A ^ 2 + (D - A) ^ 2 +
      ∫ x in Ioc (c + D) (c + h), common h a h' a' x := by
    have ii (l r : ℝ) (hlr : l ≤ r) : IntervalIntegrable (common h a h' a') volume l r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr (int l r)
    rw [hcell, ← intervalIntegral.integral_of_le (by linarith : c ≤ c + h),
      ← intervalIntegral.integral_add_adjacent_intervals (ii c (c + A) (by linarith))
        (ii (c + A) (c + h) (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals (ii (c + A) (c + D) (by linarith))
        (ii (c + D) (c + h) (by linarith)), intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      r1, r2]
    ring
  rw [total]
  exact pieces_alg hh he0 he t0 t1.le eA eD Dh r3 r4

end OracleCount.RegularSecond.LineFormula
