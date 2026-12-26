module

public import RegularSecond.LineFormula.Phase
public import LineSlope.Basic

/-! # The overlap of two grids

$T=\int f(x)P(I(x)\cap I'(x))dx$, with I(x) and I'(x) the bins at x, is the sum of the squared
masses of the common pieces. For fine grids T/h is about $\int f^2\psi(\theta)$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

variable {f : ℝ → ℝ} {h a h' a' : ℝ}

/-- The mass of the common piece of two bins. -/
def pieceMass (f : ℝ → ℝ) (h a h' a' : ℝ) (p : ℤ × ℤ) : ℝ :=
  ∫ y in cell h a p.1 ∩ cell h' a' p.2, f y

/-- P(I(x) ∩ I'(x)) -/
def cmass (f : ℝ → ℝ) (h a h' a' x : ℝ) : ℝ := pieceMass f h a h' a' (bin h a x, bin h' a' x)

/-- The sum of the squared masses of the common pieces. -/
def ovl (f : ℝ → ℝ) (h a h' a' : ℝ) : ℝ := ∫ x, f x * cmass f h a h' a' x

theorem measurable_two (u : ℤ × ℤ → ℝ) : Measurable fun x => u (bin h a x, bin h' a' x) := by
  have h1 : Measurable u := by
    intro s _
    exact MeasurableSet.of_discrete
  exact h1.comp ((measurable_bin h a).prodMk (measurable_bin h' a'))

theorem measurable_cmass : Measurable (cmass f h a h' a') := measurable_two _

theorem measurableSet_inter_cell (p : ℤ × ℤ) : MeasurableSet (cell h a p.1 ∩ cell h' a' p.2) :=
  (measurableSet_cell _ _ _).inter (measurableSet_cell _ _ _)

/-- Cauchy–Schwarz, for an integrand bounded by a product. -/
theorem abs_int_le {g u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (h : ∀ x, |g x| ≤ |u x| * |v x|) : |∫ x, g x| ≤ √(∫ x, u x ^ 2) * √(∫ x, v x ^ 2) := by
  have h1 := LineSlope.cauchy_line hu.norm hv.norm
  simp only [Real.norm_eq_abs, sq_abs] at h1
  refine le_trans ?_ ((le_abs_self _).trans h1)
  have hi : Integrable fun x => |u x| * |v x| := hu.norm.integrable_mul hv.norm
  have h2 : ‖∫ x, g x‖ ≤ ∫ x, |u x| * |v x| := norm_integral_le_of_norm_le hi (.of_forall h)
  exact h2

variable (hf : WeakDensity f)
include hf

theorem pieceMass_mem (p : ℤ × ℤ) : 0 ≤ pieceMass f h a h' a' p ∧ pieceMass f h a h' a' p ≤ 1 :=
  ⟨setIntegral_nonneg (measurableSet_inter_cell p) fun x _ => hf.nonneg x, by
    rw [← hf.mass]
    exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)⟩

theorem ovl_int : Integrable fun x => f x * cmass f h a h' a' x := by
  refine hf.integrable.mul_bdd (c := 1) measurable_cmass.aestronglyMeasurable (.of_forall fun x => ?_)
  have := pieceMass_mem (h := h) (a := a) (h' := h') (a' := a') hf (bin h a x, bin h' a' x)
  rw [cmass, Real.norm_of_nonneg this.1]; exact this.2

/-- The root mean square deviation in the bin at x. -/
def rough (f : ℝ → ℝ) (h a x : ℝ) : ℝ :=
  √((∫ y in cell h a (bin h a x), (f y - avg f h a y) ^ 2) / h)

omit hf in
theorem rough_sq (hh : 0 < h) (x : ℝ) : rough f h a x ^ 2 =
    (∫ y in cell h a (bin h a x), (f y - avg f h a y) ^ 2) / h :=
  sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hh.le)

theorem rough_facts (hh : 0 < h) : MemLp (rough f h a) 2 volume ∧
    ∫ x, rough f h a x ^ 2 = bias f h a := by
  have hi : Integrable fun x => (f x - avg f h a x) ^ 2 :=
    (hf.sq.sub (memLp_avg hh hf.sq)).integrable_sq
  have s := hasSum_cells (a := a) hh hi
  let G (j : ℤ) : ℝ := √((∫ y in cell h a j, (f y - avg f h a y) ^ 2) / h)
  have eG (j) : G j ^ 2 = (∫ y in cell h a j, (f y - avg f h a y) ^ 2) / h :=
    sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hh.le)
  have m : MemLp (rough f h a) 2 volume := memLp_step (G := G) hh (by
    simp_rw [eG]; exact s.summable.div_const h)
  refine ⟨m, ?_⟩
  have s2 := hasSum_cells (a := a) hh m.integrable_sq
  refine s2.unique ?_
  rw [bias]
  convert s using 1
  ext j
  have : EqOn (fun x => rough f h a x ^ 2) (fun _ => G j ^ 2) (cell h a j) := fun x hx => by
    simp only [rough, G, (bin_eq_iff hh).mpr hx]
  rw [setIntegral_congr_fun (measurableSet_cell h a j) this, setIntegral_const_cell hh, eG]
  field_simp

/-- The mass of a piece against its length. -/
theorem cmass_close (hh : 0 < h) (x : ℝ) :
    |cmass f h a h' a' x - avg f h a x * common h a h' a' x| ≤ h * rough f h a x := by
  set i := bin h a x
  set K := cell h a i ∩ cell h' a' (bin h' a' x)
  have hK : K ⊆ cell h a i := inter_subset_left
  have hKfin : volume K ≠ ⊤ := measure_ne_top_of_subset hK (volume_cell_ne_top i)
  have := finite_cell h a i
  have m1 : MemLp (fun y => f y - avg f h a y) 2 volume := hf.sq.sub (memLp_avg hh hf.sq)
  have e1 : cmass f h a h' a' x - avg f h a x * common h a h' a' x =
      ∫ y in K, (f y - avg f h a y) := by
    rw [integral_sub hf.integrable.integrableOn (integrable_avg hh hf.integrable).integrableOn]
    have : EqOn (avg f h a) (fun _ => avg f h a x) K := fun y hy => by
      simp only [avg, (bin_eq_iff hh).mpr (hK hy)]; rfl
    rw [setIntegral_congr_fun ((measurableSet_cell _ _ _).inter (measurableSet_cell _ _ _)) this,
      setIntegral_const, smul_eq_mul, mul_comm (volume.real K)]
    rfl
  have h1 := sq_setIntegral_le (S := K) (μ := volume) hKfin (m1.restrict _)
  have h2 : volume.real K ≤ h :=
    (measureReal_mono hK (volume_cell_ne_top i)).trans_eq (volume_cell hh i)
  have h3 : ∫ y in K, (f y - avg f h a y) ^ 2 ≤ ∫ y in cell h a i, (f y - avg f h a y) ^ 2 :=
    setIntegral_mono_set m1.integrable_sq.integrableOn (.of_forall fun _ => sq_nonneg _)
      hK.eventuallySubset
  rw [e1]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hh.le (sqrt_nonneg _))
  rw [mul_pow, rough_sq hh]
  calc _ ≤ volume.real K * ∫ y in K, (f y - avg f h a y) ^ 2 := h1
    _ ≤ h * ∫ y in cell h a i, (f y - avg f h a y) ^ 2 :=
        mul_le_mul h2 h3 (integral_nonneg fun _ => sq_nonneg _) hh.le
    _ = _ := by simp only [i]; field_simp

omit hf in
theorem measurable_psi_phase : Measurable fun x => psi (phase h a h' a' x) :=
  measurable_psi.comp (by unfold phase; fun_prop)

/-- Replacing f² by the squared bin averages. -/
theorem sq_replace (hh : 0 < h) (w : ℝ → ℝ) (hw : ∀ x, |w x| ≤ 1) (hwm : Measurable w) :
    |(∫ x, avg f h a x ^ 2 * w x) - ∫ x, f x ^ 2 * w x| ≤
      2 * (√(∫ x, f x ^ 2) * √(bias f h a)) := by
  have ma := memLp_avg (a := a) hh hf.sq
  have md : MemLp (fun x => f x - avg f h a x) 2 volume := hf.sq.sub ma
  have ib {g : ℝ → ℝ} (hg : Integrable g) : Integrable fun x => g x * w x :=
    hg.mul_bdd (c := 1) hwm.aestronglyMeasurable (.of_forall hw)
  have i1 : Integrable fun x => avg f h a x * (avg f h a x - f x) * w x :=
    ib (ma.integrable_mul (ma.sub hf.sq))
  have i2 : Integrable fun x => f x * (avg f h a x - f x) * w x :=
    ib (hf.sq.integrable_mul (ma.sub hf.sq))
  rw [← integral_sub (ib ma.integrable_sq) (ib hf.sq.integrable_sq)]
  have e : ∀ x, avg f h a x ^ 2 * w x - f x ^ 2 * w x =
      avg f h a x * (avg f h a x - f x) * w x + f x * (avg f h a x - f x) * w x := fun x => by ring
  simp_rw [e]
  rw [integral_add i1 i2]
  have hb (u : ℝ → ℝ) (x : ℝ) : |u x * (avg f h a x - f x) * w x| ≤ |u x| * |f x - avg f h a x| := by
    rw [abs_mul, abs_mul, abs_sub_comm (f x)]
    exact mul_le_of_le_one_right (by positivity) (hw x)
  have h1 := abs_int_le ma md (hb _)
  have h2 := abs_int_le hf.sq md (hb _)
  have h3 : √(∫ x, avg f h a x ^ 2) ≤ √(∫ x, f x ^ 2) := sqrt_le_sqrt (integral_avg_sq_le hh hf.sq)
  have h4 : √(∫ x, avg f h a x ^ 2) * √(bias f h a) ≤ √(∫ x, f x ^ 2) * √(bias f h a) := by gcongr
  refine (abs_add_le _ _).trans ?_
  unfold bias at *
  linarith

/-- **The overlap** in terms of the phase. -/
theorem ovl_main (hh : 0 < h) (hh' : 0 < h') {e : ℝ} (he : e ≤ 1 / 4) (h1 : |h' - h| ≤ e * h) :
    |ovl f h a h' a' / h - ∫ x, f x ^ 2 * psi (phase h a h' a' x)| ≤
      4 * (√(∫ x, f x ^ 2) * √(bias f h a)) + 30 * e * ∫ x, f x ^ 2 := by
  have he0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) hh
  have ma := memLp_avg (a := a) hh hf.sq
  have md : MemLp (fun x => f x - avg f h a x) 2 volume := hf.sq.sub ma
  obtain ⟨mr, er⟩ := rough_facts (a := a) hf hh
  let w (x : ℝ) := common h a h' a' x / h
  have w0 (x) : 0 ≤ w x := div_nonneg common_nonneg hh.le
  have w1 (x) : w x ≤ 1 := (div_le_one hh).mpr (common_le hh)
  have wa (x) : |w x| ≤ 1 := by rw [abs_of_nonneg (w0 x)]; exact w1 x
  have wm : Measurable w := measurable_common.div_const h
  have pm := measurable_psi_phase (h := h) (a := a) (h' := h') (a' := a')
  have pa (x) : |psi (phase h a h' a' x)| ≤ 1 := by
    obtain ⟨h2, h3⟩ := psi_mem (phase h a h' a' x)
    rw [abs_le]; constructor <;> linarith
  have ib {g w : ℝ → ℝ} (hg : Integrable g) (hw : ∀ x, |w x| ≤ 1) (hwm : Measurable w) :
      Integrable fun x => g x * w x :=
    hg.mul_bdd (c := 1) hwm.aestronglyMeasurable (.of_forall hw)
  have i0 : Integrable fun x => f x * avg f h a x * w x := by
    have : Integrable fun x => f x * avg f h a x := hf.sq.integrable_mul ma
    exact ib this wa wm
  -- step 1
  have s1 : |ovl f h a h' a' / h - ∫ x, f x * avg f h a x * w x| ≤
      √(∫ x, f x ^ 2) * √(bias f h a) := by
    rw [ovl, ← integral_div, ← integral_sub ((ovl_int hf).div_const h) i0, ← er]
    refine abs_int_le hf.sq mr fun x => ?_
    have h2 := cmass_close (a := a) (h' := h') (a' := a') hf hh x
    have e2 : f x * cmass f h a h' a' x / h - f x * avg f h a x * w x =
        f x * ((cmass f h a h' a' x - avg f h a x * common h a h' a' x) / h) := by
      simp only [w]; ring
    rw [e2, abs_mul, abs_div, abs_of_pos hh]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_le_iff₀ hh]
    exact h2.trans (by rw [mul_comm]; gcongr; exact le_abs_self _)
  -- step 2
  have s2 : |(∫ x, f x * avg f h a x * w x) - ∫ x, avg f h a x ^ 2 * w x| ≤
      √(∫ x, f x ^ 2) * √(bias f h a) := by
    rw [← integral_sub i0 (ib ma.integrable_sq wa wm)]
    refine (abs_int_le ma md fun x => ?_).trans ?_
    · rw [show f x * avg f h a x * w x - avg f h a x ^ 2 * w x =
        avg f h a x * (f x - avg f h a x) * w x by ring, abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (wa x)
    · have := integral_avg_sq_le (a := a) hh hf.sq
      unfold bias; gcongr
  -- step 3
  have s3 : |(∫ x, avg f h a x ^ 2 * w x) - ∫ x, avg f h a x ^ 2 * psi (phase h a h' a' x)| ≤
      30 * e * ∫ x, f x ^ 2 := by
    have i1 := ib ma.integrable_sq wa wm
    have i2 := ib ma.integrable_sq pa pm
    have t1 := hasSum_cells (a := a) hh (i1.sub i2)
    have t2 := (hasSum_cells (a := a) hh ma.integrable_sq).mul_left (30 * e)
    have cellwise (i : ℤ) : |∫ x in cell h a i, ((fun x => avg f h a x ^ 2 * w x) -
        fun x => avg f h a x ^ 2 * psi (phase h a h' a' x)) x| ≤
        30 * e * ∫ x in cell h a i, avg f h a x ^ 2 := by
      have := finite_cell h a i
      set c := mass f h a i / h
      have q (u : ℝ → ℝ) : ∫ x in cell h a i, avg f h a x ^ 2 * u x =
          c ^ 2 * ∫ x in cell h a i, u x := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_cell h a i) fun x hx => ?_
        simp only [avg, (bin_eq_iff hh).mpr hx, c]
      have bi {u : ℝ → ℝ} (hu : Measurable u) (hu1 : ∀ x, |u x| ≤ 1) :
          IntegrableOn u (cell h a i) :=
        Measure.integrableOn_of_bounded (M := 1) (volume_cell_ne_top i) hu.aestronglyMeasurable
          (.of_forall hu1)
      simp only [Pi.sub_apply]
      rw [integral_sub i1.integrableOn i2.integrableOn, q, q]
      have h2 : ∫ x in cell h a i, avg f h a x ^ 2 = c ^ 2 * h := by
        have := q fun _ => 1
        simp only [mul_one] at this
        rw [this, setIntegral_const_cell hh, mul_one]
      set p0 := psi ((a + i * h - a') / h')
      have h3 : |(∫ x in cell h a i, w x) - h * p0| ≤ 20 * e * h := by
        have h4 := cell_common (a := a) (a' := a') hh hh' he h1 i
        have e3 : (∫ x in cell h a i, w x) - h * p0 =
            ((∫ x in cell h a i, common h a h' a' x) - h ^ 2 * p0) / h := by
          simp only [w]; rw [integral_div]; field_simp
        rw [e3, abs_div, abs_of_pos hh, div_le_iff₀ hh]
        exact h4.trans_eq (by ring)
      have h5 : |(∫ x in cell h a i, psi (phase h a h' a' x)) - h * p0| ≤ 10 * e * h := by
        rw [← setIntegral_const_cell (a := a) hh p0 i, ← integral_sub (bi pm pa)
          (integrableOn_const (volume_cell_ne_top i))]
        have : ∀ x ∈ cell h a i, ‖psi (phase h a h' a' x) - p0‖ ≤ 10 * e := by
          intro x hx
          have h6 : p0 = psi (phase h a h' a' (a + i * h)) := by
            rw [phase, show (a + i * h - a) / h = (i:ℝ) by field_simp; ring, psi_sub_int]
          rw [h6, Real.norm_eq_abs]
          have h7 : |phase h a h' a' x - phase h a h' a' (a + i * h)| ≤ 2 * e := by
            have e4 : phase h a h' a' x - phase h a h' a' (a + i * h) =
                (x - (a + i * h)) * ((h - h') / (h * h')) := by
              unfold phase; field_simp; ring
            have x0 : 0 ≤ x - (a + i * h) := by linarith [hx.1]
            have x1 : x - (a + i * h) ≤ h := by linarith [hx.2]
            have h8 : h / 2 ≤ h' := by nlinarith [(abs_le.mp h1).1]
            rw [e4, abs_mul, abs_of_nonneg x0, abs_div, abs_of_pos (mul_pos hh hh'), abs_sub_comm]
            calc _ ≤ h * (e * h / (h * h')) := by gcongr
              _ = e * h / h' := by field_simp
              _ ≤ e * h / (h / 2) := by gcongr
              _ = _ := by field_simp
          refine (psi_close _ _).trans ?_
          have := abs_nonneg (phase h a h' a' x - phase h a h' a' (a + i * h))
          nlinarith
        refine (norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top i).lt_top this).trans_eq ?_
        rw [volume_cell hh]
      have h6 : |(∫ x in cell h a i, w x) - ∫ x in cell h a i, psi (phase h a h' a' x)| ≤
          30 * e * h := by
        rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]
      rw [h2, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg c)]
      calc _ ≤ c ^ 2 * (30 * e * h) := by gcongr
        _ = _ := by ring
    have t3 : |∫ x, ((fun x => avg f h a x ^ 2 * w x) -
        fun x => avg f h a x ^ 2 * psi (phase h a h' a' x)) x| ≤
        30 * e * ∫ x, avg f h a x ^ 2 := by
      rw [abs_le]
      refine ⟨?_, hasSum_le (fun i => (le_abs_self _).trans (cellwise i)) t1 t2⟩
      exact hasSum_le (fun i => (neg_le_of_abs_le (cellwise i))) t2.neg t1
    simp only [Pi.sub_apply] at t3
    rw [← integral_sub i1 i2]
    refine t3.trans ?_
    have := integral_avg_sq_le (a := a) hh hf.sq
    gcongr
  have s4 := sq_replace (a := a) hf hh _ pa pm
  rw [abs_le] at *
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2]

end OracleCount.RegularSecond.LineFormula
