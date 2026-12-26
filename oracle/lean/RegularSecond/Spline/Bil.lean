module

public import RegularSecond.Spline.Saw
public import RegularSecond.Select.Bias

/-! # $\langle f-f_m,e-e_m\rangle$ for functions with slopes in L² -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {u v w e f : ℝ → ℝ} {m j : ℕ}

theorem cell_finite (m j : ℕ) : IsFiniteMeasure (volume.restrict (ucell m j)) :=
  ⟨by simpa using (volume_ucell_ne m j).lt_top⟩

theorem mul_bdd_memLp {μ : Measure ℝ} (hw : MemLp w 2 μ) {g : ℝ → ℝ} (hg : Measurable g) {b : ℝ}
    (hb : ∀ x, |g x| ≤ b) : MemLp (fun x => w x * g x) 2 μ := by
  refine (hw.const_mul b).mono (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hb x).trans (le_abs_self b)) (abs_nonneg _)

theorem int_mul_bdd_sq_le {μ : Measure ℝ} (hw : MemLp w 2 μ) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ 1) : ∫ x, (w x * g x) ^ 2 ∂μ ≤ ∫ x, w x ^ 2 ∂μ := by
  refine integral_mono (mul_bdd_memLp hw hg hb).integrable_sq hw.integrable_sq fun x => ?_
  have : g x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hb x)
  dsimp only
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) this

theorem measurable_saw_mul (m : ℕ) : Measurable fun x : ℝ => saw (m * x) :=
  measurable_saw.comp (measurable_const_mul _)
theorem measurable_wav_mul (m : ℕ) : Measurable fun x : ℝ => wav (m * x) :=
  measurable_wav.comp (measurable_const_mul _)

theorem rise_center (hm : 0 < m) (j : ℕ) : rise (fun x => x) m j = ((j:ℝ) + 1 / 2) / m / m := by
  have h := (integral_centered hm j).1
  have := cell_finite m j
  have hi : IntegrableOn (fun x : ℝ => x) (ucell m j) := by
    rw [ucell_eq]
    exact (continuous_id.integrableOn_Icc (a := (j:ℝ) / m) (b := (j + 1) / m)).mono_set
      Ioc_subset_Icc_self
  rw [integral_sub hi (integrable_const _), setIntegral_const, volume_ucell hm, smul_eq_mul] at h
  rw [rise]; linear_combination h

theorem bil_cell (hm : 0 < m) (hj : j < m) (hp : Prim f v) (hv : MemLp v 2 unitVol)
    (hq : Prim e w) (hw : MemLp w 2 unitVol) :
    |(∫ x in ucell m j, (f x - m * rise f m j) * (e x - m * rise e m j)) -
      1 / m ^ 2 * ∫ x in ucell m j, v x * w x * saw (m * x)| ≤
      2 / m ^ 2 * (√(∫ x in ucell m j, (v x - m * rise v m j) ^ 2) *
        √(∫ x in ucell m j, w x ^ 2)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have := cell_finite m j
  set S := ucell m j
  set p := m * rise v m j
  set c := ((j:ℝ) + 1 / 2) / m with hc
  have hU : MemLp (fun _ : ℝ => p) 2 unitVol := memLp_const _
  have hvp : MemLp (fun x => v x - p) 2 unitVol := hv.sub hU
  have hp1 : Prim (fun x => f x - p * x) (fun x => v x - p) := by
    intro x hx
    have hi : IntervalIntegrable v volume 0 x := (GeneralPilot.memLp_ii hv).mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
    dsimp only
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, hp x hx]
    simp; ring
  have hidS : IntegrableOn (fun x : ℝ => x) S := by
    simp only [S, ucell_eq]
    exact (continuous_id.integrableOn_Icc (a := (j:ℝ) / m) (b := (j + 1) / m)).mono_set
      Ioc_subset_Icc_self
  have hfS := cell_memLp hm (prim_memLp hp hv) hj
  have heS := cell_memLp hm (prim_memLp hq hw) hj
  have hvS := cell_memLp hm hvp hj
  have hwS := cell_memLp hm hw hj
  have e0 : rise (fun x => f x - p * x) m j = rise f m j - p * (c / m) := by
    have : rise (fun x => f x - p * x) m j = rise f m j - p * rise (fun x => x) m j := by
      simp only [rise]
      rw [integral_sub (hfS.integrable one_le_two) (hidS.const_mul p), integral_const_mul]
    rw [this, rise_center hm]
  set E : ℝ → ℝ := fun x => e x - m * rise e m j
  set ρ : ℝ → ℝ := fun x => f x - m * rise f m j - p * (x - c)
  have hE : MemLp E 2 (volume.restrict S) := heS.sub (memLp_const _)
  have hidL : MemLp (fun x : ℝ => x - c) 2 (volume.restrict S) := by
    refine MemLp.of_bound (by fun_prop) (1 + |c|) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ucell m j)] with x hx
    have h1 := ucell_subset hm hj hx
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by rw [abs_of_pos h1.1]; linarith [h1.2])
  have hρ : MemLp ρ 2 (volume.restrict S) := (hfS.sub (memLp_const _)).sub (hidL.const_mul p)
  have b1 (x : ℝ) (hx : x ∈ S) : ρ x ^ 2 ≤ 1 / m * ∫ t in S, (v t - p) ^ 2 := by
    have := osc_cell hm hj hp1 hvp hx
    rw [e0] at this
    convert this using 2
    simp only [ρ]; field_simp; ring
  have b2 (x : ℝ) (hx : x ∈ S) : E x ^ 2 ≤ 1 / m * ∫ t in S, w t ^ 2 := osc_cell hm hj hq hw hx
  set V := ∫ t in S, (v t - p) ^ 2
  set W := ∫ t in S, w t ^ 2
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hW : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
  have i1 : IntegrableOn (fun x => ρ x * E x) S := hρ.integrable_mul hE
  have i2 : IntegrableOn (fun x => (x - c) * E x) S := hidL.integrable_mul hE
  have i3 : IntegrableOn (fun x => (x - c) * e x) S := hidL.integrable_mul heS
  have i4 : IntegrableOn (fun x : ℝ => x - c) S := hidL.integrable one_le_two
  have hws : MemLp (fun x => w x * saw (m * x)) 2 (volume.restrict S) :=
    mul_bdd_memLp hwS (measurable_saw_mul m) fun x => saw_abs _
  have i5 : IntegrableOn (fun x => (v x - p) * (w x * saw (m * x))) S := hvS.integrable_mul hws
  have i6 : IntegrableOn (fun x => w x * saw (m * x)) S := hws.integrable one_le_two
  have k1 : ∫ x in S, (x - c) * E x = 1 / m ^ 2 * ∫ x in S, w x * saw (m * x) := by
    rw [← cell_saw hm hj hq hw]
    have : ∀ x, (x - c) * E x = (x - c) * e x - m * rise e m j * (x - c) := fun x => by
      simp only [E]; ring
    simp only [this]
    rw [integral_sub i3 (i4.const_mul _), integral_const_mul, (integral_centered hm j).1, mul_zero, sub_zero]
  have k2 : ∫ x in S, (f x - m * rise f m j) * E x =
      p * (1 / m ^ 2 * ∫ x in S, w x * saw (m * x)) + ∫ x in S, ρ x * E x := by
    rw [← k1, ← integral_const_mul, ← integral_add (i2.const_mul p) i1]
    congr 1; ext x; simp only [ρ]; ring
  have k3 : ∫ x in S, v x * w x * saw (m * x) =
      p * (∫ x in S, w x * saw (m * x)) + ∫ x in S, (v x - p) * (w x * saw (m * x)) := by
    rw [← integral_const_mul, ← integral_add (i6.const_mul p) i5]
    congr 1; ext x; ring
  have k4 : |∫ x in S, ρ x * E x| ≤ 1 / m ^ 2 * (√V * √W) := by
    have := norm_setIntegral_le_of_norm_le_const (volume_ucell_ne m j).lt_top
      (f := fun x => ρ x * E x) (C := √(1 / m * V) * √(1 / m * W)) fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_le_sqrt (b1 x hx)) (abs_le_sqrt (b2 x hx)) (abs_nonneg _) (sqrt_nonneg _)
    rw [Real.norm_eq_abs, volume_ucell hm] at this
    refine this.trans_eq ?_
    have h1 : √(1 / (m:ℝ)) * √(1 / m) = 1 / m := mul_self_sqrt (by positivity)
    rw [sqrt_mul (by positivity), sqrt_mul (by positivity)]
    linear_combination (√V * √W * (1 / m)) * h1
  have k5 : |∫ x in S, (v x - p) * (w x * saw (m * x))| ≤ √V * √W := by
    refine (cs hvS hws).trans ?_
    gcongr
    exact int_mul_bdd_sq_le hwS (measurable_saw_mul m) fun x => (saw_abs _).trans (by norm_num)
  rw [k2, k3]
  have hm2 : 0 ≤ 1 / (m:ℝ) ^ 2 := by positivity
  calc _ = |(∫ x in S, ρ x * E x) - 1 / m ^ 2 * ∫ x in S, (v x - p) * (w x * saw (m * x))| := by
        congr 1; ring
    _ ≤ 1 / m ^ 2 * (√V * √W) + 1 / m ^ 2 * (√V * √W) := by
        refine (abs_sub _ _).trans (add_le_add k4 ?_)
        rw [abs_mul, abs_of_nonneg hm2]
        gcongr
    _ = _ := by ring

/-- **The bilinear form.** -/
theorem bil (hm : 0 < m) (hp : Prim f v) (hv : MemLp v 2 unitVol)
    (hq : Prim e w) (hw : MemLp w 2 unitVol) :
    |(∫ x, (f x - av m f x) * (e x - av m e x) ∂unitVol) -
      1 / m ^ 2 * ∫ x, v x * w x * saw (m * x) ∂unitVol| ≤
      2 / m ^ 2 * (√(∫ x, (v x - av m v x) ^ 2 ∂unitVol) * √(∫ x, w x ^ 2 ∂unitVol)) := by
  have hF : MemLp (fun x => f x - av m f x) 2 unitVol := (prim_memLp hp hv).sub (av_memLp hm f)
  have hE : MemLp (fun x => e x - av m e x) 2 unitVol := (prim_memLp hq hw).sub (av_memLp hm e)
  have hV : MemLp (fun x => v x - av m v x) 2 unitVol := hv.sub (av_memLp hm v)
  have hws := mul_bdd_memLp hw (measurable_saw_mul m) fun x => saw_abs _
  have i1 : Integrable (fun x => (f x - av m f x) * (e x - av m e x)) unitVol := hF.integrable_mul hE
  have i2 : Integrable (fun x => v x * w x * saw (m * x)) unitVol := by
    have : Integrable (fun x => v x * (w x * saw (m * x))) unitVol := hv.integrable_mul hws
    simpa only [mul_assoc] using this
  rw [← sum_ucell hm i1, ← sum_ucell hm i2, ← sum_ucell hm (sq_int hV), ← sum_ucell hm (sq_int hw),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 := Real.sum_sqrt_mul_sqrt_le (Finset.range m)
    (f := fun j => ∫ x in ucell m j, (v x - av m v x) ^ 2) (g := fun j => ∫ x in ucell m j, w x ^ 2)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [cell_congr (F := fun x => (f x - av m f x) * (e x - av m e x)) fun x hx => by
      rw [av_cell hm hx, av_cell hm hx],
    cell_congr (F := fun x => (v x - av m v x) ^ 2) fun x hx => by rw [av_cell hm hx]]
  exact bil_cell hm (Finset.mem_range.mp hj) hp hv hq hw

end OracleCount.RegularSecond.Spline
