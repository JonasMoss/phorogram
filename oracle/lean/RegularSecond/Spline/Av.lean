module

public import RegularSecond.Select.Unit
public import GeneralPilot.Regular

/-! # Averages over m equal bins of [0,1]

`av m u` is the function of bin averages of u. Oscillation inside bins of a primitive. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {u w e F : ℝ → ℝ} {m j : ℕ}

/-- Bin averages. -/
def av (m : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ := m * rise u m (meshTag m x)

theorem tag_ucell (hm : 0 < m) {x : ℝ} (hx : x ∈ ucell m j) : meshTag m x = j :=
  meshTag_eq hm ((mem_ucell m j x).mp hx)

theorem mem_tag (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    meshTag m x < m ∧ x ∈ ucell m (meshTag m x) :=
  ⟨(meshTag_spec hm hx).1, (mem_ucell m _ x).mpr (meshTag_spec hm hx).2⟩

theorem biUnion_ucell (hm : 0 < m) : ⋃ j ∈ Finset.range m, ucell m j = Ioc (0:ℝ) 1 := by
  ext x
  simp only [mem_iUnion, exists_prop, Finset.mem_range]
  exact ⟨fun ⟨j, hj, hx⟩ => ucell_subset hm hj hx, fun hx => ⟨_, mem_tag hm hx⟩⟩

theorem cell_int (hm : 0 < m) (hF : Integrable F unitVol) (hj : j < m) :
    IntegrableOn F (ucell m j) := IntegrableOn.mono_set (t := Ioc 0 1) hF (ucell_subset hm hj)

theorem cell_memLp (hm : 0 < m) (hF : MemLp F 2 unitVol) (hj : j < m) :
    MemLp F 2 (volume.restrict (ucell m j)) :=
  hF.mono_measure (Measure.restrict_mono (ucell_subset hm hj) le_rfl)

theorem sum_ucell (hm : 0 < m) (hF : Integrable F unitVol) :
    ∑ j ∈ Finset.range m, ∫ x in ucell m j, F x = ∫ x, F x ∂unitVol := by
  rw [← integral_biUnion_finset _ (fun j _ => measurableSet_ucell m j)
    (fun i _ j _ hij => ucell_disjoint hm hij) fun j hj => cell_int hm hF (Finset.mem_range.mp hj),
    biUnion_ucell hm]
  rfl

theorem cell_congr {G : ℝ → ℝ} (h : ∀ x ∈ ucell m j, F x = G x) :
    ∫ x in ucell m j, F x = ∫ x in ucell m j, G x :=
  setIntegral_congr_fun (measurableSet_ucell m j) h

theorem l2_int (h : MemLp u 2 unitVol) : Integrable u unitVol := h.integrable one_le_two

theorem tag_memLp (hm : 0 < m) (c : ℕ → ℝ) : MemLp (fun x => c (meshTag m x)) 2 unitVol :=
  GeneralPilot.tag_memLp hm c

theorem av_memLp (hm : 0 < m) (u : ℝ → ℝ) : MemLp (av m u) 2 unitVol :=
  tag_memLp hm fun j => m * rise u m j

theorem av_cell (hm : 0 < m) {x : ℝ} (hx : x ∈ ucell m j) : av m u x = m * rise u m j := by
  rw [av, tag_ucell hm hx]

theorem int_tag_mul (hm : 0 < m) (c : ℕ → ℝ) (hu : MemLp u 2 unitVol) :
    ∫ x, c (meshTag m x) * u x ∂unitVol = ∑ j ∈ Finset.range m, c j * rise u m j := by
  have hi : Integrable (fun x => c (meshTag m x) * u x) unitVol :=
    (tag_memLp hm c).integrable_mul hu
  rw [← sum_ucell hm hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rise, ← integral_const_mul]
  exact cell_congr fun x hx => by rw [tag_ucell hm hx]

theorem rise_tag (hm : 0 < m) (c : ℕ → ℝ) (j : ℕ) :
    m * rise (fun x => c (meshTag m x)) m j = c j := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [rise, cell_congr (G := fun _ => c j) fun x hx => by rw [tag_ucell hm hx], setIntegral_const,
    volume_ucell hm, smul_eq_mul]
  field_simp

theorem int_tag (hm : 0 < m) (c : ℕ → ℝ) :
    ∫ x, c (meshTag m x) ∂unitVol = (∑ j ∈ Finset.range m, c j) / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [← sum_ucell hm (l2_int (tag_memLp hm c)), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← rise_tag hm c j]; simp only [rise]; field_simp

/-- Averaging is self-adjoint. -/
theorem av_adj (hm : 0 < m) (u : ℝ → ℝ) (hw : MemLp w 2 unitVol) :
    ∫ x, av m u x * w x ∂unitVol = ∫ x, av m u x * av m w x ∂unitVol := by
  unfold av
  rw [int_tag_mul hm (fun j => m * rise u m j) hw,
    int_tag_mul hm (fun j => m * rise u m j) (tag_memLp hm fun j => m * rise w m j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := rise_tag hm (fun j => m * rise w m j) j
  rw [mul_assoc, mul_assoc, mul_left_comm, mul_left_comm (m:ℝ), this]

theorem sq_int (hu : MemLp u 2 unitVol) : Integrable (fun x => u x ^ 2) unitVol := hu.integrable_sq

theorem av_pythagoras (hm : 0 < m) (hu : MemLp u 2 unitVol) :
    ∫ x, (u x - av m u x) ^ 2 ∂unitVol = ∫ x, u x ^ 2 ∂unitVol - ∫ x, av m u x ^ 2 ∂unitVol := by
  have ha := av_memLp hm u
  have i1 := sq_int hu
  have i2 := sq_int ha
  have i3 : Integrable (fun x => av m u x * u x) unitVol := ha.integrable_mul hu
  have e1 := av_adj hm u hu
  have i4 : Integrable (fun x => u x ^ 2 + av m u x ^ 2) unitVol := i1.add i2
  calc _ = ∫ x, ((u x ^ 2 + av m u x ^ 2) - 2 * (av m u x * u x)) ∂unitVol := by
        congr 1; ext; ring
    _ = _ := by
      rw [integral_sub i4 (i3.const_mul 2), integral_add i1 i2, integral_const_mul, e1]
      simp only [pow_two]; ring

theorem av_sq_le (hm : 0 < m) (hu : MemLp u 2 unitVol) :
    ∫ x, av m u x ^ 2 ∂unitVol ≤ ∫ x, u x ^ 2 ∂unitVol := by
  have h1 := av_pythagoras hm hu
  have : 0 ≤ ∫ x, (u x - av m u x) ^ 2 ∂unitVol := integral_nonneg fun _ => sq_nonneg _
  linarith

theorem int_mul_sq_le {μ : Measure ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    (∫ x, u x * w x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, w x ^ 2 ∂μ := by
  have h1 (t : ℝ) : 0 ≤ (∫ x, w x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, u x * w x ∂μ) * t +
      ∫ x, u x ^ 2 ∂μ := by
    have i1 := hu.integrable_sq
    have i2 := hw.integrable_sq
    have i3 : Integrable (fun x => u x * w x) μ := hu.integrable_mul hw
    have : 0 ≤ ∫ x, (u x - t * w x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have e : ∫ x, (u x - t * w x) ^ 2 ∂μ =
        ∫ x, ((u x ^ 2 + t ^ 2 * w x ^ 2) - 2 * t * (u x * w x)) ∂μ := by
      congr 1; ext; ring
    have i4 : Integrable (fun x => u x ^ 2 + t ^ 2 * w x ^ 2) μ := i1.add (i2.const_mul _)
    rw [e, integral_sub i4 (i3.const_mul _), integral_add i1 (i2.const_mul _),
      integral_const_mul, integral_const_mul] at this
    linarith
  have := discrim_le_zero h1
  rw [discrim] at this
  linarith

/-- Cauchy-Schwarz. -/
theorem cs {μ : Measure ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    |∫ x, u x * w x ∂μ| ≤ √(∫ x, u x ^ 2 ∂μ) * √(∫ x, w x ^ 2 ∂μ) := by
  rw [← sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  exact abs_le_sqrt (int_mul_sq_le hu hw)

theorem rise_sq_le (hm : 0 < m) (hj : j < m) (hu : MemLp u 2 unitVol) :
    rise u m j ^ 2 ≤ 1 / m * ∫ x in ucell m j, u x ^ 2 := by
  have := sq_setIntegral_le (volume_ucell_ne m j) (cell_memLp hm hu hj)
  rwa [volume_ucell hm] at this

theorem cell_le_all (hm : 0 < m) (hj : j < m) (hF : Integrable F unitVol) (h0 : ∀ x, 0 ≤ F x) :
    ∫ x in ucell m j, F x ≤ ∫ x, F x ∂unitVol := by
  rw [← sum_ucell hm hF]
  exact Finset.single_le_sum (f := fun j => ∫ x in ucell m j, F x)
    (fun i _ => integral_nonneg h0) (Finset.mem_range.mpr hj)

theorem av_sup (hm : 0 < m) (hu : MemLp u 2 unitVol) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    av m u x ^ 2 ≤ m * ∫ x, u x ^ 2 ∂unitVol := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := mem_tag hm hx
  have h3 := (rise_sq_le hm h1 hu).trans (mul_le_mul_of_nonneg_left
    (cell_le_all hm h1 (sq_int hu) fun _ => sq_nonneg _) (by positivity))
  rw [av, mul_pow]
  calc _ ≤ (m:ℝ) ^ 2 * (1 / m * ∫ x, u x ^ 2 ∂unitVol) := by gcongr
    _ = _ := by field_simp

/-! ### Primitives -/

theorem prim_sub (hp : Prim e w) (hw : MemLp w 2 unitVol) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : e y - e x = ∫ t in x..y, w t := by
  have hi := GeneralPilot.memLp_ii hw
  have h (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : IntervalIntegrable w volume 0 z :=
    hi.mono_set (by rw [uIcc_of_le hz.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hz.2)
  rw [hp x hx, hp y hy, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (h y hy) (h x hx)]

theorem osc_pair (hm : 0 < m) (hj : j < m) (hp : Prim e w) (hw : MemLp w 2 unitVol) {x y : ℝ}
    (hx : x ∈ ucell m j) (hy : y ∈ ucell m j) :
    (e x - e y) ^ 2 ≤ 1 / m * ∫ t in ucell m j, w t ^ 2 := by
  have key : ∀ {x y : ℝ}, x ∈ ucell m j → y ∈ ucell m j → x ≤ y →
      (e x - e y) ^ 2 ≤ 1 / m * ∫ t in ucell m j, w t ^ 2 := by
    intro x y hx hy hxy
    have hs := ucell_subset hm hj
    have h1 : Ioc x y ⊆ ucell m j := fun t ht => (mem_ucell m j t).mpr
      ⟨((mem_ucell m j x).mp hx).1.trans ht.1, ht.2.trans ((mem_ucell m j y).mp hy).2⟩
    have hw' := cell_memLp hm hw hj
    rw [← neg_sq, neg_sub, prim_sub hp hw (Ioc_subset_Icc_self (hs hx)) (Ioc_subset_Icc_self (hs hy)),
      intervalIntegral.integral_of_le hxy]
    refine (sq_setIntegral_le measure_Ioc_lt_top.ne
      (hw'.mono_measure (Measure.restrict_mono h1 le_rfl))).trans ?_
    have h2 : volume.real (Ioc x y) ≤ 1 / m := by
      rw [← volume_ucell hm j]; exact measureReal_mono h1 (volume_ucell_ne m j)
    have h3 : ∫ t in Ioc x y, w t ^ 2 ≤ ∫ t in ucell m j, w t ^ 2 :=
      setIntegral_mono_set hw'.integrable_sq (.of_forall fun _ => sq_nonneg _) h1.eventuallySubset
    exact mul_le_mul h2 h3 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  rcases le_total x y with h | h
  · exact key hx hy h
  · rw [← neg_sq, neg_sub]; exact key hy hx h

theorem prim_memLp (hp : Prim e w) (hw : MemLp w 2 unitVol) : MemLp e 2 unitVol := by
  have hi := GeneralPilot.memLp_ii hw
  have h1 : ContinuousOn (fun x => e 0 + ∫ t in (0:ℝ)..x, w t) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi |>.mono_set
        (by rw [uIcc_of_le zero_le_one]))
    rw [uIcc_of_le zero_le_one] at this
    exact continuousOn_const.add this
  have h2 : ContinuousOn e (Icc 0 1) := h1.congr hp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  have h3 : AEStronglyMeasurable e unitVol :=
    (h2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine MemLp.of_bound h3 C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

/-- The oscillation inside a bin. -/
theorem osc_cell (hm : 0 < m) (hj : j < m) (hp : Prim e w) (hw : MemLp w 2 unitVol) {x : ℝ}
    (hx : x ∈ ucell m j) : (e x - m * rise e m j) ^ 2 ≤ 1 / m * ∫ t in ucell m j, w t ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hi := cell_int hm (l2_int (prim_memLp hp hw)) hj
  set W := 1 / m * ∫ t in ucell m j, w t ^ 2
  have hW : 0 ≤ W := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have : IsFiniteMeasure (volume.restrict (ucell m j)) :=
    ⟨by simpa using (volume_ucell_ne m j).lt_top⟩
  have e1 : e x - m * rise e m j = m * ∫ y in ucell m j, (e x - e y) := by
    rw [integral_sub (integrable_const _) hi, setIntegral_const, volume_ucell hm, smul_eq_mul]
    simp only [rise]; field_simp
  have h1 : |∫ y in ucell m j, (e x - e y)| ≤ √W * (1 / m) := by
    rw [← volume_ucell hm j, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (volume_ucell_ne m j).lt_top fun y hy => by
      rw [Real.norm_eq_abs]; exact abs_le_sqrt (osc_pair hm hj hp hw hx hy)
  rw [e1]
  refine (sq_le_sq' (b := √W) ?_ ?_).trans_eq (sq_sqrt hW)
  · have := (abs_le.mp h1).1
    calc _ = m * -(√W * (1 / m)) := by field_simp
      _ ≤ _ := by gcongr
  · have := (abs_le.mp h1).2
    calc _ ≤ m * (√W * (1 / m)) := by gcongr
      _ = _ := by field_simp

theorem osc_sup (hm : 0 < m) (hp : Prim e w) (hw : MemLp w 2 unitVol) {x : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) : (e x - av m e x) ^ 2 ≤ 1 / m * ∫ t, w t ^ 2 ∂unitVol := by
  obtain ⟨h1, h2⟩ := mem_tag hm hx
  exact (osc_cell hm h1 hp hw h2).trans (mul_le_mul_of_nonneg_left
    (cell_le_all hm h1 (sq_int hw) fun _ => sq_nonneg _) (by positivity))

/-- Poincaré on the bins. -/
theorem osc_sq (hm : 0 < m) (hp : Prim e w) (hw : MemLp w 2 unitVol) :
    ∫ x, (e x - av m e x) ^ 2 ∂unitVol ≤ 1 / m ^ 2 * ∫ t, w t ^ 2 ∂unitVol := by
  have he := prim_memLp hp hw
  have hi : Integrable (fun x => (e x - av m e x) ^ 2) unitVol := sq_int (he.sub (av_memLp hm e))
  rw [← sum_ucell hm (sq_int hw), Finset.mul_sum, ← sum_ucell hm hi]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  set W := ∫ t in ucell m j, w t ^ 2
  have := norm_setIntegral_le_of_norm_le_const (volume_ucell_ne m j).lt_top
    (f := fun x => (e - av m e) x ^ 2) (C := 1 / m * W) fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.sub_apply, av_cell hm hx]
      exact osc_cell hm hj hp hw hx
  refine ((le_abs_self _).trans this).trans_eq ?_
  rw [volume_ucell hm]; ring

end OracleCount.RegularSecond.Spline
