module

public import RegularSecond.Spline.Av
public import GeneralPilot.Project
public import GeneralPilot.Slopes

/-! # The spline kernel minus its bin averages

`dk J m x y` is $q(x,y)=K(x,y)-\text{(average over the bin of y)}$. It is at most $7J^2/m$, its rows
and columns have squared norms $O(J^3/m^2)$, and so has its integral over the diagonal. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {u w : ℝ → ℝ} {m j J : ℕ}

theorem ii_eq (F : ℝ → ℝ) : ∫ x in (0:ℝ)..1, F x = ∫ x, F x ∂unitVol :=
  intervalIntegral.integral_of_le zero_le_one

/-! ### Deviations from the bin average -/

/-- $u-u_m$ -/
def dev (m : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ := u x - av m u x

theorem dev_memLp (hm : 0 < m) (hu : MemLp u 2 unitVol) : MemLp (dev m u) 2 unitVol :=
  hu.sub (av_memLp hm u)

theorem rise_lin (hm : 0 < m) (hj : j < m) {ι : Type*} (S : Finset ι) (c : ι → ℝ) (β : ι → ℝ → ℝ)
    (hβ : ∀ i, MemLp (β i) 2 unitVol) :
    rise (fun x => ∑ i ∈ S, c i * β i x) m j = ∑ i ∈ S, c i * rise (β i) m j := by
  unfold rise
  have h (i : ι) : Integrable (fun x => c i * β i x) (volume.restrict (ucell m j)) :=
    (cell_int hm (l2_int (hβ i)) hj).const_mul _
  rw [integral_finsetSum S fun i _ => h i]
  simp only [integral_const_mul]

theorem dev_lin (hm : 0 < m) {ι : Type*} (S : Finset ι) (c : ι → ℝ) (β : ι → ℝ → ℝ)
    (hβ : ∀ i, MemLp (β i) 2 unitVol) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    dev m (fun x => ∑ i ∈ S, c i * β i x) x = ∑ i ∈ S, c i * dev m (β i) x := by
  simp only [dev, av]
  rw [rise_lin hm (mem_tag hm hx).1 S c β hβ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dev_sub (hm : 0 < m) (hu : MemLp u 2 unitVol) (hw : MemLp w 2 unitVol) {x : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) : dev m (fun x => u x - w x) x = dev m u x - dev m w x := by
  have hj := (mem_tag hm hx).1
  simp only [dev, av, rise]
  rw [integral_sub (cell_int hm (l2_int hu) hj) (cell_int hm (l2_int hw) hj)]
  ring

/-- Deviations are orthogonal to functions of the bin. -/
theorem dev_orth (hm : 0 < m) (c : ℕ → ℝ) (hu : MemLp u 2 unitVol) :
    ∫ x, c (meshTag m x) * dev m u x ∂unitVol = 0 := by
  rw [int_tag_mul hm c (dev_memLp hm hu)]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have : rise (dev m u) m j = 0 := by
    simp only [dev, rise]
    rw [integral_sub (cell_int hm (l2_int hu) hj) (cell_int hm (l2_int (av_memLp hm u)) hj),
      cell_congr (F := av m u) (G := fun _ => m * rise u m j) fun x hx => av_cell hm hx,
      setIntegral_const, volume_ucell hm, smul_eq_mul, rise]
    field_simp; ring
  rw [this, mul_zero]

theorem dev_lip (hm : 0 < m) (hu : MemLp u 2 unitVol) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |u x - u y| ≤ L * |x - y|) {x : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) : |dev m u x| ≤ L / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨hj, hxj⟩ := mem_tag hm hx
  set j := meshTag m x with hjd
  have hi := cell_int hm (l2_int hu) hj
  have hc : IntegrableOn (fun _ : ℝ => u x) (ucell m j) := integrableOn_const (volume_ucell_ne m j)
  have e : dev m u x = m * ∫ y in ucell m j, (u x - u y) := by
    rw [integral_sub hc hi, setIntegral_const, volume_ucell hm, smul_eq_mul]
    simp only [dev, av, rise, ← hjd]; field_simp
  have hb : ‖∫ y in ucell m j, (u x - u y)‖ ≤ L / m * volume.real (ucell m j) := by
    refine norm_setIntegral_le_of_norm_le_const (volume_ucell_ne m j).lt_top fun y hy => ?_
    rw [Real.norm_eq_abs]
    refine (h x (Ioc_subset_Icc_self hx) y (Ioc_subset_Icc_self (ucell_subset hm hj hy))).trans ?_
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hL
    obtain ⟨a1, a2⟩ := (mem_ucell m j x).mp hxj
    obtain ⟨b1, b2⟩ := (mem_ucell m j y).mp hy
    have : ((j:ℝ) + 1) / m = j / m + 1 / m := by ring
    rw [abs_le]; constructor <;> linarith
  rw [e, abs_mul, abs_of_pos hm', ← Real.norm_eq_abs (∫ y in ucell m j, (u x - u y))]
  calc _ ≤ m * (L / m * volume.real (ucell m j)) := by gcongr
    _ = _ := by rw [volume_ucell hm]; field_simp

/-! ### Slopes of splines -/

/-- The slope of the spline with coefficients c. -/
def spSlope (J : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ := cellSlope J c (meshTag J x)

theorem spSlope_memLp (hJ : 0 < J) (c : ℕ → ℝ) : MemLp (spSlope J c) 2 unitVol :=
  tag_memLp hJ (cellSlope J c)

theorem spline_prim (hJ : 0 < J) (c : ℕ → ℝ) : Prim (hatSum J c) (spSlope J c) := by
  intro x hx
  rw [← sub_eq_iff_eq_add', ← (hatSum_ac J c 0 x).integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have h := (ae_restrict_iff' measurableSet_Ioc).mp (hatSum_deriv_ae hJ)
  filter_upwards [h] with t ht h1
  exact (ht ⟨h1.1, h1.2.trans hx.2⟩ c).deriv

theorem spSlope_sq (hJ : 0 < J) (c : ℕ → ℝ) :
    ∫ x, spSlope J c x ^ 2 ∂unitVol ≤ 12 * J ^ 2 * ∫ x, hatSum J c x ^ 2 ∂unitVol := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have h := sum_slope_sq_le hJ c
  rw [ii_eq] at h
  have e := int_tag hJ fun i => cellSlope J c i ^ 2
  change ∫ x, cellSlope J c (meshTag J x) ^ 2 ∂unitVol ≤ _
  rw [e, div_le_iff₀ hJ']
  unfold cellSlope
  linarith

theorem spSlope_sup (hJ : 0 < J) (c : ℕ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    |spSlope J c x| ≤ √(12 * J ^ 3 * ∫ x, hatSum J c x ^ 2 ∂unitVol) := by
  have h := sum_slope_sq_le hJ c
  rw [ii_eq] at h
  exact abs_le_sqrt ((Finset.single_le_sum (f := fun i => ((J:ℝ) * (c (i+1) - c i)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (mem_tag hJ hx).1)).trans h)

theorem spline_lip (hJ : 0 < J) (c : ℕ → ℝ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |hatSum J c x - hatSum J c y| ≤ √(12 * J ^ 3 * ∫ x, hatSum J c x ^ 2 ∂unitVol) * |x - y| := by
  rw [prim_sub (spline_prim hJ c) (spSlope_memLp hJ c) hy hx, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  refine spSlope_sup hJ c ⟨?_, ?_⟩
  · exact (le_min hy.1 hx.1).trans_lt ht.1
  · exact ht.2.trans (max_le hy.2 hx.2)

/-! ### The kernel -/

/-- $q(x,y)$ -/
def dk (J m : ℕ) (x : ℝ) : ℝ → ℝ := dev m (hatKernel J x)

/-- The coefficients of the kernel in its first argument. -/
def kc (J i : ℕ) : ℝ → ℝ := hatSum J (hatInv J i)

theorem kc_memLp (J i : ℕ) : MemLp (kc J i) 2 unitVol := hatSum_memLp J _

theorem kernel_col (J : ℕ) (x : ℝ) : hatKernel J x =
    fun y => ∑ i ∈ Finset.range (J + 1), hat J i x * kc J i y := by
  ext y; simp only [hatKernel, hatSum, kc, mul_comm]

theorem kernel_row (J : ℕ) (x : ℝ) : hatKernel J x = hatSum J fun i => kc J i x := by
  ext y; rw [hatKernel_symm]; rfl

theorem dk_eq (hm : 0 < m) (x : ℝ) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    dk J m x y = hatSum J (fun i => dev m (kc J i) y) x := by
  rw [dk, kernel_col, dev_lin hm _ _ _ (fun i => kc_memLp J i) hy]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The projection in terms of the coefficients. -/
theorem proj_eq (hu : MemLp u 2 unitVol) :
    hatProj J u = fun y => ∑ i ∈ Finset.range (J + 1), hatMoment J u i * kc J i y := by
  ext y
  rw [hatProj, kerOp, kernel_row, hatSum_integral _ (memLp_ii hu)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Integrating out the first argument. -/
theorem dk_int (hm : 0 < m) (hu : MemLp u 2 unitVol) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    ∫ x, dk J m x y * u x ∂unitVol = dev m (hatProj J u) y := by
  simp only [dk_eq hm _ hy]
  rw [← ii_eq, hatSum_integral _ (memLp_ii hu), proj_eq hu,
    dev_lin hm _ _ _ (fun i => kc_memLp J i) hy]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem kernel_norm (hJ : 0 < J) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ y, hatKernel J x y ^ 2 ∂unitVol ≤ 4 * J := by
  have h := hatKernel_diag hJ x
  simp only [hatKernel_symm J _ x] at h
  rw [← ii_eq, h]; exact hatKernel_diag_le hJ hx

/-- **Rows.** -/
theorem dk_row (hJ : 0 < J) (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ y, dk J m x y ^ 2 ∂unitVol ≤ 48 * J ^ 3 / m ^ 2 := by
  have h := osc_sq hm (spline_prim hJ fun i => kc J i x) (spSlope_memLp hJ _)
  have h2 := spSlope_sq hJ fun i => kc J i x
  rw [← kernel_row] at h h2
  refine h.trans ?_
  have := kernel_norm hJ hx
  calc _ ≤ 1 / (m:ℝ) ^ 2 * (12 * J ^ 2 * (4 * J)) := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

/-- **Size.** -/
theorem dk_sup (hJ : 0 < J) (hm : 0 < m) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) :
    |dk J m x y| ≤ 7 * J ^ 2 / m := by
  have h1 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |hatKernel J x s - hatKernel J x t| ≤ 7 * J ^ 2 * |s - t| := by
    have h := spline_lip hJ (fun i => kc J i x) hs ht
    rw [← kernel_row] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc _ ≤ 12 * (J:ℝ) ^ 3 * (4 * J) := by gcongr; exact kernel_norm hJ hx
      _ ≤ _ := by have : 0 ≤ (J:ℝ) ^ 4 := by positivity
                  nlinarith
  exact dev_lip hm (by rw [kernel_row]; exact hatSum_memLp J _) (by positivity) h1 hy

/-- The squared norm of a column is a deviation of the column. -/
theorem dk_col_eq (hJ : 0 < J) (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    ∫ x, dk J m x y ^ 2 ∂unitVol = dev m (fun x => dk J m x y) y := by
  have e : (fun x => dk J m x y) = hatSum J (fun i => dev m (kc J i) y) :=
    funext fun x => dk_eq hm x hy
  have h := dk_int (J := J) hm (u := fun x => dk J m x y) (by rw [e]; exact hatSum_memLp J _) hy
  simp only [← sq] at h
  rw [h, e]
  congr 1
  ext x; exact kerOp_hatSum hJ _ x

/-- **Columns.** -/
theorem dk_col (hJ : 0 < J) (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    ∫ x, dk J m x y ^ 2 ∂unitVol ≤ 12 * J ^ 3 / m ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e : (fun x => dk J m x y) = hatSum J (fun i => dev m (kc J i) y) :=
    funext fun x => dk_eq hm x hy
  have h1 := dk_col_eq hJ hm hy
  set S := ∫ x, dk J m x y ^ 2 ∂unitVol with hS
  have hS0 : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have eS : S = ∫ x, hatSum J (fun i => dev m (kc J i) y) x ^ 2 ∂unitVol := by
    rw [hS]; congr 1; ext x; rw [← e]
  have h2 := dev_lip hm (hatSum_memLp J fun i => dev m (kc J i) y) (sqrt_nonneg _)
    (fun s hs t ht => spline_lip hJ _ hs ht) hy
  rw [← eS, ← e, ← h1, abs_of_nonneg hS0, le_div_iff₀ hm'] at h2
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [sq_sqrt (by positivity)] at h3
  rw [le_div_iff₀ (by positivity)]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

theorem dk_cont_left (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) : Continuous fun x => dk J m x y := by
  simp only [dk_eq hm _ hy]; exact hatSum_cont J _

/-- Integrals over the diagonal are integrals of the squared column norms. -/
theorem dk_diag (hJ : 0 < J) (hm : 0 < m) (c : ℕ → ℝ) :
    ∫ x, c (meshTag m x) * dk J m x x ∂unitVol =
      ∫ x, c (meshTag m x) * ∫ t, dk J m t x ^ 2 ∂unitVol ∂unitVol := by
  have hs (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : ∫ t, dk J m t x ^ 2 ∂unitVol =
      dk J m x x - ∑ i ∈ Finset.range (J + 1), dev m (kc J i) x * av m (hat J i) x := by
    rw [dk_col_eq hJ hm hx, dev]
    congr 1
    have e : (fun t => dk J m t x) = fun t => ∑ i ∈ Finset.range (J + 1), dev m (kc J i) x * hat J i t :=
      funext fun t => dk_eq hm t hx
    rw [e, av, rise_lin hm (mem_tag hm hx).1 _ _ _ fun i => cont_memLp (hat_cont J i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [av]; ring
  have hd : Integrable (fun x => c (meshTag m x) * dk J m x x) unitVol := by
    have h1 : MemLp (fun x => dk J m x x) 2 unitVol := by
      have h2 : MemLp (fun x => ∑ i ∈ Finset.range (J + 1), dev m (kc J i) x * hat J i x) 2 unitVol :=
        memLp_finsetSum _ fun i _ => by
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hat_cont J i).continuousOn (s := Icc 0 1))
          refine ((dev_memLp hm (kc_memLp J i)).const_mul B).mono
            ((dev_memLp hm (kc_memLp J i)).aestronglyMeasurable.mul (hat_cont J i).aestronglyMeasurable) ?_
          filter_upwards [unit_ae] with x hx
          rw [norm_mul, norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hB x (Ioc_subset_Icc_self hx)).trans (le_abs_self _)) (norm_nonneg _)
      refine h2.ae_eq ?_
      filter_upwards [unit_ae] with x hx
      exact (dk_eq hm x hx).symm
    exact (GeneralPilot.tag_memLp hm c).integrable_mul h1
  have hz (i : ℕ) : Integrable (fun x => c (meshTag m x) * (dev m (kc J i) x * av m (hat J i) x)) unitVol := by
    have := (GeneralPilot.tag_memLp hm fun j => c j * (m * rise (hat J i) m j)).integrable_mul
      (dev_memLp hm (kc_memLp J i))
    refine this.congr (.of_forall fun x => ?_)
    simp only [Pi.mul_apply, av]; ring
  have h0 (i : ℕ) : ∫ x, c (meshTag m x) * (dev m (kc J i) x * av m (hat J i) x) ∂unitVol = 0 := by
    rw [← dev_orth hm (fun j => c j * (m * rise (hat J i) m j)) (kc_memLp J i)]
    congr 1; ext x; simp only [av]; ring
  calc _ = (∫ x, c (meshTag m x) * dk J m x x ∂unitVol) - ∑ i ∈ Finset.range (J + 1),
        ∫ x, c (meshTag m x) * (dev m (kc J i) x * av m (hat J i) x) ∂unitVol := by
        rw [Finset.sum_eq_zero fun i _ => h0 i, sub_zero]
    _ = _ := by
      rw [← integral_finsetSum _ fun i _ => hz i, ← integral_sub hd (integrable_finsetSum _ fun i _ => hz i)]
      refine integral_congr_ae ?_
      filter_upwards [unit_ae] with x hx
      rw [hs x hx, mul_sub, Finset.mul_sum]

end OracleCount.RegularSecond.Spline
