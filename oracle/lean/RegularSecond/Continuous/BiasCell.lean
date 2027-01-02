module
public import RegularSecond.LineFormula.Domain

/-! # Local interpolation between density mass and slope energy

On one bin the slope energy is controlled by the squared mass divided by
the cubed width and the squared error of projecting the slope. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Bias
open LineFormula

variable {f v g : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {h a η b R : ℝ} {j : ℤ}

def err (f : ℝ → ℝ) (h a : ℝ) (j : ℤ) :=
  ∫ x in cell h a j, (f x - avg f h a x)^2

def en (v : ℝ → ℝ) (h a : ℝ) (j : ℤ) :=
  ∫ x in cell h a j, v x^2

theorem err_nonneg : 0 ≤ err f h a j := integral_nonneg fun _ => sq_nonneg _
theorem en_nonneg : 0 ≤ en v h a j := integral_nonneg fun _ => sq_nonneg _

theorem decomp (hh : 0 < h) (hv : MemLp v 2 volume) (j : ℤ) (a : ℝ) :
    err v h a j = en v h a j - mass v h a j ^ 2 / h := by
  have := finite_cell h a j
  have h1 := hv.restrict (cell h a j)
  let c := mass v h a j / h
  have h2 : Integrable (fun x => v x ^ 2 - 2*c*v x) (volume.restrict (cell h a j)) :=
    h1.integrable_sq.sub ((h1.integrable one_le_two).const_mul _)
  unfold err en
  calc _ = ∫ x in cell h a j, v x ^ 2 - 2*c*v x + c^2 := by
        refine setIntegral_congr_fun (measurableSet_cell h a j) fun x hx => ?_
        rw [avg,(bin_eq_iff hh).mpr hx]; unfold c; ring
    _ = _ := by
      rw [integral_add h2 (integrable_const _),integral_sub h1.integrable_sq
        ((h1.integrable one_le_two).const_mul _),integral_const_mul,setIntegral_const_cell hh]
      unfold c mass; field_simp; ring

theorem expansion (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (H : Fits Ω h a)
    (hη : 0 < η) (j : ℤ) :
    |err f h a j - h^2/12 * en v h a j| ≤
      η * h^2 * en v h a j + (2 + 1/η) * h^2 * err v h a j := by
  obtain ⟨g,hg,hc⟩ := hf.exists_cellFtc hΩ
  have he := cell_bias H.1 ((memLp_congr_ae hg).mpr hf.sq) hf.slope (hc h a H) hη j
  have h1 : err g h a j = err f h a j := by
    have hm (k) : mass g h a k = mass f h a k := integral_congr_ae (ae_restrict_of_ae hg)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hg] with x hx
    simp only [avg,hx,hm]
  have h2 : (∫ x in cell h a j, avg v h a x ^ 2) = en v h a j - err v h a j := by
    rw [decomp H.1 hf.slope]
    unfold avg
    rw [setIntegral_step H.1 (fun k _ => (mass v h a k/h)^2), setIntegral_const_cell H.1]
    have := H.1
    field_simp; ring
  rw [h2] at he
  change |err g h a j - _| ≤ _ + (1+1/η)*(h^2 * err v h a j) at he
  rw [h1,abs_le] at he
  have hv : 0 ≤ err v h a j := err_nonneg
  have hu : 0 ≤ en v h a j := en_nonneg
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ η*h^2*err v h a j by positivity,
    show 0 ≤ η*h^2*en v h a j by positivity,show 0 ≤ h^2*err v h a j by positivity]

theorem oscillation (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (H : Fits Ω h a) (j : ℤ) :
    err f h a j ≤ 2 * √(h * en v h a j) * mass f h a j := by
  obtain ⟨g,hg,hc⟩ := hf.exists_cellFtc hΩ
  have hh := H.1
  let r := a + (j + 1)*h
  have hr : r ∈ cell h a j := ⟨by unfold r; linarith,le_rfl⟩
  let D := √(h * en v h a j)
  have hd : ∀ᵐ x ∂volume.restrict (cell h a j), |f x - g r| ≤ D := by
    filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem (measurableSet_cell h a j)] with x hx hxc
    have hs : Ioc x r ⊆ cell h a j := Ioc_subset_Ioc hxc.1.le le_rfl
    have he : g r - g x = ∫ t in Ioc x r, v t := by
      rw [hc h a H j x hxc r hr, intervalIntegral.integral_of_le hxc.2]
    have hk := sq_setIntegral_le (S := Ioc x r) (μ := volume) measure_Ioc_lt_top.ne
      (hf.slope.restrict _)
    rw [← he,Real.volume_real_Ioc_of_le hxc.2] at hk
    have hu : ∫ t in Ioc x r, v t ^ 2 ≤ en v h a j :=
      setIntegral_mono_set hf.slope.integrable_sq.integrableOn
        (.of_forall fun _ => sq_nonneg _) hs.eventuallySubset
    rw [← hx,abs_sub_comm]
    refine le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact hk.trans (mul_le_mul (by linarith [hxc.1]) hu
      (integral_nonneg fun _ => sq_nonneg _) hh.le)
  have := finite_cell h a j
  have h1 : h * (g r - D) ≤ mass f h a j := by
    rw [← setIntegral_const_cell (j := j) (a := a) hh]
    exact integral_mono_ae (integrable_const _) hf.integrable.integrableOn
      (hd.mono fun x hx => by linarith [abs_le.mp hx])
  have h2 : en f h a j ≤ (g r + D) * mass f h a j := by
    unfold en mass
    rw [← integral_const_mul]
    refine integral_mono_ae hf.sq.integrable_sq.integrableOn
      (hf.integrable.integrableOn.const_mul _) ?_
    filter_upwards [hd] with x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_le.mp hx]) (hf.nonneg x)
  rw [decomp hh hf.sq,sub_le_iff_le_add]
  refine h2.trans ?_
  have hm := mass_nonneg (h := h) (a := a) hf.nonneg j
  have h3 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hh).mpr (by rwa [mul_comm] : (g r-D)*h ≤ mass f h a j)) hm
  unfold D at *
  rw [div_mul_eq_mul_div,← sq] at h3
  linarith

theorem interpolation (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (H : Fits Ω h a) (j : ℤ) :
    en v h a j ≤ (2304 / h^3) * mass f h a j ^ 2 + 1248 * err v h a j := by
  have hh := H.1
  have h0 : 0 ≤ en v h a j := en_nonneg
  have h1 := (abs_le.mp (expansion hΩ hf H (by norm_num : (0:ℝ) < 1/24) j)).1
  have h2 := oscillation hΩ hf H j
  have h3 := sq_nonneg (h * √(h * en v h a j) - 48 * mass f h a j)
  rw [sub_sq,mul_pow,sq_sqrt (by positivity)] at h3
  apply le_of_mul_le_mul_left _ (show 0 < h^3 by positivity)
  rw [mul_add,← mul_assoc _ (2304/h^3),mul_div_cancel₀ _ (by positivity : h^3 ≠ 0)]
  linarith [mul_le_mul_of_nonneg_left h1 hh.le,mul_le_mul_of_nonneg_left h2 hh.le]

end OracleCount.RegularSecond.Continuous.Bias
