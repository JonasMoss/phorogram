module

public import GridH1.ZeroBound
public import GridH1.CountOrder

/-! # The largest count for a density in H¹[0,1] with zeros

The upper bound of `ZeroBound` for `H1Density`, and the version with pointwise bounds on f' near
the zeros. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f : ℝ → ℝ} {z : ℝ}

theorem PowerZero.extend (h : PowerZero f (deriv f) z) :
    PowerZero (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) z := by
  obtain ⟨α, c, C, r₀, hα, hα2, hc, hr₀, h1, h2⟩ := h
  refine ⟨α, c, C, r₀, hα, hα2, hc, hr₀, fun x hx hd => ?_, fun r hr hr0 => ?_⟩
  · rw [ext_eq hx]; exact h1 x hx hd
  · refine le_trans (le_of_eq (setIntegral_congr_ae (measurableSet_Icc.inter measurableSet_Icc) ?_))
      (h2 r hr hr0)
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with x hx hm
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hm.1.1.lt_of_ne' hx, hm.1.2⟩)]

/-- **Upper bound in mean for a density with zeros.** Let f be a density in H¹[0,1] such that each
zero z of f in [0,1] has an exponent α < 2: near z the ratio of f and |x-z|^α is bounded above and
below, and the integral of f'² over [z-r,z+r] is at most C r^(2α-1). Then for grids with
n^{1/3} ≤ G ≤ C₀ n^{3/4} the largest number of occupied bins has mean at most C n^{4/15} G^{1/5}. -/
theorem grid_upper_zero (h : H1Density f)
    (hzero : ∀ z ∈ Icc (0:ℝ) 1, f z = 0 → PowerZero f (deriv f) z) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ C₀*(n:ℝ)^(3/4:ℝ) →
      ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  have h1 := max_upper_zero h.dens (fun z hz h0 => (hzero z hz (by rwa [ext_eq hz] at h0)).extend)
    hC₀
  simpa only [(ext_counts f _ _).2, h.law_ext] using h1

theorem abs_rpow_integral {p r : ℝ} (hp : -1 < p) (hr : 0 ≤ r) :
    IntegrableOn (fun x => |x-z|^p) (Icc (z-r) (z+r)) ∧
      ∫ x in Icc (z-r) (z+r), |x-z|^p = 2*(r^(p+1)/(p+1)) := by
  have i1 : IntervalIntegrable (fun t : ℝ => |t|^p) volume 0 r :=
    by
    have h : IntervalIntegrable (fun t : ℝ => t^p) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' hp
    refine h.congr fun t ht => ?_
    rw [uIoc_of_le hr] at ht
    simp only [abs_of_pos ht.1]
  have e1 : ∫ t in (0:ℝ)..r, |t|^p = r^(p+1)/(p+1) := by
    rw [intervalIntegral.integral_congr (g := fun t => t^p) fun t ht => by
      rw [uIcc_of_le hr] at ht; simp only [abs_of_nonneg ht.1]]
    rw [integral_rpow (.inl hp), zero_rpow (by linarith), sub_zero]
  have i2 : IntervalIntegrable (fun t : ℝ => |t|^p) volume (-r) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun t : ℝ => |t|^p)).mp i1
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  have e2 : ∫ t in (-r)..0, |t|^p = r^(p+1)/(p+1) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := r) fun t : ℝ => |t|^p
    simp only [abs_neg, neg_zero] at this
    rw [← this, e1]
  have i3 := i2.trans i1
  have i4 : IntervalIntegrable (fun x => |x-z|^p) volume (z-r) (z+r) := by
    have := i3.comp_sub_right z
    rwa [neg_add_eq_sub, add_comm r z] at this
  have hle : z-r ≤ z+r := by linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp i4, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_right (fun t => |t|^p) z, sub_sub_cancel_left,
    add_sub_cancel_left, ← intervalIntegral.integral_add_adjacent_intervals i2 i1, e1, e2]
  ring

/-- Pointwise bounds for f and f' near a zero give `PowerZero`. -/
theorem powerZero_of_deriv {α c C r₀ : ℝ} (hα : 1/2 < α) (hα2 : α < 2) (hc : 0 < c)
    (hr₀ : 0 < r₀) (hf : ∀ x ∈ Icc (0:ℝ) 1, |x-z| ≤ r₀ → c*|x-z|^α ≤ f x ∧ f x ≤ C*|x-z|^α)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, x ≠ z → |x-z| ≤ r₀ → |deriv f x| ≤ C*|x-z|^(α-1)) :
    PowerZero f (deriv f) z := by
  have hq : 0 < 2*α-1 := by linarith
  refine ⟨α, c, max C (C^2*(2/(2*α-1))), r₀, by linarith, hα2, hc, hr₀, fun x hx h => ?_, ?_⟩
  · refine ⟨(hf x hx h).1, (hf x hx h).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro r hr hr0
    obtain ⟨i, e⟩ := abs_rpow_integral (z := z) (p := 2*α-2) (r := r) (by linarith) hr.le
    have hm : MeasurableSet (Icc (0:ℝ) 1 ∩ Icc (z-r) (z+r)) :=
      measurableSet_Icc.inter measurableSet_Icc
    have h0 : ∀ᵐ x : ℝ, x ≠ z := by simp [ae_iff]
    calc ∫ x in Icc 0 1 ∩ Icc (z-r) (z+r), deriv f x ^ 2
        ≤ ∫ x in Icc 0 1 ∩ Icc (z-r) (z+r), C^2*|x-z|^(2*α-2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            ((i.mono_set inter_subset_right).const_mul _) ?_
          filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem hm] with x hx hxm
          have h1 : |x-z| ≤ r := abs_le.mpr ⟨by linarith [hxm.2.1], by linarith [hxm.2.2]⟩
          have h2 := hd x hxm.1 hx (h1.trans hr0)
          have h3 : 0 < |x-z| := abs_pos.mpr (sub_ne_zero.mpr hx)
          calc deriv f x ^ 2 = |deriv f x|^2 := (sq_abs _).symm
            _ ≤ (C*|x-z|^(α-1))^2 := by gcongr
            _ = C^2*|x-z|^(2*α-2) := by
              rw [mul_pow, ← rpow_mul_natCast h3.le]; congr 2; push_cast; ring
      _ ≤ ∫ x in Icc (z-r) (z+r), C^2*|x-z|^(2*α-2) :=
          setIntegral_mono_set (i.const_mul _) (ae_of_all _ fun _ => by positivity)
            (Filter.Eventually.of_forall inter_subset_right)
      _ = C^2*(2/(2*α-1))*r^(2*α-1) := by
          rw [integral_const_mul, e, show 2*α-2+1 = 2*α-1 by ring]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **The upper bound of Theorem D3 for α < 2, in mean.** The exponent and the constants may
differ from zero to zero. -/
theorem grid_upper_power (h : H1Density f)
    (hzero : ∀ z ∈ Icc (0:ℝ) 1, f z = 0 → ∃ α c C r₀ : ℝ, 1/2 < α ∧ α < 2 ∧ 0 < c ∧ 0 < r₀ ∧
      (∀ x ∈ Icc (0:ℝ) 1, |x-z| ≤ r₀ → c*|x-z|^α ≤ f x ∧ f x ≤ C*|x-z|^α) ∧
      ∀ x ∈ Icc (0:ℝ) 1, x ≠ z → |x-z| ≤ r₀ → |deriv f x| ≤ C*|x-z|^(α-1))
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ C₀*(n:ℝ)^(3/4:ℝ) →
      ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  refine grid_upper_zero h (fun z hz h0 => ?_) hC₀
  obtain ⟨α, c, C, r₀, h1, h2, h3, h4, h5, h6⟩ := hzero z hz h0
  exact powerZero_of_deriv h1 h2 h3 h4 h5 h6

end OracleCount.GridH1
