module

public import RegularSecond.LineFormula.Bias

/-! # Fractional Sobolev regularity implies a translation bound

Average the two-step path from x via y to x + t over y in (x, x + t].
All three points are inside the domain. No extension theorem is needed. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

variable {Ω : Set ℝ} {v : ℝ → ℝ} {α t : ℝ}

/-- Both arguments of a slope difference must be in Ω. -/
def overlap (Ω : Set ℝ) (t : ℝ) := Ω ∩ ((· + t) ⁻¹' Ω)

theorem measurable_overlap (hΩ : MeasurableSet Ω) (t : ℝ) : MeasurableSet (overlap Ω t) :=
  hΩ.inter (hΩ.preimage (measurable_id.add_const t))

/-- Intrinsic translation bound of order α for the slope. -/
def Shift (Ω : Set ℝ) (v : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
    ∫ x in overlap Ω t, (v (x + t) - v x) ^ 2 ≤ C * (t ^ α) ^ 2

def kernel (v : ℝ → ℝ) (α : ℝ) (p : ℝ × ℝ) :=
  (v p.1 - v p.2)^2 / |p.1 - p.2| ^ (1 + 2 * α)

/-- Finiteness of the intrinsic Gagliardo integral of the slope. -/
def Fractional (Ω : Set ℝ) (v : ℝ → ℝ) (α : ℝ) : Prop :=
  Integrable (kernel v α) ((volume.restrict Ω).prod (volume.restrict Ω))

theorem kernel_nonneg (v : ℝ → ℝ) (α : ℝ) (p : ℝ × ℝ) : 0 ≤ kernel v α p :=
  div_nonneg (sq_nonneg _) (by positivity)

private theorem local_bound (hα : 0 < α) (ht : 0 < t) {x y : ℝ} (hy : |x-y| ≤ t) :
    (v x - v y)^2 ≤ t ^ (1 + 2 * α) * kernel v α (x,y) := by
  by_cases h : x = y
  · rw [h, sub_self, zero_pow (by decide)]
    exact mul_nonneg (by positivity) (kernel_nonneg _ _ _)
  have hxy := abs_pos.mpr (sub_ne_zero.mpr h)
  calc
    _ = |x-y| ^ (1 + 2 * α) * kernel v α (x,y) := by
      unfold kernel
      exact (mul_div_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow hxy.le hy (by positivity))
      (kernel_nonneg _ _ _)

private theorem segment (hΩ : Ω.OrdConnected) (hα : 0 < α)
    (ht : 0 < t) {x : ℝ} (hx : x ∈ overlap Ω t)
    (hi : IntegrableOn (fun y => kernel v α (x,y)) Ω)
    (hj : IntegrableOn (fun y => kernel v α (x+t,y)) Ω) :
    (v (x+t) - v x)^2 ≤ 2 * (t ^ α)^2 *
      ((∫ y in Ω, kernel v α (x,y)) + ∫ y in Ω, kernel v α (x+t,y)) := by
  have sub : Ioc x (x+t) ⊆ Ω := Ioc_subset_Icc_self.trans (hΩ.out hx.1 hx.2)
  have hi' := hi.mono_set sub
  have hj' := hj.mono_set sub
  let L := 2 * t ^ (1 + 2 * α)
  have hL : 0 ≤ L := by unfold L; positivity
  have h : (∫ _y in Ioc x (x+t), (v (x+t) - v x)^2) ≤
      ∫ y in Ioc x (x+t), L * (kernel v α (x,y) + kernel v α (x+t,y)) := by
    refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      ((hi'.add hj').const_mul L) measurableSet_Ioc fun y hy => ?_
    have h₁ := local_bound (v := v) hα ht
      (show |x-y| ≤ t by rw [abs_le]; constructor <;> linarith [hy.1,hy.2])
    have h₂ := local_bound (v := v) hα ht
      (show |x+t-y| ≤ t by rw [abs_le]; constructor <;> linarith [hy.1,hy.2])
    unfold L
    linarith [sq_nonneg (v x + v (x+t) - 2 * v y)]
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul, add_sub_cancel_left,
    integral_const_mul, integral_add hi' hj'] at h
  apply le_of_mul_le_mul_left _ ht
  refine h.trans (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (setIntegral_mono_set hi (.of_forall fun _ => kernel_nonneg _ _ _)
      sub.eventuallySubset) (setIntegral_mono_set hj (.of_forall fun _ => kernel_nonneg _ _ _)
      sub.eventuallySubset)) hL) ?_)
  rw [show L = t * (2 * (t ^ α) ^ 2) by
    unfold L
    rw [rpow_add ht, rpow_one, two_mul α, rpow_add ht]
    ring]
  exact (mul_assoc _ _ _).le

/-- On any interval, the squared L² increment is at most four times
the Gagliardo integral times t^(2α). -/
theorem Fractional.shift (H : Fractional Ω v α) (hΩ : MeasurableSet Ω)
    (hc : Ω.OrdConnected) (hα : 0 < α) : Shift Ω v α := by
  let g (x : ℝ) := ∫ y in Ω, kernel v α (x,y)
  let G := Ω.indicator g
  have hg : IntegrableOn g Ω := Integrable.integral_prod_left H
  have hi : Integrable G := (integrable_indicator_iff hΩ).mpr hg
  have hn (x) : 0 ≤ G x := indicator_nonneg (fun y _ =>
    integral_nonneg fun _ => kernel_nonneg _ _ _) x
  refine ⟨4 * ∫ x, G x, by exact mul_nonneg (by norm_num) (integral_nonneg hn), fun t ht => ?_⟩
  have h₀ := ht.1
  let K := 2 * (t ^ α)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hi' := hi.comp_add_right t
  have hR : Integrable (fun x => K * (G x + G (x+t))) := (hi.add hi').const_mul K
  by_cases hs : IntegrableOn (fun x => (v (x+t) - v x)^2) (overlap Ω t)
  swap
  · rw [integral_undef hs]
    have := integral_nonneg (μ := volume) (f := G) hn
    positivity
  have h₁ := (ae_restrict_iff' hΩ).mp (Integrable.prod_right_ae H)
  have h₂ := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae h₁
  refine le_trans (integral_mono_ae hs hR.integrableOn ?_) ?_
  · filter_upwards [ae_restrict_mem (measurable_overlap hΩ t),
      ae_restrict_of_ae h₁,ae_restrict_of_ae h₂] with x hx hx₁ hx₂
    change _ ≤ K * (G x + G (x+t))
    have hx' : x + t ∈ Ω := hx.2
    unfold G
    rw [indicator_of_mem hx.1,indicator_of_mem hx']
    exact segment hc hα h₀ hx (hx₁ hx.1) (hx₂ hx')
  · refine (setIntegral_le_integral hR (.of_forall fun x =>
      mul_nonneg hK (add_nonneg (hn x) (hn (x+t))))).trans ?_
    rw [integral_const_mul, integral_add hi hi', integral_add_right_eq_self]
    unfold K
    exact le_of_eq (by ring)

end OracleCount.RegularSecond.Modulus
