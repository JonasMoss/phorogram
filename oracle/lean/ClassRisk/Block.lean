import ClassRisk.Basic

/-! # A block of mass 1/n

`block h H` is a block of height H on [0,h) on top of a constant, with total mass 1. If H = L h^(-b), where b = 1/p - α,
it is in the class. If its mass is 1/n, its sample law is at least (1-1/n)^n times the uniform law. -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.ClassRisk
open GeneralPilot LocalMinimax NoUniform

variable {α p L h H : ℝ}

/-- The density 1 - Hh + H 1[0,h). -/
def block (h H : ℝ) (x : ℝ) : ℝ := (1 - H*h) + (Ico (0:ℝ) h).indicator (fun _ => H) x

theorem block_meas : Measurable (block h H) :=
  measurable_const.add (measurable_const.indicator measurableSet_Ico)

theorem block_low (hH : 0 ≤ H) (x : ℝ) : 1 - H*h ≤ block h H x :=
  le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hH) x)

theorem block_high (hh : 0 ≤ h) (hH : 0 ≤ H) (x : ℝ) : block h H x ≤ 1 + H := by
  have : (Ico (0:ℝ) h).indicator (fun _ => H) x ≤ H := indicator_le_self' (fun _ _ => hH) x
  have := mul_nonneg hH hh
  unfold block; linarith

theorem block_mass (hh : 0 ≤ h) (h1 : h ≤ 1) : ∫ x in (0:ℝ)..1, block h H x = 1 := by
  have hi : Integrable ((Ico (0:ℝ) h).indicator fun _ => H) (volume.restrict (Ioc 0 1)) :=
    (integrable_const H).indicator measurableSet_Ico
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp only [block]
  rw [integral_add (integrable_const _) hi, integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right h1)]
  simp [hh, mul_comm]

/-- A step of length k changes the block only on a set of length min(h,k). -/
theorem block_steps (hH : 0 ≤ H) (hp : 0 < p) {k : ℝ} (hk : 0 < k) :
    ∫⁻ x in Icc 0 (1-k), ENNReal.ofReal (|block h H (x+k) - block h H x|^p) ≤
      ENNReal.ofReal (H^p * min h k) := by
  have h1 : ∀ x ∈ Icc 0 (1-k), ENNReal.ofReal (|block h H (x+k) - block h H x|^p) ≤
      (Ico (h - min h k) h).indicator (fun _ => ENNReal.ofReal (H^p)) x := by
    intro x hx
    by_cases hx1 : x < h
    · by_cases hx2 : x + k < h
      · have e1 : x ∈ Ico 0 h := ⟨hx.1, hx1⟩
        have e2 : x + k ∈ Ico 0 h := ⟨by linarith [hx.1], hx2⟩
        simp [block, e1, e2, indicator_of_mem, Real.zero_rpow hp.ne']
      · have e1 : x ∈ Ico 0 h := ⟨hx.1, hx1⟩
        have e2 : x + k ∉ Ico 0 h := fun h => hx2 h.2
        have e3 : x ∈ Ico (h - min h k) h := by
          refine ⟨?_, hx1⟩
          rcases min_choice h k with h | h <;> rw [h] <;> linarith [hx.1]
        rw [indicator_of_mem e3, block, block, indicator_of_mem e1, indicator_of_notMem e2]
        simp [abs_of_nonneg hH]
    · have e1 : x ∉ Ico 0 h := fun h => hx1 h.2
      have e2 : x + k ∉ Ico 0 h := fun h => hx1 (by linarith [h.2])
      simp [block, e1, e2, Real.zero_rpow hp.ne']
  calc _ ≤ ∫⁻ x in Icc 0 (1-k), (Ico (h - min h k) h).indicator (fun _ => ENNReal.ofReal (H^p)) x :=
        setLIntegral_mono' measurableSet_Icc h1
    _ ≤ ∫⁻ x, (Ico (h - min h k) h).indicator (fun _ => ENNReal.ofReal (H^p)) x := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, sub_sub_cancel,
        ENNReal.ofReal_mul (Real.rpow_nonneg hH _)]

/-- min(h,k) ≤ h^s k^t for s + t = 1. -/
theorem min_le_rpow {k s t : ℝ} (hh : 0 < h) (hk : 0 < k) (hs : 0 ≤ s) (ht : 0 ≤ t) (e : s + t = 1) :
    min h k ≤ h^s * k^t := by
  have h0 : 0 < min h k := lt_min hh hk
  calc min h k = min h k ^ s * min h k ^ t := by rw [← Real.rpow_add h0, e, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h0.le (min_le_left _ _) hs)
      (Real.rpow_le_rpow h0.le (min_le_right _ _) ht) (by positivity) (by positivity)

/-- **The block is in the class.** -/
theorem block_class (hα : 0 ≤ α) (hp : 0 < p) (hL : 0 < L) (hb : 0 ≤ 1/p - α) (hh : 0 < h) (h1 : h ≤ 1)
    (hm : L * h^(-(1/p-α)) * h ≤ 1) : InClass α p L (block h (L * h^(-(1/p-α)))) := by
  have hH : 0 ≤ L * h^(-(1/p-α)) := by positivity
  refine .of_bdd block_meas (fun x => (sub_nonneg.mpr hm).trans (block_low hH x)) (block_high hh.le hH)
    (block_mass hh.le h1) fun k hk => (block_steps hH hp hk.1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk0 := hk.1
  have h2 := min_le_rpow (s := (1/p-α)*p) (t := α*p) hh hk0 (by positivity) (by positivity) (by field_simp; ring)
  calc _ ≤ (L * h^(-(1/p-α)))^p * (h^((1/p-α)*p) * k^(α*p)) := by gcongr
    _ = (L*k^α)^p := by
      rw [Real.mul_rpow hL.le (by positivity), Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul hh.le,
        ← Real.rpow_mul hk0.le]
      have : h^(-(1/p-α)*p) * h^((1/p-α)*p) = 1 := by rw [← Real.rpow_add hh, ← add_mul, neg_add_cancel, zero_mul, Real.rpow_zero]
      linear_combination L^p * k^(α*p) * this

/-- The uniform density is in the class. -/
theorem one_class (hp : 0 < p) : InClass α p L fun _ => 1 :=
  .of_bdd measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) (by simp) fun k _ => by
    simp [Real.zero_rpow hp.ne']

/-- **The sample law of the block** is at least (1-Hh)^n times the uniform law. -/
theorem block_law (hh : 0 ≤ h) (hH : 0 ≤ H) (hm : H*h ≤ 1) (n : ℕ) :
    ENNReal.ofReal ((1-H*h)^n) • (Measure.pi fun _ : Fin n => unif) ≤ sampleLaw (block h H) n := by
  have h0 : 0 ≤ 1 - H*h := sub_nonneg.mpr hm
  have e : sampleLaw (block h H) n = (Measure.pi fun _ => unif).withDensity fun X => ENNReal.ofReal (dens (block h H) X) :=
    iid_density (μ := unif) block_meas (fun x => h0.trans (block_low hH x)) (block_high hh hH)
  rw [e, ← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun X => ENNReal.ofReal_le_ofReal ?_)
  calc (1-H*h)^n = ∏ _i : Fin n, (1-H*h) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => h0) fun _ _ => block_low hH _

theorem one_law (n : ℕ) : sampleLaw (fun _ => 1) n = Measure.pi fun _ : Fin n => unif := by
  simp [sampleLaw, iidLaw, densLaw]

/-- The squared distance of the block to the uniform density. -/
theorem block_dist (_hh : 0 ≤ h) (h1 : h ≤ 1/2) (hH : 0 ≤ H) :
    ENNReal.ofReal (H^2*h/4) ≤ ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal ((1 - block h H x)^2) := by
  calc _ = ∫⁻ _x in Ioo (0:ℝ) h, ENNReal.ofReal (H^2/4) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ∫⁻ x in Ioo (0:ℝ) h, ENNReal.ofReal ((1 - block h H x)^2) := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx => ENNReal.ofReal_le_ofReal ?_
        rw [block, indicator_of_mem (Ioo_subset_Ico_self hx)]
        nlinarith [mul_le_mul_of_nonneg_left h1 hH, mul_nonneg hH _hh]
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by linarith)))

end OracleCount.ClassRisk
