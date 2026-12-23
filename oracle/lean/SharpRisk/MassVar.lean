module

public import SharpRisk.Basic
public import H1Counts.Upper

/-! # The variance of a bin count

The exact second moment of the mass error of a fixed bin. `Dens.mass_var` has the upper bound
only. The crude lower bound for the risk of the linear density needs the other direction. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ}

/-- The law of the bin has the mass given by the distribution function. -/
theorem densLaw_Ico (hD : Dens f g) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (densLaw f).real (Ico l r) = prim f r - prim f l := by
  rw [measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico]
  have h1 : (Ico l r ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc l r := by
    have h2 : ∀ᵐ x : ℝ, x ≠ l := Measure.ae_ne volume l
    have h3 : ∀ᵐ x : ℝ, x ≠ r := Measure.ae_ne volume r
    filter_upwards [h2, h3] with x hx hx'
    refine ⟨fun h => ⟨h.1.1.lt_of_ne hx.symm, h.1.2.le⟩, fun h => ?_⟩
    exact ⟨⟨h.1.le, h.2.lt_of_ne hx'⟩, hl.trans_lt h.1, h.2.trans hr⟩
  rw [Measure.restrict_congr_set h1, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hD.nonneg) hD.cont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le hlr, ← prim_sub hD.cont]

/-- The variance of the mass of a fixed bin. -/
theorem mass_var_eq (hD : Dens f g) (hn : 0 < n) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : (∫ X, massErr f X l r ^ 2 ∂iidLaw (densLaw f) n) =
      (prim f r - prim f l) * (1 - (prim f r - prim f l)) / n := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set p := prim f r - prim f l with hp
  let I := (Ico l r).indicator (fun _ : ℝ => (1:ℝ))
  have hIi : Integrable I (densLaw f) := (integrable_const 1).indicator measurableSet_Ico
  have hIp : (∫ x, I x ∂densLaw f) = p := by
    unfold I
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      densLaw_Ico hD hl hlr hr]
  let Y := fun x => I x - p
  have hYm : Measurable Y := (measurable_const.indicator measurableSet_Ico).sub_const p
  have hI01 (x) : I x = 0 ∨ I x = 1 := by
    unfold I; by_cases h : x ∈ Ico l r <;> simp [h]
  have hY2 : MemLp Y 2 (densLaw f) := MemLp.of_bound hYm.aestronglyMeasurable (1+|p|)
    (Eventually.of_forall fun x => by
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rcases hI01 x with h | h <;> simp [h])
  have hY0 : (∫ x, Y x ∂densLaw f) = 0 := by
    unfold Y; rw [integral_sub hIi (integrable_const _), hIp]; simp
  have hvar : variance Y (densLaw f) = p*(1-p) := by
    rw [variance_of_integral_eq_zero hYm.aemeasurable hY0]
    have h1 (x) : Y x ^ 2 = (1-2*p)*I x + p^2 := by
      rcases hI01 x with h | h <;> simp only [Y, h] <;> ring
    simp_rw [h1]
    rw [integral_add (hIi.const_mul _) (integrable_const _), integral_const_mul, hIp]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hsum (X : Fin n → ℝ) : massErr f X l r = (∑ i, Y (X i))/n := by
    unfold massErr sampleMass Y I
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hn'.ne']
    simp only [indicator_apply, mem_Ico]; rfl
  have hLp (i : Fin n) : MemLp (fun X : Fin n → ℝ => Y (X i)) 2 (iidLaw (densLaw f) n) :=
    hY2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => densLaw f) i)
  have hLs : MemLp (∑ i, fun X : Fin n → ℝ => Y (X i)) 2 (iidLaw (densLaw f) n) :=
    memLp_finsetSum' _ fun i _ => hLp i
  have hv := variance_sum_pi (μ := fun _ : Fin n => densLaw f) (X := fun _ => Y) fun _ => hY2
  have hmean : (∫ X, (∑ i, fun X : Fin n → ℝ => Y (X i)) X ∂iidLaw (densLaw f) n) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hLp i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := measurePreserving_eval (fun _ : Fin n => densLaw f) i
    rw [← hY0]
    conv_rhs => rw [← h1.map_eq]
    rw [integral_map h1.measurable.aemeasurable hYm.aestronglyMeasurable]; rfl
  change variance (∑ i, fun X : Fin n → ℝ => Y (X i)) (iidLaw (densLaw f) n) = _ at hv
  rw [variance_of_integral_eq_zero hLs.aemeasurable hmean] at hv
  simp only [Finset.sum_apply] at hv
  simp_rw [hsum, div_pow]
  rw [integral_div, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvar]
  field_simp

end OracleCount.SharpRisk
