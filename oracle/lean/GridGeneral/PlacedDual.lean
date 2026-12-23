module

public import GridGeneral.PlacedLimit

/-! # A lower bound for all placements

`dualC a b μ` is the infimum over s > 0 of c(a,b,1/s) + μ s, where s is the number of knots per
unit of length at the scale n^(-1/3). Weak duality: for every μ ≥ 0 and every placement r, the limit
of the risk plus μ l is at least the integral of `dualC`. If r attains the infimum at almost every
point for one μ, then r is a best placement.

The infimum is over s > 0. At s = 0 the Lean value of c(a,b,1/0) = c(a,b,0) is 0 by convention, and
the bound would be empty. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g r s : ℝ → ℝ} {a b c l μ : ℝ} {m : ℕ}

/-- Least cost per unit length at the price μ per knot. -/
def dualC (a b μ : ℝ) : ℝ := ⨅ s : {s : ℝ // 0 < s}, (gridC a b (1/s.1) + μ * s.1)

theorem dual_term_nonneg (a : ℝ) (hb : 0 ≤ b) (hμ : 0 ≤ μ) {s : ℝ} (hs : 0 < s) :
    0 ≤ gridC a b (1/s) + μ * s :=
  add_nonneg (gridC_nonneg a hb (by positivity)) (by positivity)

theorem dualC_le (a : ℝ) (hb : 0 ≤ b) (hμ : 0 ≤ μ) {s : ℝ} (hs : 0 < s) :
    dualC a b μ ≤ gridC a b (1/s) + μ * s :=
  ciInf_le (f := fun s : {s : ℝ // 0 < s} => gridC a b (1/s.1) + μ * s.1)
    ⟨0, by rintro _ ⟨s, rfl⟩; exact dual_term_nonneg a hb hμ s.2⟩ ⟨s, hs⟩

theorem dualC_nonneg (a : ℝ) (hb : 0 ≤ b) (hμ : 0 ≤ μ) : 0 ≤ dualC a b μ :=
  Real.iInf_nonneg fun s => dual_term_nonneg a hb hμ s.2

/-! ### Measurability -/

/-- The cost with m cells and s knots per unit of length. -/
def dualTerm (a b μ : ℝ) (m : ℕ) (s : ℝ) : ℝ := modelRisk a b (1/s) m / (m * (1/s)) + μ * s

/-- The model risk is continuous in the mesh. -/
theorem modelRisk_mesh_cont (a b : ℝ) (m : ℕ) :
    ContinuousOn (fun d => modelRisk a b d m) (Ioi 0) := by
  have h : Continuous fun d : ℝ => modelRisk (a * d^(3/2:ℝ)) b 1 m :=
    (modelRisk_continuous 1 m).comp ((continuous_const.mul
      (Real.continuous_rpow_const (by norm_num))).prodMk continuous_const)
  exact h.continuousOn.congr fun d hd => modelRisk_mesh a b (le_of_lt hd) m

theorem dualTerm_cont (a b μ : ℝ) (hm : 0 < m) : ContinuousOn (dualTerm a b μ m) (Ioi 0) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : ContinuousOn (fun s : ℝ => 1/s) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun s hs => ne_of_gt hs
  refine (((modelRisk_mesh_cont a b m).comp h1 fun s hs => one_div_pos.2 hs).div
    (continuousOn_const.mul h1) fun s hs => ?_).add (continuousOn_const.mul continuousOn_id)
  exact mul_ne_zero hm' (one_div_pos.2 hs).ne'

/-- Rational s suffice. -/
theorem dualC_countable (a : ℝ) (hb : 0 ≤ b) (hμ : 0 ≤ μ) :
    dualC a b μ = ⨅ q : {q : ℕ × ℚ // 0 < q.1 ∧ 0 < q.2}, dualTerm a b μ q.1.1 q.1.2 := by
  have : Nonempty {q : ℕ × ℚ // 0 < q.1 ∧ 0 < q.2} := ⟨⟨(1,1), one_pos, one_pos⟩⟩
  have : Nonempty {s : ℝ // 0 < s} := ⟨⟨1, one_pos⟩⟩
  have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
  refine le_antisymm (le_ciInf fun ⟨⟨m, q⟩, hm, hq⟩ => ?_) (le_ciInf fun ⟨s, hs⟩ => ?_)
  · have hq' : (0:ℝ) < q := by exact_mod_cast hq
    exact (dualC_le a hb hμ hq').trans (add_le_add (gridC_le a hb (by positivity) hm) le_rfl)
  · set I := ⨅ q : {q : ℕ × ℚ // 0 < q.1 ∧ 0 < q.2}, dualTerm a b μ q.1.1 q.1.2
    have hB : BddBelow (range fun q : {q : ℕ × ℚ // 0 < q.1 ∧ 0 < q.2} =>
        dualTerm a b μ q.1.1 q.1.2) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨⟨⟨m, q⟩, hm, hq⟩, rfl⟩
      have hq' : (0:ℝ) < q := by exact_mod_cast hq
      exact add_nonneg (unit_cost_nonneg a hb (by positivity) m) (by positivity)
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun ⟨m, hm⟩ => ?_
    rw [sub_le_iff_le_add]
    -- a smaller value at s gives a smaller value at a rational near s
    by_contra hlt
    have h1 : dualTerm a b μ m s < I := not_le.1 hlt
    have h2 := ((dualTerm_cont a b μ hm).continuousAt (Ioi_mem_nhds hs)).eventually_lt_const h1
    obtain ⟨u, v, ⟨hu, hv⟩, huv⟩ := (mem_nhds_iff_exists_Ioo_subset).1
      (h2.and (Ioi_mem_nhds hs))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hv
    obtain ⟨h3, h4⟩ := huv ⟨hu.trans hq1, hq2⟩
    exact absurd (ciInf_le hB ⟨(m, q), hm, by exact_mod_cast (show (0:ℝ) < q from h4)⟩)
      (not_le.2 h3)

theorem dualC_aemeas (hD : Dens f g) (hμ : 0 ≤ μ) :
    AEMeasurable (fun x => dualC |g x| (f x) μ) unitVol := by
  have h1 := dens_aemeas hD
  simp only [fun x => dualC_countable |g x| (hD.nonneg x) hμ]
  refine AEMeasurable.iInf fun q => ?_
  exact (((modelRisk_continuous _ _).measurable.comp_aemeasurable h1).div_const _).add_const _

/-! ### Weak duality -/

/-- The mesh function of a placement. -/
theorem Placement.meshFn (h : Placement r c) (hc : 0 < c) (hl : 0 < l) :
    MeshFn (fun x => 1 / (l * r x)) (1 / (c * l)) := by
  have h1 : Integrable r unitVol := h.int.1
  refine ⟨(h1.aestronglyMeasurable.aemeasurable.const_mul l).const_div 1, ?_, ?_⟩
  · filter_upwards [h.low] with x hx
    have h2 : c * l ≤ l * r x := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hx hl.le
    have h3 : 0 < c * l := by positivity
    exact ⟨one_div_pos.2 (h3.trans_le h2), one_div_le_one_div_of_le h3 h2⟩
  · simpa only [one_div_one_div] using h1.const_mul l

/-- The cost at the price μ, integrated. -/
theorem price_integral (hD : Dens f g) (hc : 0 < c) (hl : 0 < l) (hr : Placement r c) (μ : ℝ) :
    Integrable (fun x => gridC |g x| (f x) (1 / (l * r x)) + μ * (l * r x)) unitVol ∧
      ∫ x, (gridC |g x| (f x) (1 / (l * r x)) + μ * (l * r x)) ∂unitVol =
        placedConst f g r l + μ * l := by
  have h1 := (hr.meshFn hc hl).grid_integrable hD
  have h2 : Integrable (fun x => μ * (l * r x)) unitVol := (hr.int.1.const_mul l).const_mul μ
  refine ⟨h1.add h2, ?_⟩
  have h3 := hr.mass
  rw [intervalIntegral.integral_of_le zero_le_one] at h3
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, unitVol, h3, mul_one, placedConst,
    intervalIntegral.integral_of_le zero_le_one]

theorem dualC_integrable (hD : Dens f g) (hμ : 0 ≤ μ) :
    Integrable (fun x => dualC |g x| (f x) μ) unitVol := by
  have h1 : MeshFn (fun _ => (1:ℝ)) 1 :=
    ⟨aemeasurable_const, ae_of_all _ fun _ => ⟨one_pos, le_rfl⟩, integrable_const _⟩
  refine ((h1.grid_integrable hD).add (integrable_const μ)).mono'
    (dualC_aemeas hD hμ).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (dualC_nonneg _ (hD.nonneg x) hμ)]
  have := dualC_le |g x| (hD.nonneg x) hμ one_pos
  rwa [one_div_one, mul_one] at this

theorem dens_weak_duality (hD : Dens f g) (hc : 0 < c) (hl : 0 < l) (hr : Placement r c)
    (hμ : 0 ≤ μ) : ∫ x in (0:ℝ)..1, dualC |g x| (f x) μ ≤ placedConst f g r l + μ * l := by
  obtain ⟨h1, h2⟩ := price_integral hD hc hl hr μ
  rw [← h2, intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono_ae (dualC_integrable hD hμ) h1 (hr.low.mono fun x hx => ?_)
  exact dualC_le _ (hD.nonneg x) hμ (mul_pos hl (hc.trans_le hx))

theorem ext_dual (f : ℝ → ℝ) (μ : ℝ) :
    ∫ x in (0:ℝ)..1, dualC |(Ioc (0:ℝ) 1).indicator (deriv f) x| (ext f x) μ =
      ∫ x in (0:ℝ)..1, dualC |deriv f x| (f x) μ := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  rw [indicator_of_mem hx, ext_eq (Ioc_subset_Icc_self hx)]

/-- **Weak duality.** A lower bound for the limiting risk of every placement. -/
theorem placed_weak_duality (h : H1Density f) (hc : 0 < c) (hl : 0 < l) (hr : Placement r c)
    (hμ : 0 ≤ μ) : IntervalIntegrable (fun x => dualC |deriv f x| (f x) μ) volume 0 1 ∧
    ∫ x in (0:ℝ)..1, dualC |deriv f x| (f x) μ ≤
      (∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * r x))) + μ * l := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.congr (dualC_integrable h.dens hμ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [indicator_of_mem hx, ext_eq (Ioc_subset_Icc_self hx)]
  · have h1 := dens_weak_duality h.dens hc hl hr hμ
    rwa [ext_dual, ext_placedConst] at h1

/-- **A certificate.** If r attains the infimum almost everywhere for one price μ, no placement has
a smaller limiting risk. -/
theorem placed_optimal (h : H1Density f) (hl : 0 < l) (hμ : 0 ≤ μ) (hc : 0 < c)
    (hr : Placement r c) (hopt : ∀ᵐ x ∂unitVol, gridC |deriv f x| (f x) (1 / (l * r x)) +
      μ * (l * r x) = dualC |deriv f x| (f x) μ) {c' : ℝ} (hc' : 0 < c') (hs : Placement s c') :
    ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * r x)) ≤
      ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * s x)) := by
  have h1 := (placed_weak_duality h hc' hl hs hμ).2
  have h2 := (price_integral h.dens hc hl hr μ).2
  rw [ext_placedConst] at h2
  have h3 : ∫ x in (0:ℝ)..1, dualC |deriv f x| (f x) μ = placedConst f (deriv f) r l + μ * l := by
    rw [← h2, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    have hopt' : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), _ := hopt
    filter_upwards [hopt', ae_restrict_mem measurableSet_Ioc] with x h4 hx
    rw [indicator_of_mem hx, ext_eq (Ioc_subset_Icc_self hx), h4]
  rw [h3] at h1
  exact le_of_add_le_add_right h1

end OracleCount.GridGeneral
