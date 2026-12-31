module
public import RegularSecond.AIC.LogBiasCell

/-! # The Fisher coefficient and sharp KL bias remainder
See oracle/notes/regular-ranking.md sections 14.1 and 15.11. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A C : ℝ}

theorem bias_expansion (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
      |bias f m - fisher f f' / (24*(m:ℝ)^2)| ≤ K / (m^2*√m) := by
  obtain ⟨v,C,h,hv⟩ := hf.version
  have hp := hf.toUnitH1.prim hv
  have hi := info_integrable hf.toUnitH1 hc hb h.toSlopeL2
  have eq : (∫ x in (0:ℝ)..1, info f v x) = fisher f f' := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hv] with x hx hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    unfold info
    rw [hx (Set.Ioc_subset_Icc_self hu)]
  set B := slopeEnergy f'
  have bp : 0 < B := hf.nonuniform
  have cp := h.pos
  obtain ⟨D,dp,hd⟩ := hf.toUnitH1.bias_upper
  refine ⟨4*√B/c^2*D + (B + 3*C)/(2*c) + √B/c^2*B/24, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (√B/(c/2))] with m hm hu
  have mp : (0:ℝ) < m := by positivity
  have hs : √B / √m ≤ c/2 := (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hu)
  have es : ∑ j ∈ range m, energyCell v m j = B := by
    unfold energyCell
    rw [← integral_ucells hm h.sq.integrable_sq.intervalIntegrable,
      intervalIntegral.integral_of_le zero_le_one]
    exact h.energy
  have qs : ∑ j ∈ range m, cellSq f m j ≤ D / m^2 := by
    simpa only [bias_eq_bins hf.toUnitH1 hm,cellSq] using (hd m hm).2
  rw [← cellKL_sum hf.toUnitH1 hm, ← eq,integral_ucells hm hi,Finset.sum_div,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj =>
    cell_remainder hf.toUnitH1 hc hb h hp hm (mem_range.mp hj) hs).trans ?_)
  simp only [sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, es]
  calc
    _ ≤ 4*(√B/√m)/c^2 * (D/m^2) +
        (B / (m^2*√m) + 3*√m*(C/m) / m^2)/(2*c) +
        (√B/√m)/c^2 * B / (24*m^2) := by
          gcongr
          exact h.sum_wobble hm
    _ = _ := by
      field_simp
      ring_nf
      rw [sq_sqrt mp.le]
      ring

end OracleCount.RegularSecond.AIC.LogScore
