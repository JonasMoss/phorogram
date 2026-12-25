module

public import TameBins.SparseEndsArm
public import TameBins.MomentMain
import Mathlib.Tactic

/-!
# An end of index one exists

If `ψ ≤ C u ^ (-α)` with an `α > 1` on every arm, then `ell f` has a finite moment of positive
order, so the index of `f` is not one (`index_ne_one`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Ends

variable {f : ℝ → ℝ} {e : End} {Q : Set ℝ} {a q C R : ℝ}

/-- On an arm `ell f` is at most a multiple of `u`. -/
theorem ell_le (hf : Shape f) (h : Arm f e a) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ u ∈ Ici a, ell f (e.pt u) ≤ K * u := by
  refine ⟨|e.z| + 1 + (poles_finite hf).toFinset.card * 2, by positivity, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := h.one_le.trans hu
  have hexp : ∀ s : ℝ, |s| = 1 → Real.exp (s * u) ≤ Real.exp u := fun s hs =>
    Real.exp_le_exp.2 (by nlinarith [(abs_le.1 hs.le).2])
  have h1 : Real.posLog (e.pt u) ≤ (|e.z| + 1) * u := by
    have h2 : |e.pt u| ≤ (1 + |e.z|) * Real.exp u := by
      have h3 := abs_sub_abs_le_abs_sub (e.pt u) e.z
      rw [e.dist_pt] at h3
      have h4 := hexp e.ρ e.abs_rho
      have h5 := Real.one_le_exp (zero_le_one.trans hu1)
      nlinarith [abs_nonneg e.z]
    have h3 : 1 ≤ (1 + |e.z|) * Real.exp u := one_le_mul_of_one_le_of_one_le
      (by linarith [abs_nonneg e.z]) (Real.one_le_exp (zero_le_one.trans hu1))
    rw [← Real.posLog_abs]
    refine (Real.posLog_le_posLog (by linarith [abs_nonneg (e.pt u)]) h2).trans ?_
    rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (by linarith)]),
      Real.log_mul (by positivity) (Real.exp_pos u).ne', Real.log_exp]
    have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 + |e.z| by positivity)
    nlinarith [abs_nonneg e.z]
  have h2 : ∀ s ∈ (poles_finite hf).toFinset, Real.posLog (e.pt u - s)⁻¹ ≤ 2 * u := by
    intro s hs
    have h3 : gap f (e.pt u) ≤ |e.pt u - s| := by
      rw [← Real.dist_eq]
      exact Metric.infDist_le_dist_of_mem (.inr ((poles_finite hf).mem_toFinset.1 hs))
    have h4 := (h.lower u hu).trans h3
    have h5 : |(e.pt u - s)⁻¹| ≤ 2 * Real.exp u := by
      rw [abs_inv]
      refine (inv_anti₀ (by positivity) h4).trans ?_
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
      gcongr
      exact Real.exp_le_exp.1 (hexp (-e.ρ) (by rw [abs_neg, e.abs_rho]))
    have h6 : 1 ≤ 2 * Real.exp u := by
      linarith [Real.one_le_exp (zero_le_one.trans hu1)]
    rw [← Real.posLog_abs]
    refine (Real.posLog_le_posLog (by linarith [abs_nonneg (e.pt u - s)⁻¹]) h5).trans ?_
    rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (by linarith)]),
      Real.log_mul two_ne_zero (Real.exp_pos u).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  rw [ell_eq_sum hf]
  have h3 := Finset.sum_le_card_nsmul _ _ _ h2
  rw [nsmul_eq_mul] at h3
  linarith

theorem light_moment (hf : Shape f) (h : Arm f e a) (hs : Light (e.psi f) a) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), IntegrableOn (fun x => ell f x ^ q * f x) (e.arm a) := by
  obtain ⟨α, C, hα, hC, h1⟩ := hs
  obtain ⟨K, hK, h2⟩ := ell_le hf h
  have ha0 : 0 < a := one_pos.trans_le h.one_le
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < α - 1 by linarith)] with q hq
  rw [End.arm, e.integrableOn_slice measurableSet_Ioi]
  refine ((integrableOn_Ioi_rpow_of_lt (show q - α < -1 by linarith [hq.2]) ha0).const_mul
    (K ^ q * C)).mono' ?_ ?_
  · have hm := (((measurable_ell hf).pow_const q).mul hf.density.meas).comp
      e.continuous_pt.measurable
    have hm' : Measurable fun u => Real.exp (e.ρ * u) := by fun_prop
    exact (hm'.mul hm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := ha0.trans hu
    have h3 := ell_nonneg f (e.pt u)
    have h4 := psi_nonneg hf.density e u
    have h5 : e.psi (fun x => ell f x ^ q * f x) u = ell f (e.pt u) ^ q * e.psi f u := by
      simp only [End.psi]; ring
    rw [h5, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h3 _) h4)]
    calc _ ≤ (K * u) ^ q * (C * u ^ (-α)) :=
          mul_le_mul (Real.rpow_le_rpow h3 (h2 u (le_of_lt hu)) hq.1.le) (h1 u (le_of_lt hu)) h4
            (Real.rpow_nonneg (mul_nonneg hK hu0.le) _)
      _ = _ := by
        rw [Real.mul_rpow hK hu0.le, sub_eq_add_neg, Real.rpow_add hu0]; ring

theorem integrableOn_ell (hf : Shape f) (R : ℝ) : IntegrableOn (ell f) (Icc (-R) R) := by
  rcases lt_or_ge R (-R) with h | h
  · rw [Icc_eq_empty (not_le.2 h)]; exact integrableOn_empty
  rw [ell_eq_sum hf]
  refine (Real.continuous_posLog.integrableOn_Icc).add (integrable_finsetSum _ fun s _ => ?_)
  have h1 : IntervalIntegrable (fun x => Real.log (x - s)) volume (-R) R := by
    have := (intervalIntegral.intervalIntegrable_log' (a := -R - s) (b := R - s)).comp_sub_right s
    simpa using this
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le h).1 h1
  refine ((h2.neg.add h2.abs).const_mul 2⁻¹).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.neg_apply]
  rw [← Real.half_mul_log_add_log_abs, Real.log_inv, abs_neg]

theorem rest_moment (hf : Shape f) (hQ : MeasurableSet Q) (hC : ∀ x ∈ Q, f x ≤ C)
    (hR : ∀ x ∈ Q, x ∉ Icc (-R) R → f x = 0) (h0 : 0 < q) (h1 : q ≤ 1) :
    IntegrableOn (fun x => ell f x ^ q * f x) Q := by
  have hm : Measurable fun x => ell f x ^ q * f x :=
    ((measurable_ell hf).pow_const q).mul hf.density.meas
  rw [← inter_union_sdiff Q (Icc (-R) R)]
  refine IntegrableOn.union ?_ ?_
  · have h2 : IntegrableOn (fun x => |C| * (1 + ell f x)) (Icc (-R) R) :=
      ((integrableOn_const (C := (1 : ℝ)) (by simp)).add (integrableOn_ell hf R)).const_mul _
    replace h2 := h2.mono_set (inter_subset_right (s := Q))
    refine h2.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hQ.inter measurableSet_Icc)] with x hx
    have h3 := ell_nonneg f x
    have h4 := hf.density.nonneg x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h3 _) h4), mul_comm]
    refine mul_le_mul ((hC x hx.1).trans (le_abs_self C)) ?_ (Real.rpow_nonneg h3 _) (abs_nonneg C)
    rcases le_total (ell f x) 1 with h5 | h5
    · linarith [Real.rpow_le_one h3 h5 h0.le]
    · have := Real.rpow_le_rpow_of_exponent_le h5 h1
      rw [Real.rpow_one] at this
      linarith
  · refine integrableOn_zero.congr_fun (fun x hx => ?_) (hQ.diff measurableSet_Icc)
    simp [hR x hx.1 hx.2]

/-- **Lemma A3.** -/
theorem index_ne_one (hf : Shape f) (E : Finset End) (hE : ∀ e ∈ E, Arm f e a ∧ Light (e.psi f) a)
    (hQ : MeasurableSet Q) (hC : ∀ x ∈ Q, f x ≤ C) (hR : ∀ x ∈ Q, x ∉ Icc (-R) R → f x = 0)
    (hcov : ∀ x, x ∈ Q ∨ ∃ e ∈ E, x ∈ e.arm a) : index f ≠ 1 := by
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ e ∈ E, IntegrableOn (fun x => ell f x ^ q * f x) (e.arm a) :=
    (Finset.eventually_all E).2 fun e he => light_moment hf (hE e he).1 (hE e he).2
  obtain ⟨q, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT one_pos)).exists
  have h4 : Integrable fun x => ell f x ^ q * f x := by
    rw [← integrableOn_univ]
    refine ((rest_moment hf hQ hC hR h3.1 h3.2).union
      (integrableOn_finset_iUnion.2 h2)).mono_set fun x _ => ?_
    exact (hcov x).imp id fun ⟨e, he, hx⟩ => mem_iUnion₂.2 ⟨e, he, hx⟩
  have h5 : (q.toNNReal : ℝ≥0∞) ≤ ⨆ (q : ℝ≥0)
      (_ : ∫⁻ x, ENNReal.ofReal (ell f x ^ (q : ℝ) * f x) ≠ ∞), (q : ℝ≥0∞) := by
    refine le_iSup₂_of_le q.toNNReal ?_ le_rfl
    rw [Real.coe_toNNReal _ h3.1.le]
    exact h4.lintegral_lt_top.ne
  intro h6
  rw [index] at h6
  have h7 : (1 : ℝ≥0∞) + q.toNNReal ≤ 1 := (add_le_add_right h5 1).trans h6.le
  have h8 : (0 : ℝ≥0∞) < q.toNNReal := by simpa using h3.1
  exact absurd h7 (not_le.2 (ENNReal.lt_add_right ENNReal.one_ne_top h8.ne'))

end TameBins.Sparse.Ends
