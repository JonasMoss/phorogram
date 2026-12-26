module

public import JumpRisk.Fit
public import JumpRisk.LineRule
public import JumpRisk.Line.Density
public import LineRisk.Knots

/-! # One histogram rule on the line and on the half-line

`knot_sharp`: near fits with knots in a set S, fitted to an estimate with risk o(n^{-2/3}), have the
limit of the oracle risk. With S = ℝ this is the line. With S = [0,∞) it is the half-line, since a
density on [0,∞) is a density of bounded variation on ℝ with a jump at 0. The estimate need not
vanish on the negative side: its integral there adds the same constant to the loss of every fit.
`lineOneRule_of` and `halfOneRule_of` use the same estimate. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open LineRisk HalfRisk
variable {f : ℝ → ℝ} {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {τ : ℕ → ℝ} {S : Set ℝ}
  {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

/-- **Near fits with knots in S have the oracle's limit.** The estimate may use the same sample as
the histogram. -/
theorem knot_sharp (h : SquareDensity f) (hq : LinePilotRisk f q) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hB : ∀ n, ∀ᵐ X ∂sampleLaw n (tailLaw f), LineKnotFit (q n X) X S (τ n) (B n X))
    (hm : ∀ n, Measurable fun X => lineLoss f X (B n X)) {ℓ : ℝ}
    (ho : ∀ n : ℕ, 1 ≤ n → Integrable (fun X => lineKnotLoss f X S) (sampleLaw n (tailLaw f)))
    (hℓ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineKnotLoss f X S ∂sampleLaw n (tailLaw f))
      atTop (𝓝 ℓ)) :
    (∀ᶠ n in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
        atTop (𝓝 ℓ) := by
  have := h.prob
  have up {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f) ≤
        (1 + 2 * η) * ((n:ℝ)^(2/3:ℝ) * ∫ X, lineKnotLoss f X S ∂sampleLaw n (tailLaw f)) +
          (2 / η + 4) * (2 * ((n:ℝ)^(2/3:ℝ) *
            ∫ X, (∫ x, (q n X x - f x)^2) ∂sampleLaw n (tailLaw f)) + (n:ℝ)^(2/3:ℝ) * τ n) := by
    filter_upwards [hq.int, eventually_ge_atTop 1] with n hi hn
    have h1 : Integrable (fun X => 2 * (∫ x, (q n X x - f x)^2) + τ n) (sampleLaw n (tailLaw f)) :=
      (hi.const_mul 2).add (integrable_const _)
    have h2 := ((ho n hn).const_mul (1 + 2 * η)).add (h1.const_mul (2 / η + 4))
    have h3 : ∀ᵐ X ∂sampleLaw n (tailLaw f), lineLoss f X (B n X) ≤ (1 + 2 * η) *
        lineKnotLoss f X S + (2 / η + 4) * (2 * (∫ x, (q n X x - f x)^2) + τ n) := by
      filter_upwards [hB n] with X hX
      have hd := lineDist_nonneg (q n X) f
      have h4 := GeneralPilot.gap_le (lineLoss_nonneg _ _ _)
        (Real.iInf_nonneg fun _ => lineLoss_nonneg _ _ _)
        (add_nonneg (mul_nonneg zero_le_two hd) (h0 n)) hη
        (hX.attain (h0 n) h.memLp (hq.l2 n X) le_rfl)
      change _ - lineKnotLoss f X S ≤ 2 * η * lineKnotLoss f X S + _ at h4
      unfold lineDist at h4
      linarith
    have h4 : Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) :=
      h2.mono' (hm n).aestronglyMeasurable (h3.mono fun X hX => by
        rwa [Real.norm_of_nonneg (lineLoss_nonneg _ _ _)])
    refine ⟨h4, (mul_le_mul_of_nonneg_left (integral_mono_ae h4 h2 h3)
      (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))).trans_eq ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add ((ho n hn).const_mul _) (h1.const_mul _), integral_const_mul,
      integral_const_mul, integral_add (hi.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  refine ⟨(up one_pos).mono fun n hn => hn.1, tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · filter_upwards [hℓ.eventually_const_lt ha, up one_pos, eventually_ge_atTop 1] with n h1 h2 hn
    refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integral_mono_ae (ho n hn) h2.1 ((hB n).mono fun X hX => lineKnotLoss_le f hX.1 hX.2.1)
  · have hc : Tendsto (fun η : ℝ => (1 + 2 * η) * ℓ) (𝓝[>] 0) (𝓝 ℓ) :=
      ((by fun_prop : Continuous fun η : ℝ => (1 + 2 * η) * ℓ).tendsto' 0 ℓ (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨η, h1, hη⟩ := ((hc.eventually_lt_const ha).and self_mem_nhdsWithin).exists
    have h2 := (hℓ.const_mul (1 + 2 * η)).add
      (((hq.lim.const_mul 2).add hτ).const_mul (2 / η + 4))
    simp only [mul_zero, add_zero] at h2
    filter_upwards [up hη, h2.eventually_lt_const h1] with n h3 h4
    exact h3.2.trans_lt h4

namespace LinePilot
variable {n : ℕ} {p : (Fin n → ℝ) → ℝ → ℝ}

theorem sq_meas (hp : LinePilot p) : Measurable fun X => ∫ x, p X x ^ 2 :=
  (hp.meas.pow_const 2).stronglyMeasurable.integral_prod_right.measurable

theorem mass_meas (hp : LinePilot p) (l r : ℝ) : Measurable fun X => ∫ x in Ico l r, p X x :=
  hp.meas.stronglyMeasurable.integral_prod_right.measurable

end LinePilot

/-! ### The line -/

theorem lineOracle_eq_knot (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :
    lineOracle f X = lineKnotLoss f X univ := by
  have : Nonempty {C : Bins // LineFit X C} := (exists_lineFit X).elim fun B hB => ⟨⟨B, hB⟩⟩
  exact (lineKnotLoss_univ f X).antisymm
    (le_ciInf fun C => lineKnotLoss_le f C.2 fun _ _ => ⟨mem_univ _, mem_univ _⟩)

/-- **One rule on the line.** -/
theorem lineOneRule_of (h1 : LineOracleLimit) (h2 : LineOnePilot) : LineOneRule := by
  obtain ⟨q, hq, hr⟩ := h2
  choose B hB hm using fun n => exists_measurable_fit (hq n).int
    (fun X => ((hq n).memLp X).integrable_sq) (hq n).sq_meas (hq n).mass_meas
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  refine ⟨B, fun n X => (hB n X).1, fun f h => ?_⟩
  obtain ⟨-, ho, hl⟩ := h1 f h
  obtain ⟨M, v, V, hv⟩ := OnLine.of_line h
  simp only [funext (lineOracle_eq_knot f)] at ho hl
  exact knot_sharp hv.density (hr f h) (fun n => by positivity) tol_lim
    (fun n => ae_of_all _ fun X => ⟨(hB n X).1, fun _ _ => ⟨mem_univ _, mem_univ _⟩,
      fun C hC _ => (hB n X).2 C hC⟩)
    (fun n => hm n f hv.int hv.sq) ho hl

/-! ### The half-line -/

/-- A function has bounded variation if a bounded monotone function bounds its increments. -/
theorem bv_of_var {v : ℝ → ℝ} {V : ℝ} (hv : Monotone v)
    (h : ∀ x y, x ≤ y → |f y - f x| ≤ v y - v x) (hb : ∀ x, |v x| ≤ V) :
    BoundedVariationOn f univ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2*V)) (iSup_le fun ⟨N, u, hu, _⟩ => ?_)
  calc ∑ i ∈ Finset.range N, edist (f (u (i+1))) (f (u i))
      ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (v (u (i+1)) - v (u i)) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (h _ _ (hu i.le_succ))
    _ = ENNReal.ofReal (v (u N) - v (u 0)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr (hv (hu i.le_succ)),
          Finset.sum_range_sub fun i => v (u i)]
    _ ≤ ENNReal.ofReal (2*V) := ENNReal.ofReal_le_ofReal (by
        linarith [(abs_le.mp (hb (u N))).2, (abs_le.mp (hb (u 0))).1])

/-- Set to zero on the negative side, a density on the half-line is one on the line. -/
theorem HalfBV.line (h : HalfBV f) : LineBV (HalfRisk.cut f) := by
  obtain ⟨M, v, V, hv⟩ := OnLine.of_half h
  exact ⟨bv_of_var hv.mono hv.var hv.bdd, hv.nonneg, hv.total⟩

/-- Observations from a density on the half-line are nonnegative. -/
theorem half_nonneg (hp : IsProbabilityMeasure (halfLaw f)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw n (halfLaw f), ∀ i, 0 ≤ X i := by
  have h1 : ∀ᵐ x ∂halfLaw f, 0 ≤ x :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => halfLaw f) i).quasiMeasurePreserving.ae h1

/-- **One rule on the half-line**, from the estimate for the line. -/
theorem halfOneRule_of (h1 : HalfOracleLimit) (h2 : LineOnePilot) : HalfOneRule := by
  obtain ⟨q, hq, hr⟩ := h2
  choose B hB0 hB hm using fun n => exists_measurable_half (hq n).int
    (fun X => ((hq n).memLp X).integrable_sq) (hq n).sq_meas (hq n).mass_meas
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  refine ⟨B, fun n X hX => (hB n X hX).1, fun f h => ?_⟩
  obtain ⟨-, ho, hl⟩ := h1 f h
  obtain ⟨M, v, V, hv⟩ := OnLine.of_half h
  have hp := hv.density.prob
  have hpos := half_nonneg (f := f) (halfLaw_eq f ▸ hp)
  simp only [fun n X => halfLoss_cut f X (hB0 n X), halfLaw_eq] at ho hl hpos ⊢
  simp only [funext (halfOracle_eq f)] at ho hl
  refine knot_sharp hv.density (hr _ h.line) (fun n => by positivity) tol_lim (fun n => ?_)
    (fun n => hm n _ hv.int hv.sq) ho hl
  filter_upwards [hpos n] with X hX
  obtain ⟨h3, h4⟩ := hB n X hX
  exact ⟨h3.1, (halfFit_iff.mp h3).2, fun C hC hS => h4 C (halfFit_iff.mpr ⟨hC, hS⟩)⟩

end OracleCount.JumpRisk
