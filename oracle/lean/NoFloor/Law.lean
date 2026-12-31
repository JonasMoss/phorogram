import NoFloor.Short
import Count.Atoms
import SharpRisk.MassVar
import Mathlib.Tactic

/-! The random sum has a small mean under the Poisson law, and the law of n observations costs only
a factor of order √n. -/
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.NoFloor
open AllowedBins SharpRisk

variable {f g : ℝ → ℝ} {n A : ℕ} {l r x ω δ η : ℝ} {F : Finset ℝ}

theorem osc (hf : Dens f g) (hl : 0 ≤ l) (hlx : l ≤ x) (hx : x ≤ 1) :
    (f x-f l)^2 ≤ (x-l)*slopeEnergy g := by
  rcases hlx.eq_or_lt with rfl | hlt
  · simp
  rw [hf.ftc l x]
  refine (integral_cauchy hlt (hf.int l x) (hf.sq l x)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hlx)
  exact intervalIntegral.integral_mono_interval hl hlx hx
    (Filter.Eventually.of_forall fun y => sq_nonneg _) (hf.sq 0 1)

/-- The reference count per unit of length for the bin [l,r). -/
def rateAt (f : ℝ → ℝ) (n : ℕ) (ω l : ℝ) : ℝ := n*(f l+ω)

theorem near (hf : Dens f g) (hω : 0 ≤ ω) (hl : 0 ≤ l) (hr : r ≤ 1) (hδ : r-l ≤ δ)
    (h1 : δ*slopeEnergy g ≤ ω^2) (h2 : 2*n*ω*δ ≤ 1) :
    haveI := hf.prob
    Near (densLaw f) n (rateAt f n ω l) l r := by
  have := hf.prob
  intro a b ha hab hb
  refine ⟨n*((densLaw f) (Ico a b)).toNNReal, countIn_law _ _ measurableSet_Ico, ?_⟩
  have e : ((n*((densLaw f) (Ico a b)).toNNReal : ℝ≥0) : ℝ) = n*∫ x in a..b, f x := by
    rw [← prim_sub hf.cont, ← densLaw_Ico hf (hl.trans ha) hab.le (hb.trans hr)]
    rfl
  rw [e]
  have hE := slopeEnergy_nonneg g
  have key : ∀ x ∈ Icc a b, f l-ω ≤ f x ∧ f x ≤ f l+ω := by
    intro x hx
    have h3 := osc hf hl (ha.trans hx.1) (hx.2.trans (hb.trans hr))
    have h4 : (f x-f l)^2 ≤ ω^2 := h3.trans (le_trans
      (mul_le_mul_of_nonneg_right (by linarith [hx.2]) hE) h1)
    have h5 := abs_le.1 (abs_le_of_sq_le_sq h4 hω)
    constructor <;> linarith [h5.1, h5.2]
  have i1 := intervalIntegral.integral_mono_on hab.le (hf.cont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := f l+ω)) fun x hx => (key x hx).2
  have i2 := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume) (c := f l-ω))
    (hf.cont.intervalIntegrable _ _) fun x hx => (key x hx).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at i1 i2
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  unfold rateAt
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left i1 hn]
  · have h6 := mul_le_mul_of_nonneg_left i2 hn
    have h7 : 2*n*ω*(b-a) ≤ 2*n*ω*δ := by gcongr; linarith
    nlinarith

/-- From the Poisson law to n observations. -/
theorem to_sample : ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ), 0 < n →
    ∀ G : Batch → ℝ≥0∞, Measurable G →
      ∫⁻ X, G (draw n X) ∂iidLaw μ n ≤ ENNReal.ofReal (C*√n)*∫⁻ w, G w ∂poissonSample μ n := by
  obtain ⟨C, hC, h⟩ := poisson_atom_bounds
  refine ⟨C, by linarith, fun μ _ n hn G hG => ?_⟩
  have h1 := (h n hn).1
  have h2 : poissonMeasure (n:ℝ≥0) {n}*∫⁻ X, G (draw n X) ∂iidLaw μ n ≤
      ∫⁻ w, G w ∂poissonSample μ n := by
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral {w : Batch | w.1 = n} G)
    rw [poissonSample_restrict, lintegral_smul_measure, lintegral_map hG (measurable_draw n)]
    rfl
  calc _ = 1*∫⁻ X, G (draw n X) ∂iidLaw μ n := (one_mul _).symm
    _ ≤ ENNReal.ofReal (C*√n)*poissonMeasure (n:ℝ≥0) {n}*∫⁻ X, G (draw n X) ∂iidLaw μ n := by
        gcongr
        rw [← ofReal_measureReal (μ := poissonMeasure (n:ℝ≥0)) (s := {n}),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.one_le_ofReal.2 h1
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- The random sum over all short bins that at most d cuts can reach. -/
def bad (F : Finset ℝ) (η : ℝ) (A : ℕ) (f : ℝ → ℝ) (n : ℕ) (ω δ : ℝ) (d : ℕ) (w : Batch) : ℝ≥0∞ :=
  reach F (shortSum F (leafQ η A) (fun l _ => rateAt f n ω l) δ) d 0 1 w

theorem shortSum_meas (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) {q : ℝ≥0∞} {ν : ℝ → ℝ → ℝ} (l r : ℝ)
    (hlr : l < r) : Measurable (shortSum F q ν δ l r) := by
  unfold shortSum
  split_ifs
  · exact allTrees_meas hF hlr
  · exact measurable_const

theorem bad_meas (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (d : ℕ) : Measurable (bad F η A f n ω δ d) :=
  reach_meas hF (fun l r hlr => shortSum_meas hF l r hlr) d zero_lt_one

theorem bad_mean (hf : Dens f g) (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hω : 0 < ω)
    (h1 : δ*slopeEnergy g ≤ ω^2) (h2 : 2*n*ω*δ ≤ 1) (hq : F.card*(44*leafQ η A) ≤ 1) (d : ℕ) :
    ∫⁻ w, bad F η A f n ω δ d w ∂poissonSample (densLaw f) n ≤ (1+2*F.card)^d*(22*leafQ η A) := by
  have := hf.prob
  refine reach_mean (a := 0) (b := 1) hF (fun l r hlr => shortSum_meas hF l r hlr) ?_ d le_rfl
    zero_lt_one le_rfl
  intro l r hl hlr hr
  unfold shortSum
  split_ifs with h
  · refine allTrees_mean hF ?_ (near hf hω.le hl hr h h1 h2) hq hlr
    have : (0:ℝ) < n := by exact_mod_cast hn
    exact mul_pos this (by linarith [hf.nonneg l])
  · simp

end OracleCount.NoFloor
