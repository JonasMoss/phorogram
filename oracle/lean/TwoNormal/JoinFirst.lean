module

public import TwoNormal.Interface
import Mathlib.Tactic

/-!
# The first kind of stage

`firstStage`: for a density with many small flat intervals the greatest count is nearly normal by
`hasNormalLimit` and `Stair.clt`. By `PlainCount` it is the number of bins of all nearly full best
cores, and `NearLaw` carries its law over to all tilted densities near by.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins

variable {h : ℝ → ℝ} {ε : ℝ}

/-- A density in the class is constant or curved between finitely many cuts of [0,1]. -/
theorem Level.pieces (hh : Level h) : ∃ C, Pieces h C := by
  obtain ⟨Z, hZ⟩ := hh.shape.pieces
  refine ⟨Z.card, Z, le_rfl, fun a b h0 hab h1 hz => ?_⟩
  rcases hZ a b hab hz with h2 | h2
  · have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have := hh.low ((a + b) / 2) ⟨by linarith, by linarith⟩
    rw [h2 _ hm] at this
    norm_num at this
  · exact h2

/-- `h ≤ 3/2` everywhere. -/
theorem Level.le (hh : Level h) (x : ℝ) : h x ≤ 3 / 2 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact hh.high x hx
  · rw [hh.domain.support x hx]; norm_num

theorem Level.noCritical (hh : Level h) : NoCritical h :=
  Stair.noCritical hh.shape hh.domain hh.le

/-- The greatest count has a second moment. -/
theorem memLp_greatest {f : ℝ → ℝ} (hf : Density f) (hD : IsDomain f (Icc 0 1)) (n : ℕ) :
    MemLp (fun X => (greatest f (Icc 0 1) X : ℝ)) 2 (samples f n) := by
  have := hf.prob_samples n
  have hcast : Measurable fun k : ℕ => (k : ℝ) := measurable_of_countable _
  refine MemLp.of_bound (hcast.comp_aemeasurable
    (aemeasurable_greatest hf hD n)).aestronglyMeasurable n (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast Stair.greatest_le f (Icc 0 1) X

/-- A bound for the second moment of the spread is a bound for the variance. -/
theorem var_le_of_spread {n : ℕ} (hn : 0 < n) {V : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hV : AEMeasurable V (samples h n)) (hB : ∫ x, x ^ 2 ∂spread h n V ≤ B) :
    ∫ X, (V X - ∫ Y, V Y ∂samples h n) ^ 2 ∂samples h n ≤ B * n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [spread, integral_map ((hV.sub_const _).div_const _) (by fun_prop)] at hB
  simp only [div_pow, Real.sq_sqrt h0.le] at hB
  rwa [integral_div, div_le_iff₀ h0] at hB

/-- **The first kind of stage.** -/
theorem firstStage (hN : NearLaw) (hP : PlainCount) : FirstStage := by
  intro ε hε
  set ε' := min (ε / 4) 1
  have h0 : 0 < ε' := by positivity
  have hε4 : ε' ≤ ε / 4 := min_le_left _ _
  obtain ⟨ϖ, w0, h1⟩ := Stair.clt h0
  have hr := Stair.rayVar_pos
  obtain ⟨e, he, h2⟩ := hN (ε / 2) (limitVar + Stair.rayVar + 1) (by positivity) (by positivity)
  refine ⟨ϖ, w0, fun h K J hh hJ hp => ?_⟩
  have hd := hh.shape.density
  obtain ⟨C, hC⟩ := hh.pieces
  set p : Fin K → ℝ := fun k => (law h).real (J k)
  have hs : slopeMass h + ∑ k, p k = 1 := masses hh.shape hJ
  have hq0 : 0 ≤ slopeMass h := measureReal_nonneg
  have hp0 : 0 ≤ ∑ k, p k := Finset.sum_nonneg fun k _ => measureReal_nonneg
  have h3 := h1 K (limitVar * (slopeMass h).toNNReal) p (fun k => measureReal_nonneg) hp
    (by linarith)
  have e1 : limitVar * (slopeMass h).toNNReal + ((∑ k, p k) * Stair.rayVar).toNNReal =
      mixedVar (slopeMass h) := by
    rw [mixedVar, Stair.rayVar, show ∑ k, p k = 1 - slopeMass h by linarith]
  rw [e1] at h3
  have := Stair.mix_prob (limitVar * (slopeMass h).toNNReal) p
  obtain ⟨m1, m2⟩ := Stair.mix_sq (limitVar * (slopeMass h).toNNReal)
    (p := p) fun k => measureReal_nonneg
  have h4 := Stair.stage_of_converges (ε := ε') hd.prob_samples
    (hasNormalLimit hh.shape hh.domain hh.noCritical K J hJ).2
    (fun n => (Gap.centred_sq hd hh.domain n).2) m1 h0
  filter_upwards [h4, hP h K J hh hJ (10 * (C + 1)) e he, eventually_gt_atTop 0,
    eventually_ge_atTop ⌈1 / e⌉₊] with n h5 h6 hn hn'
  have h5 : Stair.Stage ε' (spread h n fun X => (greatest h (Icc 0 1) X : ℝ))
    (Stair.mixLaw (limitVar * (slopeMass h).toNNReal) p) := h5
  have hV := memLp_greatest hd hh.domain n
  have hB : ∫ x, x ^ 2 ∂spread h n (fun X => (greatest h (Icc 0 1) X : ℝ)) ≤
      limitVar + Stair.rayVar + 1 := by
    have a1 := (abs_le.1 h5.second).2
    rw [m2] at a1
    have a2 : ε' ≤ 1 := min_le_right _ _
    have a3 : ((limitVar * (slopeMass h).toNNReal : ℝ≥0) : ℝ) ≤ limitVar := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hq0]
      exact mul_le_of_le_one_right limitVar.2 (by linarith)
    have a4 : (∑ k, p k) * Stair.rayVar ≤ Stair.rayVar :=
      mul_le_of_le_one_left hr.le (by linarith)
    linarith
  obtain ⟨ρ, r0, h7⟩ := h2 h C n _ hh.shape hh.domain
    (fun x hx => ⟨by linarith [hh.low x hx], by linarith [hh.high x hx]⟩) hC
    (Nat.ceil_le.1 hn') hV
    (var_le_of_spread hn hV.aestronglyMeasurable.aemeasurable hB) h6
  refine ⟨ρ, r0, fun f hf => ?_⟩
  obtain ⟨b1, b2, b3⟩ := h7 f hf
  have key {μ : Measure ℝ}
      (hμ : Stair.Stage (ε / 2) μ (spread h n fun X => (greatest h (Icc 0 1) X : ℝ))) :
      Stair.Stage ε μ (gaussianReal 0 (mixedVar (slopeMass h))) :=
    (hμ.trans (h5.trans h3 h0 h0) (by positivity) (by positivity)).weaken (by positivity)
      (by linarith)
  exact ⟨⟨key b1, key b2⟩, b3.trans (by gcongr; linarith)⟩

end TwoNormal
