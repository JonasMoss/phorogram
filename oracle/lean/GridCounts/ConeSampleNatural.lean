module
public import GridCounts.ConeSampleRate
public import GridCounts.ConeSamplePrice
public import GridCounts.ConeSampleUnits
import Mathlib.Tactic

/-! # Natural lengths and prices in the fixed sample

For oracle/notes/ratio-one-general.md, §1 and §3, Lemma 1. Lengths of
physical intervals are multiplied by T. A price in units of n times
the loss is divided by n when used with the physical histogram fee.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The limiting conditions on the grid in the sample part of Lemma 1. -/
structure SampleRegime (T G : ℕ → ℝ) : Prop where
  cube : ∀ᶠ n in atTop, T n ^ 3 = (n:ℝ)
  root : ∀ᶠ n in atTop, 0 < T n
  size : ∀ᶠ n in atTop, 0 < G n
  fine : Tendsto (fun n => G n/T n) atTop atTop
  many : Tendsto (fun n : ℕ => (n:ℝ)/G n) atTop atTop

/-- A site common to all allowed histogram fits, chosen before the target,
the price, the endpoints or the choice of a minimizer in a tie. -/
def NaturalSite (n : ℕ) (F : ℝ → ℝ) (T G β₀ a A B L U σ t : ℝ) : Prop :=
  t ∈ latticeSites a (1/G) ∧ t ∈ Icc L U ∧
    ∀ {q : ℝ → ℝ} {β : ℝ} {x : ℕ → ℝ} {j : ℕ},
      PhysicalSlope A B σ q → |β| ≤ β₀ →
      BestPath (latticeSites a (1/G)) (histogramFee F q (samplePrice n T G β)) x j →
      x 0 ≤ L → U ≤ x j →
      ((A ≤ x 0 ∧ x j ≤ B) ∨
        (A+(B-A)/4 ≤ L ∧ U ≤ B-(B-A)/4 ∧
          ∀ k < j, x k ≤ B-(B-A)/4 → A+(B-A)/4 ≤ x (k+1) → x (k+1)-x k ≤ (B-A)/4)) →
      ∃ k, 0 < k ∧ k < j ∧ x k = t

def NaturalKnot (n : ℕ) (b : Batch) (T G β₀ a A B L U σ : ℝ) : Prop :=
  ∃ t, NaturalSite n (observedMass n b) T G β₀ a A B L U σ t

theorem SampleRegime.natural_knot {T G : ℕ → ℝ} {m M δ β₀ : ℝ}
    (h : SampleRegime T G) (hm : 0 < m) (hM : 0 < M) (hδ : 0 < δ) (hβ : 0 ≤ β₀) :
    ∀ᶠ n in atTop, ∀ {f : ℝ → ℝ} {a A B L U σ : ℝ} {b : Batch},
      δ ≤ |σ| → (∀ y ∈ Icc A B, m ≤ f y ∧ f y ≤ M) →
      SampleKnot f n b a (1/G n) A B L U σ → NaturalKnot n b (T n) (G n) β₀ a A B L U σ := by
  filter_upwards [sample_prices h.cube h.root h.size h.fine hm hM hδ hβ]
    with n hn f a A B L U σ b hs hf hx
  obtain ⟨t,ht,hu,hall⟩ := hx
  refine ⟨t,ht,hu,?_⟩
  intro q β x j hq hβ' hfit
  exact hall hq (fun y hy _ hp he => hn hs (hf y hy).1 (hf y hy).2 hp he hβ') hfit

/-- Continuity of the derivative on the compact support supplies a
uniform upper slope bound on every nondegenerate reference interval. -/
theorem physical_slope_bound {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (δ : ℝ) :
    ∃ Δ : ℝ, δ ≤ Δ ∧ ∀ {A B σ : ℝ}, 0 ≤ A → A < B → B ≤ 1 →
      PhysicalSlope A B σ f → |σ| ≤ Δ := by
  have hc := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs
  obtain ⟨D,hD⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max δ (2*D),le_max_left _ _,?_⟩
  intro A B σ ha hab hb hs
  obtain ⟨x,hx⟩ := exists_between hab
  have h0 := ha.trans_lt hx.1
  have h1 := hx.2.trans_le hb
  have he : |derivWithin f (Icc 0 1) x| ≤ D := hD
    (mem_image_of_mem _ (show x ∈ Icc (0:ℝ) 1 from ⟨h0.le,h1.le⟩))
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds h0 h1)] at he
  apply le_max_of_le_right
  linarith only [he,hs.close x hx,abs_sub_abs_le_abs_sub σ (deriv f x),
    abs_sub_comm σ (deriv f x),abs_nonneg σ]

end OracleCount.GridCone
