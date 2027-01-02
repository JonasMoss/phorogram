module

public import PseudoRegular.CriticalBox
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- A quarter-scale subdivision with two opposite corners. -/
structure TimeGrid (K J : Type) [TopologicalSpace K] [Fintype J] (n : ℕ) where
  q : Fin n → C(K, unitInterval)
  child : J → C(K, K)
  cover : ∀ x, ∃ j y, child j y = x
  offset : J → Fin n → ℝ
  proj : ∀ j i x, (q i (child j x)).val = offset j i + (q i x).val / 4
  bounds : ∀ j i, offset j i ∈ Icc (0:ℝ) (3/4)
  lo : J
  hi : J
  ne : lo ≠ hi
  left : ∀ i, offset lo i = 0
  right : ∀ i, offset hi i = 3/4
  card : Fintype.card J = 2^n

abbrev WindowVec (n : ℕ) := Fin n → C(unitInterval, ℝ)

namespace TimeGrid
variable {K J : Type} [TopologicalSpace K] [CompactSpace K] [Fintype J] {n : ℕ}
    (g : TimeGrid K J n)

def field (X : WindowVec n) (k : K) (i : Fin n) : ℝ := X i (g.q i k)

omit [CompactSpace K] in
theorem continuous_field : Continuous (Function.uncurry g.field) := by
  exact continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).eval ((g.q i).continuous.comp continuous_snd)

theorem image_graph (u : C(K,K)) :
    MeasurableSet {p : WindowVec n × (Fin n → ℝ) | p.2 ∈ range (g.field p.1 ∘ u)} := by
  let S := {q : (WindowVec n × (Fin n → ℝ)) × K | g.field q.1.1 (u q.2) = q.1.2}
  have hS : IsClosed S := isClosed_eq
    (g.continuous_field.comp (continuous_fst.fst.prodMk (u.continuous.comp continuous_snd)))
    continuous_fst.snd
  convert (isClosedMap_fst_of_compactSpace S hS).measurableSet using 1
  ext p
  simp [S, Set.mem_image, Set.mem_range]

def mass (X : WindowVec n) : ℝ≥0∞ := volume (range (g.field X))

theorem mass_meas : Measurable g.mass :=
  measurable_measure_prodMk_left (g.image_graph (ContinuousMap.id K))


omit [CompactSpace K] in
theorem mass_half (X : WindowVec n) :
    g.mass ((1/2:ℝ) • X) = (↑(Fintype.card J) : ℝ≥0∞)⁻¹ * g.mass X := by
  have he : range (g.field ((1/2:ℝ) • X)) = (1/2:ℝ) • range (g.field X) := by
    ext y
    simp only [Set.mem_smul_set, mem_range]
    exact ⟨fun ⟨x,hx⟩ => ⟨_,⟨x,rfl⟩,hx⟩,fun ⟨_,⟨x,rfl⟩,hx⟩ => ⟨x,hx⟩⟩
  rw [mass, he, Measure.addHaar_smul_of_nonneg _ (by norm_num), g.card,
    Module.finrank_pi, Fintype.card_fin, div_pow, one_pow, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [mass,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X L : Ω → WindowVec n}

theorem scaled_mean (hx : Measurable X) (hl : Measurable L)
    (hs : P.map L = P.map fun ω => (1/2:ℝ) • X ω) :
    (∫⁻ ω, g.mass (L ω) ∂P) = (∫⁻ ω, g.mass (X ω) ∂P) / Fintype.card J := by
  rw [← lintegral_map g.mass_meas hl, hs, lintegral_map g.mass_meas (show Measurable (fun ω => (1/2:ℝ) • X ω) from hx.const_smul (1/2:ℝ))]
  simp_rw [g.mass_half]
  rw [lintegral_const_mul _ (show Measurable (fun ω => g.mass (X ω)) from g.mass_meas.comp hx), div_eq_mul_inv, mul_comm]

omit [CompactSpace K] in
theorem finite_mass (hi : Integrable (fun ω => ‖X ω‖^n) P) :
    (∫⁻ ω, g.mass (X ω) ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := (∫⁻ ω, ENNReal.ofReal (‖X ω‖^n) ∂P) *
    volume (Metric.ball (0 : Fin n → ℝ) 1)) ?_ ?_
  · exact ENNReal.mul_ne_top hi.lintegral_lt_top.ne (measure_ball_lt_top.ne)
  rw [← lintegral_mul_const' _ _ measure_ball_lt_top.ne]
  apply lintegral_mono
  intro ω
  have hb : range (g.field (X ω)) ⊆ Metric.closedBall 0 ‖X ω‖ := by
    rintro _ ⟨k,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i => ((X ω i).norm_coe_le_norm (g.q i k)).trans (norm_le_pi_norm _ i)
  apply (measure_mono hb (μ := volume)).trans
  rw [Measure.addHaar_closedBall _ _ (norm_nonneg _),Module.finrank_pi,Fintype.card_fin]

end TimeGrid
end OracleCount.PseudoRegular
