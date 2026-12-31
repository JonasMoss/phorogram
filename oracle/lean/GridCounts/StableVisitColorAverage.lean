module
public import GridCounts.StableVisitColorCost
public import GridCounts.StableVisitColorCount
import Mathlib.Tactic

/-! # Lower bounds on the number of successful colorings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A single witness at a sample can force many colors to detect it.
Integrate this count without having to select witnesses measurably.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visit_color_average {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω} {B : ι → Set Ω} {p q : ℝ}
    (hp : 0 < p) (he : MeasurableSet E) (hb : ∀ i, MeasurableSet (B i))
    (hq : ∀ i, μ.real (B i) ≤ q)
    (hm : ∀ z ∈ E, (Fintype.card ι:ℝ)*p ≤ ((univ.filter fun i => z ∈ B i).card:ℝ)) :
    μ.real E ≤ q/p := by
  let f (i : ι) := (B i).indicator (fun _ => (1:ℝ))
  have hi (i) (_ : i ∈ (univ : Finset ι)) : Integrable (f i) μ :=
    (integrable_const _).indicator (hb i)
  have h (z : Ω) : E.indicator (fun _ => (Fintype.card ι:ℝ)*p) z ≤ ∑ i, f i z := by
    simp only [f,Set.indicator,sum_boole]
    split
    · exact hm z (by assumption)
    exact Nat.cast_nonneg _
  have hu := integral_mono ((integrable_const _).indicator he) (integrable_finsetSum _ hi) h
  rw [integral_indicator_const _ he,smul_eq_mul,integral_finsetSum _ hi] at hu
  have hs : μ.real E * ((Fintype.card ι:ℝ)*p) ≤ ∑ _ : ι, q :=
    hu.trans (sum_le_sum fun i _ =>
      (integral_indicator_one (μ:=μ) (hb i)).trans_le (hq i))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm] at hs
  exact (le_div_iff₀ hp).mpr (le_of_mul_le_mul_left hs (by positivity))

/-- Average over the protected color once for the entire exceptional
event. The two finite sets may depend on the sample. -/
theorem visit_color_remove {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C) :
    ∃ δ > (0:ℝ), ∀ {k : ℕ} {t : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω}
    {F : Set (Fin k) → Set Ω}, 0 < t → MeasurableSet E →
    (∀ S, MeasurableSet (F S)) → (∀ S, μ.real (F S) ≤ exp (-(2*ρ*t))) →
    (∀ z ∈ E, ∃ A B : Finset (Fin k), (A.card:ℝ) ≤ δ*t ∧ (B.card:ℝ) ≤ C*t ∧
      Disjoint A B ∧ ∀ S, (∀ i ∈ A, i ∉ S) → (∀ i ∈ B, i ∈ S) → z ∈ F S) →
    μ.real E ≤ exp (-(ρ*t)) := by
  obtain ⟨n,_,δ,hδ,hr⟩ := visit_color_cost hρ hC
  refine ⟨δ,hδ,?_⟩
  intro k t Ω _ μ _ E F ht he hf hq h
  let G := fun f : Fin k → Fin (n+1) => F (visitColorSites f)
  rw [show exp (-(ρ*t)) = exp (-(2*ρ*t))/exp (-(ρ*t)) by rw [← exp_sub]; ring_nf]
  refine visit_color_average μ (B:=G) (exp_pos _) he (fun _ => hf _) (fun _ => hq _) ?_
  intro z hz
  obtain ⟨A,B,ha,hb,hd,hm⟩ := h z hz
  refine le_trans (mul_le_mul_of_nonneg_left (hr ht ha hb) (Nat.cast_nonneg _)) ?_
  rw [← visit_color_count A B hd]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro f hh
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨h₁,hm _ h₂ h₃⟩

end OracleCount.GridCone
