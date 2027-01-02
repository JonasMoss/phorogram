module
public import GridCounts.ConeSampleLemma
import Mathlib.Tactic

/-! # A measurable common knot determined by the grid counts

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Every admissible
target, price and fitted interval sees the same cumulative mass record.
Although this is an uncountable family of fits, only countably many
different records on the lattice can arise from n observations.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n : ℕ} {a T G β₀ A B L U σ : ℝ}

theorem NaturalSite.congr {F H : ℝ → ℝ}
    (h : EqOn F H (latticeSites a (1/G))) :
    NaturalSite n F T G β₀ a A B L U σ = NaturalSite n H T G β₀ a A B L U σ := by
  have aux {F H : ℝ → ℝ} (he : EqOn F H (latticeSites a (1/G))) (t : ℝ)
      (ht : NaturalSite n F T G β₀ a A B L U σ t) :
      NaturalSite n H T G β₀ a A B L U σ t := by
    refine ⟨ht.1,ht.2.1,?_⟩
    intro q β x j hq hβ hx
    apply ht.2.2 hq hβ
    apply hx.recost
    intro l hl r hr _
    rw [histogramFee,histogramFee,he hr,he hl]
  exact funext fun t => propext ⟨aux h t,aux h.symm t⟩

/-- The choice is a function of the cumulative path. Off the success
event its value is unspecified. -/
def selectedSite (n : ℕ) (T G β₀ a A B L U σ : ℝ) (F : ℝ → ℝ) : ℝ :=
  Classical.epsilon (NaturalSite n F T G β₀ a A B L U σ)

theorem selectedSite_congr {F H : ℝ → ℝ} (h : EqOn F H (latticeSites a (1/G))) :
    selectedSite n T G β₀ a A B L U σ F = selectedSite n T G β₀ a A B L U σ H :=
  congrArg Classical.epsilon (NaturalSite.congr h)

theorem NaturalKnot.selected {b : Batch} (h : NaturalKnot n b T G β₀ a A B L U σ) :
    NaturalSite n (observedMass n b) T G β₀ a A B L U σ
      (selectedSite n T G β₀ a A B L U σ (observedMass n b)) :=
  Classical.epsilon_spec h

/-- Any event determined by the cumulative masses on the lattice is measurable. -/
theorem measurable_grid_event (hG : 0 < G) {E : Set (Fin n → ℝ)}
    (he : ∀ w v, EqOn (observedMass n (draw n w)) (observedMass n (draw n v))
      (latticeSites a (1/G)) → w ∈ E → v ∈ E) : MeasurableSet E := by
  classical
  let R := fun w : Fin n → ℝ => fun i =>
    (if 0 < w i then (1:ℕ) else 0, ⌈(w i-a)/(1/G)⌉)
  have hm : Measurable R := by
    unfold R
    refine Measurable.of_eval fun i => Measurable.prodMk ?_ ?_
    · exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
        measurable_const measurable_const
    · exact (((measurable_pi_apply i).sub measurable_const).div_const _).ceil
  have hc (w v : Fin n → ℝ) (h : R w = R v) :
      EqOn (observedMass n (draw n w)) (observedMass n (draw n v)) (latticeSites a (1/G)) := by
    rintro _ ⟨k,rfl⟩
    unfold observedMass
    congr 2
    unfold countIn draw
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq (b : Fin n → ℝ) : b i ∈ Ioc 0 (a+1/G*k) ↔
        (R b i).1 = 1 ∧ (R b i).2 ≤ k := by
      simp only [mem_Ioc,R,Int.ceil_le,div_le_iff₀ (by positivity : 0 < 1/G),sub_le_iff_le_add',
        mul_comm (k:ℝ)]
      simp
    simp only [heq,h]
  have eq : R ⁻¹' (R '' E) = E := by
    ext v
    exact ⟨fun ⟨w,hw,h⟩ => he w v (hc w v h) hw,fun hv => ⟨v,hv,rfl⟩⟩
  exact eq ▸ hm (Set.to_countable (R '' E)).measurableSet

theorem naturalKnot_meas (hG : 0 < G) :
    MeasurableSet {w | NaturalKnot n (draw n w) T G β₀ a A B L U σ} := by
  apply measurable_grid_event (a := a) hG
  intro w v he hw
  unfold NaturalKnot at *
  simpa only [mem_ofPred_eq,NaturalSite.congr (n := n) (T := T) (β₀ := β₀)
    (A := A) (B := B) (L := L) (U := U) (σ := σ) he] using hw

theorem selectedSite_meas (hG : 0 < G) :
    Measurable (fun w => selectedSite n T G β₀ a A B L U σ (observedMass n (draw n w))) := by
  intro E _
  apply measurable_grid_event (a := a) hG
  intro w v he hw
  change selectedSite n T G β₀ a A B L U σ (observedMass n (draw n v)) ∈ E
  rw [← selectedSite_congr he]
  exact hw

end OracleCount.GridCone
