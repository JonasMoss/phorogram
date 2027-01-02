module
public import GridCounts.CostBoth
public import GridCounts.VisitLength
public import GridCounts.LongPath
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # A single sample count bound for the cost comparison

For oracle/notes/ratio-one-general.md, §5, step 1, (5.1). Reserve one
additional unit of price for a subsidized comparison. The sample
maximum uses right-closed counts, which agree with the strict-left
empirical distribution function at all lattice sites almost surely.
-/

open MeasureTheory Set Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def stepBudget (n : ℕ) (T G a l r D β₀ : ℝ) (X : Fin n → ℝ) :=
  1 + visitMax n T G a l r D (β₀+1) X / (G/T)^((1:ℝ)/5)

variable {n k : ℕ} {T G a l r D β β₀ : ℝ} {x : ℕ → ℝ} {g : ℝ → ℝ}

theorem step_budget_one (hG : 0 < G) (ht : 0 < T) (X : Fin n → ℝ) :
    1 ≤ stepBudget n T G a l r D β₀ X :=
  le_add_of_nonneg_right (div_nonneg (visitMax_nonneg X) (by positivity))

theorem measurable_stepBudget (hG : 0 < G) : Measurable (stepBudget n T G a l r D β₀) :=
  measurable_const.add ((visitMax_meas hG).div_const _)

theorem step_budget_ae (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ) (a G : ℝ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, EqOn (leftCDF X) (observedMass n (draw n X))
      (latticeSites a (1/G)) := by
  have hm : ∀ᵐ t ∂densLaw f, t ∈ Ioc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hp : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, 0 < X i :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => densLaw f) i)
      |>.quasiMeasurePreserving.ae (hm.mono fun _ h => h.1)
  filter_upwards [long_miss_ae (f := f) n a (1/G),hp] with X hX hpos
  intro t ht
  have he (i : Fin n) : X i ∈ Ioc 0 t ↔ X i < t := by
    have hne : X i ≠ t := fun e => hX i (e.symm ▸ ht)
    rw [mem_Ioc,and_iff_right (hpos i),le_iff_lt_or_eq,or_iff_left hne]
  unfold leftCDF observedMass countIn draw
  simp only [he,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem step_budget_fit {X : Fin n → ℝ} (hG : 0 < G) (ht : 0 < T)
    (hg : BoundedSlope l r D g) (hb : |β| ≤ β₀+1)
    (hx : BestPath (latticeSites a (1/G))
      (histogramFee (leftCDF X) g (samplePrice n T G β)) x k)
    (hl : x 0 = l) (hr : x k = r)
    (he : EqOn (leftCDF X) (observedMass n (draw n X)) (latticeSites a (1/G))) :
    stepCount (G/T) k ≤ stepBudget n T G a l r D β₀ X := by
  have h : VisitFit X T G a l r D (β₀+1) x k := by
    refine ⟨g,β,hg,hb,hx.recost ?_⟩
    intro u hu v hv _
    rw [histogramFee,histogramFee,he hv,he hu]
  have hs : x '' Iic k ⊆ Icc l r := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hl.ge.trans (hx.ordered (Nat.zero_le _) hi),(hx.ordered hi le_rfl).trans hr.le⟩
  have hm : StrictMonoOn x (Iic k) := fun _ _ _ hj hij => hx.mono hij hj
  have hmax := h.le_visitMax hG
  rw [inter_eq_self_of_subset_left hs,hm.injOn.ncard_image,ncard_Iic_nat] at hmax
  apply add_le_add_right
  exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr (Nat.le_succ k)).trans hmax) (by positivity)

end OracleCount.GridCone
