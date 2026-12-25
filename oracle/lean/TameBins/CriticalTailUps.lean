module

public import SharpCount.WindowFlat
public import SharpCount.WindowLoss
public import SharpCount.CompletionSplit
public import SharpCount.BorelCompleted
public import LineCount.Mesh
import Mathlib.Tactic

/-!
# Occupied bins from the loss, with a long window

`tail_ups`: for a flat density on [0,1] and `k = T^3` observations, the occupied bins of every
partition are at most `V + A k loss` with `A = C T √β` and `E V ≤ C T^2/√β`. This is
`SharpCount.flat_window` on all of [0,1], with the energy from `loss_energy` and the lower bound
1/2 (Lemma 3 of contents-critical.md, Step 1).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Tail
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
open OracleCount.LineCount

/-- The occupied bins of every partition, for a sample from a flat density. -/
theorem tail_ups : ∃ C : ℝ, 1 ≤ C ∧ ∀ (φ γ : ℝ → ℝ), Dens φ γ → Flat φ →
    ∀ (k : ℕ) (T : ℝ), 2 ≤ T → (k:ℝ) = T^3 → ∀ β : ℝ, 1 ≤ β → β ≤ T/2 →
    ∃ V : (Fin k → ℝ) → ℝ, (∀ Y, 0 ≤ V Y) ∧ Integrable V (iidLaw (densLaw φ) k) ∧
      (∫ Y, V Y ∂iidLaw (densLaw φ) k) ≤ C*T^2/√β ∧
      ∀ᵐ Y ∂iidLaw (densLaw φ) k, ∀ P, FreePartition P →
        (occupied Y P:ℝ) ≤ V Y + C*T*√β*(k*histLoss φ Y P) := by
  obtain ⟨C, hC, hwin⟩ := flat_window
  refine ⟨2*C, by linarith, fun φ γ hD h k T hT hk β hβ hβT => ?_⟩
  have hT0 : 0 < T := by linarith
  have h0 : 0 ≤ prim φ 0 := by rw [prim_zero]
  have h1 : prim φ 1 ≤ 1 := hD.prim_one.le
  have hlen : β ≤ (prim φ 1 - prim φ 0)*T := by rw [hD.prim_one, prim_zero]; linarith
  obtain ⟨V, hV0, hVi, hVm, hall⟩ := hwin φ γ hD k T hT hk _ _ β h0 h1 hβ hβT hlen
  have hs : 0 < √β := Real.sqrt_pos.mpr (by linarith)
  refine ⟨V, hV0, hVi, hVm.trans ?_, ?_⟩
  · rw [hD.prim_one, prim_zero, sub_zero, mul_one]
    gcongr
    linarith
  · filter_upwards [hall, hD.reg k] with Y hY hreg P hP
    have hlo : ∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ φ x := fun x hx => (h.bounds x hx).1
    have hE := loss_energy (X := Y) hD hP hT0 hk le_rfl zero_lt_one le_rfl
      (by norm_num : (0:ℝ) < 1/2) hlo
    have h2 := (hY P hP _ hE).1
    have h3 : (occupied Y P:ℝ) ≤ ups Y P univ := by
      rw [ups_eq hP hreg.mem (reg_injective hreg)]
      push_cast
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have h4 : (ups Y P univ:ℝ) ≤ upsTime φ Y P (Ioc (prim φ 0) (prim φ 1)) := by
      unfold upsTime
      refine Nat.cast_le.mpr (ups_le_of_imp fun i _ => ?_)
      rw [mem_preimage, prim_zero, hD.prim_one]
      exact ⟨(hreg.tmem i).1, (hreg.tmem i).2.le⟩
    have h5 : (k:ℝ)*(∫ z in (0:ℝ)..1, (histogram Y P z - φ z)^2)/(1/2) = 2*(k*histLoss φ Y P) := by
      rw [histLoss]; ring
    rw [h5] at h2
    have h6 : C*T*√β*(2*(k*histLoss φ Y P)) = 2*C*T*√β*(k*histLoss φ Y P) := by ring
    linarith

end TameBins.Profile.Tails.Tail
