module
public import HaarRisk.NodalPieces
public import HaarRisk.WhiteField
public import Information.Achieve

/-! For a constant split-field profile the integrated local price is
the universal constant times the usual histogram risk functional. -/
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information

variable {f : ℝ → ℝ}

theorem constant_price (hf : H1Density f) (C : ℝ) :
    (∫ x in (0:ℝ)..1, (|deriv f x| * (√(ext f x))^2)^(2/3:ℝ) * C) = C * J f := by
  rw [intervalIntegral.integral_mul_const, mul_comm, J]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [ext_eq hx, sq_sqrt (hf.nonneg x hx), mul_comm]

theorem constant_price_integral (hf : H1Density f) (C m : ℝ) :
    (∫ x in (0:ℝ)..1, NodalGrid.price (fun _ => C) m (deriv f x) ((√(ext f x))^2)) =
      C * J f := constant_price hf C

theorem constant_price_limit (hf : H1Density f) (C : ℝ) {R : ℝ → ℝ}
    (h : Tendsto (fun m => R m -
      ∫ x in (0:ℝ)..1, NodalGrid.price (fun _ => C) m (deriv f x) ((√(ext f x))^2))
      atTop (𝓝 0)) : Tendsto R atTop (𝓝 (C * J f)) := by
  simp only [constant_price_integral hf] at h
  simpa using h.add_const (C * J f)

/-- A dense group of log-steps yields a constant profile. -/
theorem white_constant_profile {S : Finset ℝ} (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (hne : S.Nonempty) (hd : Dense (AddSubgroup.closure (logSteps S) : Set ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ FieldProfile (whiteField hs) (fun _ => C) := by
  obtain ⟨_,_,hp⟩ := white_profile hs hne
  obtain ⟨C,hC⟩ := (whiteField hs).dense_limit hne hd
  refine ⟨C,ge_of_tendsto hC (Eventually.of_forall fun x =>
    integral_nonneg ((whiteField hs).best_nonneg x)),hne,hp.fourth,hp.siblings,
    fun _ _ _ => rfl,?_⟩
  simpa using hC.sub_const C

end OracleCount.HaarRisk
