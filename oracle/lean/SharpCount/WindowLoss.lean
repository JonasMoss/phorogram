module

public import SharpCount.WindowCell
public import H1Counts.Public

/-! # Energy from loss, and ties with fixed points

Where f is at least lo, the energy of the curve is at most n/lo times the loss. Almost surely no
observation has a given probability time. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T l r lo : ℝ}

/-- Formula (3.1) of the note, as an inequality. -/
theorem loss_energy (hD : Dens f g) (hB : FreePartition B) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hlo : 0 < lo) (hf : ∀ x ∈ Icc l r, lo ≤ f x) :
    HasEnergyOn (timeCurve f X B T) (prim f l) (prim f r)
      ((n:ℝ)*(∫ z in l..r, (histogram X B z - f z)^2)/lo) := by
  obtain ⟨hi, hh⟩ := (isCompact_Icc.image hD.cont).bddAbove (s := f '' Icc l r)
  have s : Spot f lo hi l r := ⟨hl, hlr, hr, hlo, hf, fun x hx => hh ⟨x, hx, rfl⟩⟩
  have h1 := s.curve_energy (X := X) hD hT hn hB le_rfl hlr.le le_rfl
  refine (h1.shrink hT).congr_on fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hlr.le (prim_cont hD.cont).continuousOn ht
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans hx.1, hx.2.trans hr⟩
  have h2 := s.curve_eq (X := X) (P := B) hD hT hx
  change _ = curve f X B T l r (T*prim f x)/√T
  rw [h2, timeCurve, place_eq hD hB hx' (hlo.trans_le (hf x hx))]

/-- No observation at a given time. -/
theorem time_ne (hD : Dens f g) (n : ℕ) (c : ℝ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, prim f (X i) ≠ c := by
  have := hD.prob
  have h1 : ∀ᵐ x ∂densLaw f, prim f x ≠ c := by
    have h2 : ∀ᵐ t ∂uniformTime, t ≠ c := Measure.ae_ne _ c
    rw [← hD.map] at h2
    exact ae_of_ae_map (prim_cont hD.cont).measurable.aemeasurable h2
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h1

/-- The same number of up-crossings in sets that agree on the sample. -/
theorem ups_le_of_imp {I J : Set ℝ} (h : ∀ i, X i ∈ I → X i ∈ J) : ups X B I ≤ ups X B J :=
  Set.ncard_le_ncard (fun i hi => ⟨h i hi.1, hi.2⟩) (Set.toFinite _)

/-- The extension of f has the same distribution function on [0,1]. -/
theorem prim_ext {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : prim (ext f) x = prim f x := by
  unfold prim
  refine intervalIntegral.integral_congr fun y hy => ext_eq ?_
  rw [uIcc_of_le hx.1] at hy
  exact ⟨hy.1, hy.2.trans hx.2⟩

end OracleCount.SharpCount
