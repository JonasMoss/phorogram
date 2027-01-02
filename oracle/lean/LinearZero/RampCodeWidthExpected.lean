module

public import LinearZero.RampCodeWidthPropose
public import LinearZero.RampCodeWidthLegal

@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
namespace Width
open Adaptive Scan.Q
variable {n : ℕ}



open MeasureTheory GapIntegral FreeCuts
open scoped ENNReal

theorem graphW (hn : 0 < n) (j : ℕ) : GraphFits hn j (10000000*(span n j)^2) := by
  intro Y hy
  let L := 100*span n j
  let W := 10000000*(span n j)^2
  have hw : 1000*L*L ≤ W := by unfold W L; exact le_of_eq (by ring)
  have hc : n ≤ L := by unfold L span; omega
  have hb : bits n j ≤ L := by unfold L span; omega
  have hm : 64 ≤ L := by unfold L span; omega
  have hr : Room Y L W :=
    ⟨hm,hc,hw,fun i => (queryH hy i).trans (by unfold L span; omega)⟩
  have hd := denom_size hn j
  have hs : Scan.Q.Bits.bits n (denom n j).size ≤ L := by
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold Scan.Q.Bits.bits L span
    omega
  have r : ScanRoom Y L W := ⟨hr,hn,denom n j,hy,hs⟩
  have hg : (scale (bits n j) Y).size ≤ 5*L :=
    (scaleSize hy _).trans (by unfold L span; omega)
  simp -implicitDefEqProofs only [arcsP,bindW,ordered_out,each_out,propose_out]
  refine ⟨orderedW r,eachW (fun e _ => proposeW hr hn e hb hg),?_⟩
  rw [← List.flatMap_def]
  exact keepW (l := generate hn (bits n j) Y) fun a ha => legalW hr hg (raw_stored hn hy ha)

/-- All operands of the generated round, including rejected candidates and
the unnormalized intermediate arithmetic. Tape width counts an extra bit. -/
theorem width_bound (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) (hw : ∀ i, w i < 2^bits n j) :
    (tape (program hn j w)).width ≤ 10000001*(span n j)^2 := by
  have h := programW hn w hw (graphW hn j) (by gcongr; decide)
  unfold Fits at h
  have hs : 1 ≤ (span n j)^2 := one_le_pow₀ (by unfold span; omega)
  omega

theorem budget (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) (hw : ∀ i, w i < 2^bits n j) :
    fitsBudget hn 1000 10000001 j w = true := by
  simp only [fitsBudget,decide_eq_true_eq]
  exact ⟨Count.instruction_bound hn j w,width_bound hn j w hw⟩

/-- Expected elementary arithmetic bit cost of the actual stopped ramp trace.
The cost model excludes memory access and control flow. -/
theorem expected_ramp_arithmetic (hn : 0 < n)
    {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, arithmetic hn X ∂sampleLaw p n) ≤
      ↑(factorBits 1000 10000001) * (↑(allowance n 0) + ENNReal.ofReal
        (((roundLimit n * 3^10:ℕ):ℝ) * ((base n:ℝ)+1+J)^10 * (J+moment 10))) :=
  expected_arithmetic hn (budget hn) hp hM hden hJ

end Width
end LinearZero.GridPath.Meter.Serial.Code
