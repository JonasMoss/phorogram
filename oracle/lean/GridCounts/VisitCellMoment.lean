module
public import GridCounts.VisitCell
public import GridCounts.WindowEstimate
import Mathlib.Tactic

/-! # From local visit moments to the window estimate

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i) and Corollary 3.
A common second moment bound on full grid intervals gives the same
bound for each clipped cell, including cells with at most one site.
-/

open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem windowRMS_le_visitMax {P : Measure ℝ} [IsProbabilityMeasure P]
    {n r : ℕ} {T G β₀ a A B L U σ D Q : ℝ}
    (ht : 0 < T) (hg : 0 < G) (hL : A ≤ L) (hU : U ≤ B)
    (hs : ∀ q, PhysicalSlope A B σ q → ∀ u v, A ≤ u → u < v → v ≤ B → BoundedSlope u v D q)
    (hQ : 1 ≤ Q)
    (h : ∀ {l : ℝ} {N : ℕ}, 1 ≤ N → A ≤ l → l+N/G ≤ B → T*((l+N/G)-l) ≤ 1 →
      Integrable (fun z => (visitMax n T G l l (l+N/G) D β₀ z)^2) (iidLaw P n) ∧
      (∫ z, (visitMax n T G l l (l+N/G) D β₀ z)^2 ∂iidLaw P n) ≤ Q^2) :
    windowRMS P n r T G β₀ a A B L U σ ≤ Q := by
  have h0 : 0 ≤ Q := zero_le_one.trans hQ
  refine Real.iSup_le (fun i => sqrt_le_iff.mpr ⟨h0,?_⟩) h0
  have hi : Integrable (fun z => (cellMax T G β₀ a A B L U σ i z)^2) (iidLaw P n) :=
    (cellMax_memLp hg i).integrable_sq
  rcases cellMax_le_visitMax_or_one (n := n) (a := a) (β₀ := β₀) ht hg hL hU hs i with
    h1 | ⟨l,N,hN,hl,hu,hlen,hv⟩
  · calc
      _ ≤ ∫ _z, Q^2 ∂iidLaw P n :=
        integral_mono hi (integrable_const _) (fun z =>
          pow_le_pow_left₀ (cellMax_nonneg i z) ((h1 z).trans hQ) _)
      _ = Q^2 := by simp
  · obtain ⟨hint,hbound⟩ := h hN hl hu hlen
    exact (integral_mono hi hint (fun z =>
      pow_le_pow_left₀ (cellMax_nonneg i z) (hv z) _)).trans hbound

end OracleCount.GridCone
