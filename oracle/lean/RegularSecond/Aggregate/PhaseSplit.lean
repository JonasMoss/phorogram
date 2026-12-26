module

public import RegularSecond.Aggregate.PhaseFine
public import RegularSecond.Aggregate.PhaseDiag
public import RegularSecond.Aggregate.PhaseCompare
public import RegularSecond.LineSpline.Drift

/-! # A single common center for the residuals of all eight phases -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

private theorem together {f : ℝ → ℝ} (s : Finset (Fin 8))
    {P : Fin 8 → ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : ∀ i, Likely f (P i)) :
    Likely f fun n X => ∀ i ∈ s, P i n X := by
  induction s using Finset.induction_on with
  | empty => exact (h 0).mono (.of_forall fun _ _ _ p hp => (Finset.notMem_empty p hp).elim)
  | @insert p s _ ih =>
    refine ((h p).and ih).mono (.of_forall fun n X ⟨hp, hs⟩ i hi => ?_)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hp
    · exact hs i hi

/-- The derivative and hence the subtracted center can be chosen independently of phase. -/
theorem split_likely {f v : ℝ → ℝ} {C c : ℝ} {k : ℕ → ℝ → ℝ → ℝ}
    (D : LineSpline.Dens univ f v C) (hc : 0 < c) (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) :
    Likely f fun n X => ∃ t : ℝ, ∀ p : Fin 8, ∃ (d : ℝ → ℝ) (r : ℕ → ℝ),
      Moving.Fine (fun m => edge m p) f v c 1 n (linePilot (k n) X) d r ∧
      ∀ m ∈ menu n, residual (fun x => linePilot (k n) X x - f x) (1/m) (edge m p) X - t =
        Moving.exc (fun j => edge j p) f v d c (fun x => linePilot (k n) X x - f x) r n m := by
  have h := together Finset.univ (fun p => Shift.rho_likely (fun m => edge m p) D hc K)
  refine (h.and (slim_likely D (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hc K)).mono ?_
  filter_upwards with n X ⟨h1, d, hE, hd⟩
  let t := sig v d (gap4 c n) / (6 * bestCount (LineSpline.pr v) n ^ 2)
  refine ⟨t, fun p => ⟨d, fun m => Shift.rho (edge m p) f (1/m)
    (fun x => linePilot (k n) X x - f x) X, ⟨hE, hd, fun m hmm => ?_⟩, fun m _ => ?_⟩⟩
  · obtain ⟨a1,a2⟩ := h1 p (Finset.mem_univ p) m hmm
    have e : Shift.rho (edge m p) f (1/m) (fun x => linePilot (k n) X x - f x) X =
        Shift.rhoOut (edge m p) f (1/m) (k n) X +
        (∑ i, Shift.dq (edge m p) (k n) (1/m) (X i) (X i)) / (n:ℝ)^2 := by
      rw [Shift.rhoOut]; ring
    rw [e]
    have := abs_add_le (Shift.rhoOut (edge m p) f (1/m) (k n) X)
      ((∑ i, Shift.dq (edge m p) (k n) (1/m) (X i) (X i)) / (n:ℝ)^2)
    linarith
  · unfold Moving.exc Moving.crossAt Shift.rho residual Shift.dev t
    ring

end OracleCount.RegularSecond.Aggregate.Phases
