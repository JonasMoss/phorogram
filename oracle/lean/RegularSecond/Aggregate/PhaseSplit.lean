module

public import RegularSecond.Aggregate.PhaseFine
public import RegularSecond.Aggregate.PhaseExceptional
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

theorem poly_of_power {f : ℝ → ℝ} {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {L α : ℝ}
    (ha : 0 < α) (h : ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ P n X} ≤
      ENNReal.ofReal (L * (n:ℝ)^(-α))) : PolyLikely f P := by
  refine ⟨_,half_pos ha,?_⟩
  filter_upwards [h,LineH1.absorb_power L ha] with n hn ht
  exact hn.trans (ENNReal.ofReal_le_ofReal ht)

/-- The derivative and hence the subtracted center can be chosen independently of phase. -/
theorem split_rate {f v : ℝ → ℝ} {C c : ℝ} {k : ℕ → ℝ → ℝ → ℝ}
    (D : LineSpline.Dens univ f v C) (hc : 0 < c) (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) :
    PolyLikely f fun n X => ∃ t : ℝ, ∀ p : Fin 8, ∃ (d : ℝ → ℝ) (r : ℕ → ℝ),
      Moving.Fine (fun m => edge m p) f v c 1 n (linePilot (k n) X) d r ∧
      ∀ m ∈ menu n, residual (fun x => linePilot (k n) X x - f x) (1/m) (edge m p) X - t =
        Moving.exc (fun j => edge j p) f v d c (fun x => linePilot (k n) X x - f x) r n m := by
  have h : PolyLikely f fun n X => ∀ p ∈ (Finset.univ : Finset (Fin 8)), ∀ m ∈ menu n,
    |Shift.rhoOut (edge m p) f (1 / m) (k n) X| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) ∧
    |(∑ i, Shift.dq (edge m p) (k n) (1 / m) (X i) (X i)) / (n:ℝ) ^ 2| ≤
      (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + fac c n m * Shift.spread (edge m p) f (1 / m) := by
    apply poly_finset Finset.univ
    intro p _
    obtain ⟨L,hL⟩ := Shift.rho_rate (fun m => edge m p) D hc K
    exact poly_of_power (by norm_num : (0:ℝ) < 7/100) hL
  have hs : PolyLikely f fun _ X => Slim univ f v c k X :=
    poly_of_power (by norm_num : (0:ℝ) < 1/200)
      (slim_rate D (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hc K)
  refine (h.and hs).mono ?_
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

theorem split_likely {f v : ℝ → ℝ} {C c : ℝ} {k : ℕ → ℝ → ℝ → ℝ}
    (D : LineSpline.Dens univ f v C) (hc : 0 < c) (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) :
    Likely f fun n X => ∃ t : ℝ, ∀ p : Fin 8, ∃ (d : ℝ → ℝ) (r : ℕ → ℝ),
      Moving.Fine (fun m => edge m p) f v c 1 n (linePilot (k n) X) d r ∧
      ∀ m ∈ menu n, residual (fun x => linePilot (k n) X x - f x) (1/m) (edge m p) X - t =
        Moving.exc (fun j => edge j p) f v d c (fun x => linePilot (k n) X x - f x) r n m := by
  obtain ⟨α,hα,h⟩ := split_rate D hc K
  exact tendsto_measure_of_le (u := fun n : ℕ => (n:ℝ)^(-α))
    ((tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))) h

end OracleCount.RegularSecond.Aggregate.Phases
