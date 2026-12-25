module

public import TameBins.NearBasic
public import TameBins.LinksBins
public import LineCount.Events
import Mathlib.Tactic

/-!
# Near best fits exist, and Markov's inequality for the number of bins

Almost every sample has fits arbitrarily close to the least loss. So a bound for the number of bins
is not negative, and a bound in mean gives a bound with large probability.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Few
open OracleCount (Bins LineFit binValue meets tailLaw)
open OracleCount.LineCount (LMostly)
variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {δ : ℝ}

/-- One bin contains all observations. -/
theorem exists_fitD (hX : ∀ i, X i ∈ D) (hX' : ∀ i, ∃ d ∈ D, X i < d) : ∃ B, FitD D X B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, ⟨by simp, by simp, fun k => k.elim0⟩, by simp⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose d hd hlt using hX'
  obtain ⟨i, hi⟩ := Finite.exists_min X
  obtain ⟨j, hj⟩ := Finite.exists_max d
  refine ⟨{(X i, d j)}, ⟨fun e he => ?_, fun e he g hg => ?_, fun k => ?_⟩, fun e he => ?_⟩
  · rw [Finset.mem_singleton.mp he]; exact (hlt i).trans_le (hj i)
  · exact .inl ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hg).symm)
  · exact ⟨_, Finset.mem_singleton_self _, hi k, (hlt k).trans_le (hj k)⟩
  · rw [Finset.mem_singleton.mp he]; exact ⟨hX i, hd j⟩

/-- There are fits arbitrarily close to the least loss, as soon as there is a fit. -/
theorem exists_nearD (hf : Density f) (hD : D.Nonempty) (h : ∃ B, FitD D X B) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B, NearD D f X τ B := by
  obtain ⟨C, hC⟩ := loss_lower hf n
  let L : Set ℝ := (fun B : Bins => ∑ e ∈ B, binValue f X e.1 e.2) '' {B | FitD D X B}
  have hb : BddBelow L := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨s, h1, h2, -⟩ := exists_hist_of_bins hD hB.1 hB.2 f
    exact (hC X D s h1).trans_eq h2
  have hne : L.Nonempty := h.elim fun B hB => ⟨_, B, hB, rfl⟩
  obtain ⟨_, ⟨B, hB, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hτ
  exact ⟨B, hB, fun E hE => hlt.le.trans (add_le_add (csInf_le hb ⟨E, hE, rfl⟩) le_rfl)⟩

/-- **Almost surely there are near best fits** for each tolerance. -/
theorem ae_exists_nearD (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    ∀ᵐ X ∂samples f n, ∀ τ : ℝ, 0 < τ → ∃ B, NearD D f X τ B := by
  have h0 : volume {x | x ∈ D ∧ ∀ d ∈ D, d ≤ x} = 0 := by
    have : {x | x ∈ D ∧ ∀ d ∈ D, d ≤ x}.Subsingleton :=
      fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
    exact this.countable.measure_zero _
  obtain ⟨a, ha, -⟩ := hf.exists_lt hD
  filter_upwards [ae_samples hf n (P := fun x => x ∈ D ∧ ∃ d ∈ D, x < d) (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hfx
    refine ⟨hD.mem hfx, ?_⟩
    by_contra! h
    exact hx ⟨hD.mem hfx, h⟩)] with X hX τ hτ
  exact exists_nearD hf ⟨a, ha⟩ (exists_fitD (fun i => (hX i).1) fun i => (hX i).2) hτ

/-- **From the mean to large probability.** -/
theorem mostly_of_meetD (hf : Density f) (hD : IsDomain f D) {c t : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, MeetD D f n S (c n) ∧ 0 < t n ∧ c n ≤ δ * t n) :
    LMostly f δ fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → (meets X B S : ℝ) ≤ t n := by
  refine LMostly.of_mean (c := t) ?_
  filter_upwards [h] with n ⟨⟨U, h1, h2, h3⟩, ht, hc⟩
  refine ⟨ht, U, ?_, h1, h2.trans hc, h3.mono fun X ⟨τ, hτ, hX⟩ hU =>
    ⟨τ, hτ, fun B hB => (hX B hB).trans hU⟩⟩
  filter_upwards [h3, ae_exists_nearD hf hD n] with X ⟨τ, hτ, hX⟩ h4
  obtain ⟨B, hB⟩ := h4 τ hτ
  exact (Nat.cast_nonneg _).trans (hX B hB)

/-- `Mostly` follows from failure probabilities that are as small as one likes. -/
theorem mostly_of_all {A : ∀ n : ℕ, (Fin n → ℝ) → Bins → Prop}
    (h : ∀ δ : ℝ, 0 < δ → LMostly f δ fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → A n X B) :
    Mostly f D A := OracleCount.LineCount.LWHP.of_mostly h

end TameBins.Few
