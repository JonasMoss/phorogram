module

public import TwoNormal.DecideChain
public import TwoNormal.DecideRows
public import TwoNormal.LinesZone
import Mathlib.Tactic

/-!
# The bump and the loss of a chain of knots

In a flat interval `flow` is constant off the bump (`flow_const`) and differs from this constant by
at most `√(n θ)` on it (`flow_le`). In units of the width of the bump `tau` of a bin is a negative
multiple of `rstep` (`tau_zone`), so the sum of `tau` over a chain is a multiple of `rgain`
(`tau_row`).
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open TameBins CantorBins
open FreeCuts (Knot)
open Bump (Ready at')

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {s t : ℝ}

theorem flow_sub {f : ℝ → ℝ} (hf : Integrable f) (n : ℕ) (c s t : ℝ) :
    flow f n c t - flow f n c s = n * (∫ x in s..t, f x) - n * c * (t - s) := by
  rw [← intervalIntegral.integral_interval_sub_left (a := 0) hf.intervalIntegrable
    hf.intervalIntegrable]
  unfold flow; ring

/-- The change of `flow` between any two places is `n` times the integral of `f - c`. -/
theorem flow_diff {f : ℝ → ℝ} (hf : Integrable f) (n : ℕ) (c s t : ℝ) :
    flow f n c t - flow f n c s = n * ∫ x in s..t, (f x - c) := by
  rw [flow_sub hf, intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

variable (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K)
include R hh hJ

/-- **Off the bump `flow` is constant** in the flat interval. -/
theorem flow_const (ht : t ∈ Icc (sInf (J k)) (sSup (J k)))
    (ho : t ≤ mid (J k) ∨ mid (J k) + θ n / h (mid (J k)) ≤ t) :
    flow (bumped h J n) n (h (mid (J k))) t =
      flow (bumped h J n) n (h (mid (J k))) (sInf (J k)) := by
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [h1]
  have hlt := (Bump.flat_level hh hJ k).1
  have := flow_sub (R.twin hh hJ).density.integrable n (h (mid (J k))) (sInf (J k)) t
  rw [Lines.mean_flat R hh hJ k ⟨le_rfl, hlt.le⟩ ht h1 (by
    rw [one_div_div]
    exact ho.imp_right fun h2 => .inr ⟨by unfold mid; linarith, h2⟩)] at this
  linarith

/-- The change of `flow` in the flat interval, in units of the width of the bump. -/
theorem flow_bump (hs : s ∈ Icc (sInf (J k)) (sSup (J k)))
    (ht : t ∈ Icc (sInf (J k)) (sSup (J k))) :
    flow (bumped h J n) n (h (mid (J k))) t - flow (bumped h J n) n (h (mid (J k))) s =
      √(n * θ n) * ∫ x in (s - mid (J k)) * (h (mid (J k)) / θ n)..
        (t - mid (J k)) * (h (mid (J k)) / θ n), Bumps.bump x := by
  set c := h (mid (J k))
  have hc : 0 < c := by linarith [Bump.height hh hJ k]
  have hθ := R.θ_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans R.one
  have hq : 0 < √(n * θ n) := by positivity
  have e : ∫ x in s..t, (bumped h J n x - c) =
      ∫ x in s..t, c / √(n * θ n) * Bumps.bump ((x - mid (J k)) * (c / θ n)) :=
    intervalIntegral.integral_congr fun x hx => by
      have hx' := uIcc_subset_Icc hs ht hx
      rw [R.on_flat hh hJ k hx', at']
      ring
  have e2 := intervalIntegral.integral_comp_sub_right
    (fun y => Bumps.bump (y * (c / θ n))) (a := s) (b := t) (mid (J k))
  rw [flow_diff (R.twin hh hJ).density.integrable, e, intervalIntegral.integral_const_mul, e2,
    intervalIntegral.integral_comp_mul_right _ (div_pos hc hθ).ne', smul_eq_mul, inv_div]
  generalize ∫ x in (s - mid (J k)) * (c / θ n)..(t - mid (J k)) * (c / θ n), Bumps.bump x = I
  calc _ = n * θ n / √(n * θ n) * I := by field_simp
    _ = _ := by rw [Real.div_sqrt]

/-- **On the bump `flow` changes by at most `√(n θ)`.** -/
theorem flow_le (ht : t ∈ Icc (sInf (J k)) (sSup (J k))) :
    |flow (bumped h J n) n (h (mid (J k))) t -
      flow (bumped h J n) n (h (mid (J k))) (sInf (J k))| ≤ √(n * θ n) := by
  by_cases ho : t ≤ mid (J k) ∨ mid (J k) + θ n / h (mid (J k)) ≤ t
  · rw [flow_const R hh hJ k ht ho, sub_self, abs_zero]; positivity
  simp only [not_or, not_le] at ho
  obtain ⟨h1, h2⟩ := ho
  have hlt := (Bump.flat_level hh hJ k).1
  have hm : mid (J k) ∈ Icc (sInf (J k)) (sSup (J k)) :=
    ⟨by unfold mid; linarith, by unfold mid; linarith⟩
  have hr := R.rate_pos hh hJ k
  rw [← flow_const R hh hJ k hm (.inl le_rfl), flow_bump R hh hJ k hm ht, sub_self, zero_mul,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
    (b := (t - mid (J k)) * (h (mid (J k)) / θ n)) (f := Bumps.bump) (C := 1)
    fun x _ => bump_abs x
  have h4 : 0 ≤ (t - mid (J k)) * (h (mid (J k)) / θ n) :=
    mul_nonneg (by linarith) hr.le
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h4, one_mul] at h3
  refine h3.trans ?_
  rw [← le_div_iff₀ hr, one_div_div]
  linarith

/-- A place in the flat interval, scaled to `[0,1]`, in units of the width of the bump. -/
theorem unit_scaled (t : ℝ) : unit n ((law h).real (J k)) ((t - sInf (J k)) /
    (sSup (J k) - sInf (J k))) = (t - mid (J k)) * (h (mid (J k)) / θ n) := by
  have g := (sub_pos.2 (Bump.flat_level hh hJ k).1).ne'
  have := R.θ_pos.ne'
  rw [unit, Bump.mass hh hJ k]
  generalize h (mid (J k)) = c
  unfold mid
  field_simp
  ring

/-- **The loss of a bin in the flat interval** is minus the gain near the bump, times `n c`. The
counts may start at `o`. -/
theorem tau_zone {a b : Knot} {o : ℕ} (h1 : sInf (J k) ≤ a.1) (h2 : a.1 < b.1)
    (h3 : b.1 ≤ sSup (J k)) (ha : o ≤ a.2) (hb : o ≤ b.2) :
    tau (bumped h J n) n (h (mid (J k))) a b = -(n * h (mid (J k))) *
      rstep n ((law h).real (J k)) ((a.1 - sInf (J k)) / (sSup (J k) - sInf (J k)), a.2 - o)
        ((b.1 - sInf (J k)) / (sSup (J k) - sInf (J k)), b.2 - o) := by
  have hc : 0 < h (mid (J k)) := by linarith [Bump.height hh hJ k]
  have hθ := R.θ_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans R.one
  have g := sub_pos.2 h2
  have e := flow_bump R hh hJ k ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩
  simp only [rstep, unit_scaled R hh hJ k]
  rw [← e, tau, Nat.cast_sub ha, Nat.cast_sub hb]
  have e2 : n * θ n * ((b.1 - mid (J k)) * (h (mid (J k)) / θ n) -
      (a.1 - mid (J k)) * (h (mid (J k)) / θ n)) = n * h (mid (J k)) * (b.1 - a.1) := by
    field_simp; ring
  rw [e2]
  unfold lev
  field_simp
  ring

/-- **The loss of a chain in the flat interval.** -/
theorem tau_row {o : ℕ} : ∀ {l : List Knot}, l.Pairwise (·.1 < ·.1) →
    (∀ a ∈ l, a.1 ∈ Icc (sInf (J k)) (sSup (J k)) ∧ o ≤ a.2) →
      bins (tau (bumped h J n) n (h (mid (J k)))) l = -(n * h (mid (J k))) *
        rgain n ((law h).real (J k))
          (l.map fun a => ((a.1 - sInf (J k)) / (sSup (J k) - sInf (J k)), a.2 - o))
  | [], _, _ => by simp [rgain]
  | [_], _, _ => by simp [rgain]
  | a :: b :: l, hl, H => by
    rw [List.pairwise_cons] at hl
    have ha := H a (by simp)
    have hb := H b (by simp)
    have ih := tau_row hl.2 fun c hc => H c (List.mem_cons_of_mem _ hc)
    rw [bins_cons₂, ih, tau_zone R hh hJ k ha.1.1 (hl.1 b (by simp)) hb.1.2 ha.2 hb.2]
    simp only [List.map_cons, rgain]
    ring

end TwoNormal.Decide
