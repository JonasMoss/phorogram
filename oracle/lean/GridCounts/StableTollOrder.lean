module
public import GridCounts.StableTollOrderKnot
import Mathlib.Tactic

/-! # Strict order throughout an expensive stretch

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every overlapping pair has positive cost of exchange. Continuity gives one
sign for the height difference, including the endpoints of the stretch.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {j K i a b d m k : ℕ} {C r v D ρ : ℝ}
    {S : Set ℝ} {x y : ℕ → ℝ} {W : ℝ → ℝ}

theorem continuous_rampHeight (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :
    Continuous (rampHeight W x j) := by
  unfold rampHeight rampLin ramp
  fun_prop

/-- A signed competitor cannot touch the zero-price interpolant anywhere
on the stretch, including its endpoints. -/
theorem tollRun.ne (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hid : i ≤ d) (hspan : (↑(d-i):ℝ) ≤ ρ*(↑(b-i)+K))
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ C/32*(↑(b-i)+K))
    {t : ℝ} (ht : t ∈ Icc (x i) (x d)) :
    rampHeight W x j t ≠ rampHeight W y m t := by
  rcases lt_or_eq_of_le ht.2 with htd|rfl
  · have hlt : d-i < b-i := Nat.cast_lt.mp (hspan.trans_lt (h.span hx hs hC hρ))
    have hdb : d < b := by omega
    have hj := h.peak.2.1
    have hd := hdb.le.trans hj
    obtain ⟨a,ha,hl,hr⟩ := hx.reveal_bracket ((hx.site (hid.trans hd)).2.1.trans ht.1)
      (htd.trans_le (hx.site hd).2.2)
    have hia : i ≤ a := by
      by_contra! hn
      exact (ht.1.trans_lt hr).not_ge (hx.mono.monotoneOn ha (hid.trans hd) hn)
    have had : a < d := by
      by_contra! hn
      exact (hl.trans_lt htd).not_ge (hx.mono.monotoneOn hd ha.le hn)
    exact h.edge_ne hx ox hs hC hρ hia
      ((Nat.cast_le.mpr (Nat.sub_le_sub_right had i)).trans hspan)
      hy oy hv ⟨hl,hr.le⟩
  exact h.knot_ne hx hs hC hρ hid hspan hy oy hv

/-- All reference edges in the stretch have the same strict height order
against this signed prefix. The sign may depend on the prefix. -/
theorem tollRun.order (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hid : i ≤ d) (hspan : (↑(d-i):ℝ) ≤ ρ*(↑(b-i)+K))
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ C/32*(↑(b-i)+K)) :
    (∀ t ∈ Icc (x i) (x d), rampHeight W x j t < rampHeight W y m t) ∨
      (∀ t ∈ Icc (x i) (x d), rampHeight W y m t < rampHeight W x j t) := by
  let f := fun t => rampHeight W x j t - rampHeight W y m t
  have hf : Continuous f := (continuous_rampHeight W x j).sub (continuous_rampHeight W y m)
  have hn (t) (ht : t ∈ Icc (x i) (x d)) : f t ≠ 0 :=
    sub_ne_zero.mpr (h.ne hx ox hs hC hρ hid hspan hy oy hv ht)
  by_contra! he
  obtain ⟨⟨s,hs,h₁⟩,t,ht,h₂⟩ := he
  have hz : 0 ∈ Icc (f t) (f s) := ⟨sub_nonpos.mpr h₂,sub_nonneg.mpr h₁⟩
  obtain ⟨z,hz,he⟩ := isPreconnected_Icc.intermediate_value ht hs hf.continuousOn hz
  exact hn z hz he

/-- Choose one orientation for all allowable terminal indices at once. -/
theorem tollRun.orientation (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ C/32*(↑(b-i)+K)) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ d : ℕ, i ≤ d → (↑(d-i):ℝ) ≤ ρ*(↑(b-i)+K) →
      ∀ t ∈ Icc (x i) (x d), 0 < σ*(rampHeight W x j t-rampHeight W y m t) := by
  have hi := h.knot_ne hx hs hC hρ (le_refl i)
    (by rw [Nat.sub_self,Nat.cast_zero]; positivity) hy oy hv
  have h₀ (d : ℕ) (hid : i ≤ d) (hspan : (↑(d-i):ℝ) ≤ ρ*(↑(b-i)+K)) :
      x i ∈ Icc (x i) (x d) := by
    have hlt : d-i < b-i := Nat.cast_lt.mp (hspan.trans_lt (h.span hx hs hC hρ))
    have hdj : d ≤ j := (show d ≤ b by omega).trans h.peak.2.1
    exact ⟨le_rfl,hx.mono.monotoneOn (hid.trans hdj) hdj hid⟩
  rcases lt_or_gt_of_ne hi with hs'|hs'
  · refine ⟨-1,by simp,?_⟩
    intro d hid hspan t ht
    have ho := (h.order hx ox hs hC hρ hid hspan hy oy hv).resolve_right fun hh =>
      hs'.not_ge (hh _ (h₀ d hid hspan)).le
    linarith only [ho t ht]
  refine ⟨1,abs_one,?_⟩
  intro d hid hspan t ht
  have ho := (h.order hx ox hs hC hρ hid hspan hy oy hv).resolve_left fun hh =>
    hs'.not_ge (hh _ (h₀ d hid hspan)).le
  rw [one_mul]
  exact sub_pos.mpr (ho t ht)

end OracleCount.GridCone
