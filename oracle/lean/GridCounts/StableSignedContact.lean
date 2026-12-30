module
public import GridCounts.StableSignedCell
import Mathlib.Tactic

/-! # Detecting near contacts under a signed optimal edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The full optimum skips the doubled cell, so it remains optimal with the
cell deleted. Both chord errors are unchanged after centering. All N
trial sites stay at least D from both endpoints, so even a positive fee
of up to D³/4 is covered by the split savings.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem split_cost_lt {A B z D v : ℝ} (hD : 0 < D) (hv : v ≤ D^3/4)
    (hl : D ≤ z-A) (hr : D ≤ B-z) :
    D^2/4 < splitRadius z A B ∧
      v + (B-A)/((z-A)*(B-z))*((D^2/4)^2 - (splitRadius z A B)^2) < 0 := by
  let P := (z-A)*(B-z)
  have hp : D^2 ≤ P := (sq D).trans_le (mul_le_mul hl hr hD.le (hD.le.trans hl))
  have hp' := (sq_pos_of_pos hD).trans_le hp
  have hb : 2*D ≤ B-A := by linarith
  change D^2/4 < P/2 ∧ v + (B-A)/P*((D^2/4)^2-(P/2)^2) < 0
  refine ⟨by linarith,?_⟩
  have hs : P^2/8 < (P/2)^2-(D^2/4)^2 := by
    linarith only [pow_le_pow_left₀ (sq_nonneg D) hp 2,sq_pos_of_pos hp']
  have he : v < (B-A)/P*((P/2)^2-(D^2/4)^2) := by
    calc
      _ ≤ D^3/4 := hv
      _ = (2*D)*D^2/8 := by ring
      _ ≤ (B-A)*P/8 := by gcongr; linarith
      _ = (B-A)/P*(P^2/8) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hs (div_pos (by linarith) hp')
  linarith only [he]

variable {u L a b D η v : ℝ} {x : ℕ → ℝ} {i j N : ℕ} {p : Path × Path}

theorem Route.signed_contact (hx : Route (latticeSites 0 u) 0 L x j)
    (hbest : BestPath (latticeSites 0 u) (fee (linePath p) id v) x j)
    (hi : i < j) (hu : 0 < u) (hD : 0 < D) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hN : (N:ℝ)*u ≤ η*D) (hb : b ∈ latticeSites 0 u ∩ Icc 0 L)
    (hb₁ : a ≤ b) (hb₂ : b < a+D) (hl : x i + D ≤ a) (hr : a+2*D+D ≤ x (i+1))
    (h₁ : (|splitChord (linePath p) b (x i) (x (i+1)) - linePath p b| + D^2/4)^2 ≤ η/4*u)
    (h₂ : (splitChord (linePath p) (a+2*D) (x i) (x (i+1)) - linePath p (a+2*D))^2*(N*u)
      ≤ η/4*D^2) (hv : v ≤ D^3/4) :
    p ∈ signedCell (latticeSites 0 u) L a (a+2*D) u (D^2/4) η v N := by
  let c := a+2*D
  have hbc : b < c := by unfold c; linarith
  have hdc : D ≤ c-b := by unfold c; linarith
  have hxl : x i ≤ a := by linarith
  have hxr : c ≤ x (i+1) := by unfold c; linarith
  have hskip (k : ℕ) (hk : k ≤ j) : x k ∉ Set.Ioo a c := by
    intro hm
    rcases le_or_gt k i with h|h
    · exact hm.1.not_ge ((hx.mono.monotoneOn hk hi.le h).trans hxl)
    exact hm.2.not_ge (hxr.trans (hx.mono.monotoneOn hi hk h))
  let T := latticeSites 0 u \ Set.Ioo a c
  have hx' : Route T 0 L x j :=
    ⟨hx.left,hx.right,fun k hk => ⟨hx.mem k hk,hskip k hk⟩,hx.inc⟩
  have he (s : ℝ) (hs : s ∈ T ∩ Icc 0 L) :
      outsideTrace b c p s = linePath p s - linePath p 0 := by
    rcases le_or_gt s a with h|h
    · exact outsideTrace_of_le hs.2.1 (h.trans hb₁) c p
    exact outsideTrace_of_ge hbc (le_of_not_gt fun h' => hs.1.2 ⟨h,h'⟩) p
  have hb' : BestPath T (fee (outsideTrace b c p) id v) x j := by
    apply hx'.best_height_shift_signed (W := linePath p) (c := -linePath p 0)
      (fun s hs => (he s hs).trans (sub_eq_add_neg _ _))
    exact ⟨hx'.mem,hx'.inc,fun y m h₀ h₁ hm hinc =>
      hbest.best y m h₀ h₁ (fun k hk => (hm k hk).1) hinc⟩
  refine ⟨⟨b,hb,x i,hx.site hi.le,x (i+1),hx.site hi,?_,?_⟩,?_⟩
  · refine ⟨hb₁,hbc,hN.trans (mul_le_mul_of_nonneg_left hdc hη.le),
      by linarith only [hl,hb₁,hD],hxr,?_⟩
    intro k hk
    constructor
    · obtain ⟨m,hm⟩ := hb.1
      refine ⟨m+k+1,?_⟩
      rw [← hm]
      push_cast
      ring
    have hk' : (k+1:ℝ)*u ≤ N*u := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hu.le
    have hg : (k+1:ℝ)*u ≤ D := hk'.trans (hN.trans
      (mul_le_of_le_one_left hD.le (by linarith only [hη'])))
    have h₃ : D ≤ b+(k+1:ℝ)*u - x i := by
      linarith only [hl,hb₁,show 0 < (k+1:ℝ)*u by positivity]
    have h₄ : D ≤ x (i+1) - (b+(k+1:ℝ)*u) := by linarith only [hr,hb₂,hg]
    exact split_cost_lt hD hv h₃ h₄
  · refine ⟨⟨x,j,hx',hb',i,hi,rfl,rfl⟩,?_⟩
    have hc (z) (hz : outsideTrace b c p z = linePath p z - linePath p 0) :
        splitChord (outsideTrace b c p) z (x i) (x (i+1)) - outsideTrace b c p z =
          splitChord (linePath p) z (x i) (x (i+1)) - linePath p z := by
      unfold splitChord
      rw [he _ (hx'.site hi.le),he _ (hx'.site hi),hz]
      ring
    change (_ ≤ _) ∧ (_ ≤ η/4*(c-b)^2)
    rw [hc b (outsideTrace_of_le hb.2.1 le_rfl _ _),hc c (outsideTrace_of_ge hbc le_rfl _)]
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hdc 2)
      (by positivity))⟩
  intro h
  obtain ⟨k,hk,hk'⟩ := h hx hbest
  exact hskip k hk hk'

end OracleCount.GridCone
