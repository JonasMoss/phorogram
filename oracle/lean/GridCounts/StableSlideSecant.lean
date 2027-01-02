module
public import GridCounts.StableReturnCount
public import GridCounts.StableVariation
import Mathlib.Tactic

/-! # Comparing the slopes of two paths between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On a best path, sum the turn bounds between edge midpoints. Integrate
the resulting slope bound along the linear interpolant, including
partial edges at either end. The two return errors then contribute at
most twice the height tolerance divided by the marked width.
-/

open Finset
namespace OracleCount.GridCone

variable {W : ℝ → ℝ} {S T : Set ℝ} {r H s D : ℝ}
  {x y : ℕ → ℝ} {j m a f c d i k : ℕ}

private theorem Route.slide_edge_band (hx : Route S 0 r x j)
    (hb : BestPath T (fee W id 0) x j) (hf : f < j) (hak : a ≤ k) (hkf : k ≤ f)
    (n : ℕ) (han : a ≤ n) (hnf : n ≤ f) :
    |edgeSlope W (x n) (x (n+1)) - edgeSlope W (x k) (x (k+1))| ≤ x (f+1)-x a := by
  let V (t : ℕ) := edgeSlope W (x t) (x (t+1))
  let B (t : ℕ) := (x t+x (t+1))/2
  have h (u v : ℕ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ f) :
      |V v - V u| ≤ x (f+1)-x a := by
    have hmid : |V v - V u| ≤ B v-B u := by
      rw [← sum_Ico_sub V huv,← sum_Ico_sub B huv]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t ht => ?_)
      have ht' := (mem_Ico.mp ht).2
      refine (hb.turn_le_avg (by omega : t+2 ≤ j)).trans_eq ?_
      unfold B
      ring
    have h₁ := hx.mono.monotoneOn (by omega : a ≤ j) (by omega : u ≤ j) hu
    have h₂ := hx.mono.monotoneOn (by omega : v+1 ≤ j) hf (by omega : v+1 ≤ f+1)
    unfold B at hmid
    linarith only [hmid,h₁,h₂,hx.inc u (by omega),hx.inc v (by omega)]
  rcases le_total k n with hkn|hnk
  · exact h k n hak hkn hnf
  rw [abs_sub_comm]
  exact h n k han hnk hkf

private theorem chord_increment {p q u v V B : ℝ} (hpq : p ≤ q)
    (h : |edgeSlope W u v - V| ≤ B) :
    |splitChord W q u v - splitChord W p u v - V*(q-p)| ≤ B*(q-p) := by
  rw [show splitChord W q u v - splitChord W p u v - V*(q-p) =
      (edgeSlope W u v - V)*(q-p) by unfold splitChord edgeSlope; ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hpq)]
  exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hpq)

private theorem Route.slide_chords (hx : Route S 0 r x j) {p q V B : ℝ}
    (haf : a ≤ f) (hf : f < j) (hp : p ≤ x (a+1)) (hq : x f ≤ q) (hpq : p ≤ q)
    (hs : ∀ n, a ≤ n → n ≤ f → |edgeSlope W (x n) (x (n+1))-V| ≤ B) :
    |splitChord W q (x f) (x (f+1)) - splitChord W p (x a) (x (a+1)) - V*(q-p)| ≤
      B*(q-p) := by
  induction f,haf using Nat.le_induction generalizing q with
  | base => exact chord_increment hpq (hs a le_rfl le_rfl)
  | succ f haf ih =>
    have hp' := hp.trans (hx.mono.monotoneOn (by omega : a+1 ≤ j)
      (by omega : f+1 ≤ j) (by omega))
    have hx' := hx.inc f (by omega)
    have h₁ := ih (by omega) hx'.le hp' (fun n hn hn' => hs n hn (by omega))
    have h₂ := chord_increment hq (hs (f+1) (by omega) le_rfl)
    rw [show splitChord W (x (f+1)) (x f) (x (f+1)) = W (x (f+1)) by
      simp [splitChord,(sub_pos.mpr hx').ne']] at h₁
    rw [show splitChord W (x (f+1)) (x (f+1)) (x (f+1+1)) = W (x (f+1)) by
      simp [splitChord]] at h₂
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

public theorem returnPair.slope_le (hp : returnPair W H s x j y m a f c d) (hs : 0 < s)
    (hx : Route S 0 r x j) (hb : BestPath S (fee W id 0) x j)
    (hy : Route S 0 r y m) (ho : BestPath T (fee W id 0) y m)
    (hci : c ≤ i) (hid : i+2 ≤ d) (hk : k < j)
    (hl : x k ≤ y (i+1)) (hr : y (i+1) ≤ x (k+1))
    (hD : D ≤ y (i+2)-y (i+1)) (hD' : 0 < D) :
    |edgeSlope W (y (i+1)) (y (i+2)) - edgeSlope W (x k) (x (k+1))| ≤
      2*(x (f+1)-x a) + 2*H/D := by
  obtain ⟨haf,hf,hcd,hd,h₀,h₁⟩ := hp
  have hca := sub_pos.mp (hs.trans_le h₀.1)
  have hdf := sub_pos.mp (hs.trans_le h₁.2.1)
  have hcl := hy.mono (hcd.trans hd) (by omega : i+1 ≤ m) (by omega)
  have hdr := hy.mono.monotoneOn (hid.trans hd) hd hid
  have hcd' := hy.mono (hcd.trans hd) hd (by omega : c < d)
  have hak : a ≤ k := Nat.lt_succ_iff.mp
    ((hx.mono.lt_iff_lt (haf.trans hf.le) hk).mp ((hca.trans hcl).trans_le hr))
  have hkf : k ≤ f := Nat.lt_succ_iff.mp ((hx.mono.lt_iff_lt hk.le hf).mp
    (hl.trans_lt ((hy.mono (by omega : i+1 ≤ m) hd (by omega)).trans hdf)))
  have hx' := hx.slide_chords haf hf (sub_pos.mp (hs.trans_le h₀.2.1)).le
    (sub_pos.mp (hs.trans_le h₁.1)).le hcd'.le (hx.slide_edge_band hb hf hak hkf)
  have hy' := hy.slide_chords (by omega : c ≤ d-1) (by omega)
    (hy.inc c (by omega)).le (hy.inc (d-1) (by omega)).le
    (by rw [show d-1+1 = d by omega]; exact hcd'.le)
    (hy.slide_edge_band ho (by omega) (by omega : c ≤ i+1) (by omega))
  rw [show d-1+1 = d by omega,
    show splitChord W (y d) (y (d-1)) (y d) = W (y d) by
      simp [splitChord,(sub_pos.mpr (hy.mono (by omega : d-1 ≤ m) hd (by omega))).ne'],
    show splitChord W (y c) (y c) (y (c+1)) = W (y c) by simp [splitChord]] at hy'
  have hm := sub_pos.mpr hcd'
  have hlen : D ≤ y d-y c := by linarith only [hD,hcl,hdr]
  have hspan : y d-y c ≤ x (f+1)-x a := by linarith only [hca,hdf]
  have hH := (abs_nonneg _).trans h₀.2.2
  have he : 2*H ≤ 2*H/D*(y d-y c) :=
    (div_mul_cancel₀ (2*H) hD'.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hlen (by positivity))
  apply le_of_mul_le_mul_right _ hm
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,abs_le]
  constructor <;> linarith only [abs_le.mp hx',abs_le.mp hy',abs_le.mp h₀.2.2,abs_le.mp h₁.2.2,
    he,mul_le_mul_of_nonneg_right hspan hm.le]

end OracleCount.GridCone
