module

public import TameBins.ProfileLlnBest
public import TameBins.ProfileLawInterface
import Mathlib.Tactic

/-!
# The law of large numbers: the scale is close to the model

If `n t f(t)` is close to `lam` on a stretch, then the inverse of the scale is close to the model
`lam` there. And best lists do not change if all places are shifted.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks Frame)

variable {f S : ℝ → ℝ} {D Ξ : Set ℝ} {n : ℕ} {M z r₀ Y a L ε ω lam σ σ' : ℝ} {r₁ : EReal}
  {cs : List ℕ}

theorem place_deriv (h : Frame f D n M z r₀ r₁ Y) {x : ℝ} (hx : x ∈ seg r₀ r₁) :
    HasDerivAt (place f n r₀) (n * f x) x := by
  have hi := h.density.integrable
  have ho : IsOpen (seg r₀ r₁) := Exhaust.isOpen_seg _ _
  have hc : ContinuousAt f x := (h.cont x hx).continuousAt (ho.mem_nhds hx)
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hi.1.stronglyMeasurableAtFilter hc).const_mul _

/-- **The scale and the model.** -/
theorem scale_close (h : Frame f D n M z r₀ r₁ Y) (hS : ∀ y ∈ Ioo 0 Y, place f n r₀ (S y) = y)
    (ha : 0 ≤ a) (hL : 0 < L) (haY : a + L < Y) (hε : 0 < ε) (hω : 0 ≤ ω) (hlam : ε ≤ lam)
    (hs : ∀ x ∈ seg r₀ r₁, place f n r₀ x ∈ Ioc a (a + L) →
      ε ≤ strength f n z x ∧ |strength f n z x - lam| ≤ ω) :
    Close (L * ω / ε ^ 2 + ω / ε) (Ioc 0 L) (model lam) fun y => S (a + y) := by
  have hl : 0 < lam := hε.trans_le hlam
  set V := place f n r₀ with hV
  have hmono : Monotone V := Sparse.Prob.place_mono h.density
  have hpl : ∀ y ∈ Ioc 0 L, V (S (a + y)) = a + y := fun y hy =>
    hS _ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hseg : ∀ x, V x ∈ Ioc a (a + L) → x ∈ seg r₀ r₁ := fun x hx =>
    (Sparse.Prob.place_mem h x).1 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hz : ∀ x ∈ seg r₀ r₁, 0 < x - z := fun x hx => by
    have : r₀ < x := EReal.coe_lt_coe_iff.1 hx.1
    linarith [h.left]
  have hsm : ∀ x, V x ∈ Ioc a (a + L) → strength f n z x = (x - z) * (n * f x) := fun x _ => by
    rw [strength]; ring
  let g (x : ℝ) : ℝ := Real.log (x - z) - (V x - a) / lam
  have hg : ∀ x ∈ seg r₀ r₁, HasDerivAt g (1 / (x - z) - n * f x / lam) x := fun x hx => by
    have h1 := ((hasDerivAt_id x).sub_const z).log (hz x hx).ne'
    exact h1.sub (((place_deriv h hx).sub_const a).div_const lam)
  -- `g` varies little on the stretch
  have key : ∀ c d, V c ∈ Ioc a (a + L) → V d ∈ Ioc a (a + L) → c < d →
      |g d - g c| ≤ L * ω / ε ^ 2 := by
    intro c d hc hd hcd
    have hm : ∀ x ∈ Icc c d, V x ∈ Ioc a (a + L) := fun x hx =>
      ⟨hc.1.trans_le (hmono hx.1), (hmono hx.2).trans hd.2⟩
    have hm' : ∀ x ∈ Ioo c d, V x ∈ Ioc a (a + L) := fun x hx => hm x ⟨hx.1.le, hx.2.le⟩
    obtain ⟨ξ, hξ, h1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g _ hcd
      (fun x hx => (hg x (hseg x (hm x hx))).continuousAt.continuousWithinAt)
      (fun x hx => hg x (hseg x (hm' x hx))) V _
      (fun x hx => (place_deriv h (hseg x (hm x hx))).continuousAt.continuousWithinAt)
      (fun x hx => place_deriv h (hseg x (hm' x hx)))
    have hξ' := hm' ξ hξ
    have h2 := hs ξ (hseg ξ hξ') hξ'
    have h3 := hz ξ (hseg ξ hξ')
    have h4 : 0 < (n : ℝ) * f ξ := by
      have := hε.trans_le h2.1
      rw [hsm ξ hξ'] at this
      exact (pos_iff_pos_of_mul_pos this).1 h3
    set t := strength f n z ξ with ht
    have ht0 : 0 < t := hε.trans_le h2.1
    have h5 : g d - g c = (V d - V c) * (1 / t - 1 / lam) := by
      refine mul_right_cancel₀ h4.ne' ?_
      rw [← h1, show t = (ξ - z) * (n * f ξ) from hsm ξ hξ']
      generalize (n : ℝ) * f ξ = F at h4
      field_simp
    have h6 : |V d - V c| ≤ L := by
      rw [abs_of_nonneg (sub_nonneg.2 (hmono hcd.le))]; linarith [hc.1, hd.2]
    have h7 : |1 / t - 1 / lam| ≤ ω / ε ^ 2 := by
      rw [div_sub_div _ _ ht0.ne' hl.ne', abs_div, abs_of_pos (mul_pos ht0 hl)]
      rw [show 1 * lam - t * 1 = -(t - lam) by ring, abs_neg]
      refine div_le_div₀ hω h2.2 (by positivity) ?_
      rw [sq]; exact mul_le_mul h2.1 hlam hε.le ht0.le
    rw [h5, abs_mul, mul_div_assoc]
    exact mul_le_mul h6 h7 (abs_nonneg _) hL.le
  have key' : ∀ c d, V c ∈ Ioc a (a + L) → V d ∈ Ioc a (a + L) →
      |g d - g c| ≤ L * ω / ε ^ 2 := by
    intro c d hc hd
    rcases lt_trichotomy c d with H | rfl | H
    · exact key c d hc hd H
    · rw [sub_self, abs_zero]; positivity
    · rw [abs_sub_comm]; exact key d c hd hc H
  set x₀ := S (a + L)
  have hx₀ : V x₀ ∈ Ioc a (a + L) := by
    rw [hpl L ⟨hL, le_rfl⟩]; exact ⟨by linarith, le_rfl⟩
  refine ⟨Real.exp (g x₀), Real.exp_pos _, fun s hs' t ht' hst => ?_⟩
  set u := S (a + s)
  set v := S (a + t)
  have hu : V u = a + s := hpl s hs'
  have hv : V v = a + t := hpl t ht'
  have huv : u < v := not_le.1 fun H => by linarith [hmono H]
  have hm : ∀ x ∈ Icc u v, V x ∈ Ioc a (a + L) := fun x hx =>
    ⟨by linarith [hmono hx.1, hs'.1], by linarith [hmono hx.2, ht'.2]⟩
  have hm' : ∀ x ∈ Ioo u v, V x ∈ Ioc a (a + L) := fun x hx => hm x ⟨hx.1.le, hx.2.le⟩
  have hd : ∀ x ∈ seg r₀ r₁, HasDerivAt (fun x => Real.exp ((V x - a) / lam))
      (Real.exp ((V x - a) / lam) * (n * f x / lam)) x := fun x hx =>
    (((place_deriv h hx).sub_const a).div_const lam).exp
  obtain ⟨c, hc, h1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ huv
    (fun x hx => (hd x (hseg x (hm x hx))).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hseg x (hm' x hx))) id (fun _ => 1) continuousOn_id
    (fun x _ => hasDerivAt_id x)
  have hc' := hm' c hc
  obtain ⟨h2, h3⟩ := hs c (hseg c hc') hc'
  have h4 := hz c (hseg c hc')
  have h5 := hsm c hc'
  set q := strength f n z c
  have hq : 0 < q := hε.trans_le h2
  have e1 : (V u - a) / lam = s / lam := by rw [hu]; congr 1; ring
  have e2 : (V v - a) / lam = t / lam := by rw [hv]; congr 1; ring
  simp only [id, mul_one, e1, e2] at h1
  -- the increment, with the two factors near one
  have h6 : v - u = Real.exp (g c - g x₀ + (Real.log lam - Real.log q)) *
      (Real.exp (g x₀) * (model lam t - model lam s)) := by
    have e3 : Real.exp (g c - g x₀ + (Real.log lam - Real.log q)) * Real.exp (g x₀) =
        (c - z) * (lam / q) * Real.exp (-((V c - a) / lam)) := by
      rw [← Real.exp_add, show g c - g x₀ + (Real.log lam - Real.log q) + g x₀ =
        Real.log (c - z) + (Real.log lam - Real.log q) + -((V c - a) / lam) by simp only [g]; ring,
        Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_log h4, Real.exp_log hl, Real.exp_log hq]
    rw [← mul_assoc, e3, model, model, ← h1, Real.exp_neg]
    have h7 := (Real.exp_pos ((V c - a) / lam)).ne'
    have h8 : (c - z) * (n * f c) ≠ 0 := by rw [← h5]; exact hq.ne'
    have h9 : (n : ℝ) * f c ≠ 0 := right_ne_zero_of_mul h8
    rw [h5]
    generalize (n : ℝ) * f c = F at h9
    field_simp
  have h7 : |Real.log lam - Real.log q| ≤ ω / ε := by
    obtain ⟨g1, g2⟩ := abs_le.1 h3
    have hlog : ∀ p r : ℝ, ε ≤ r → 0 < p → p ≤ r + ω → Real.log p - Real.log r ≤ ω / ε := by
      intro p r hr hp hpr
      have hr0 : 0 < r := hε.trans_le hr
      rw [← Real.log_div hp.ne' hr0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hp hr0)).trans ?_
      rw [div_sub_one hr0.ne']
      exact (div_le_div_of_nonneg_right (by linarith) hr0.le).trans
        (div_le_div_of_nonneg_left hω hε hr)
    rw [abs_le]
    exact ⟨by linarith [hlog q lam hlam hq (by linarith)], hlog lam q h2 hl (by linarith)⟩
  have h8 : |g c - g x₀ + (Real.log lam - Real.log q)| ≤ L * ω / ε ^ 2 + ω / ε :=
    (abs_add_le _ _).trans (add_le_add (key' x₀ c hx₀ hc') h7)
  have h9 : 0 ≤ Real.exp (g x₀) * (model lam t - model lam s) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Steady.model_strictMono hl hst).le)
  change Real.exp _ * _ ≤ v - u ∧ v - u ≤ _
  rw [h6]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 h8).1) h9,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 h8).2) h9⟩

/-! ### Shifts -/

theorem cost_shift (S : ℝ → ℝ) (a : ℝ) (P : List (ℕ × ℝ × ℝ)) :
    packCost S (Move.move (a + ·) P) = packCost (fun y => S (a + y)) P := by
  simp only [packCost, Move.move, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp]
  congr 3
  ring

theorem onlyBest_shift {N : ℕ} {x : ℕ → ℝ} (h : OnlyBest (fun y => S (a + y)) x N cs) :
    OnlyBest S (fun k => a + x k) N cs := by
  obtain ⟨P, g, hg, h1, h2, h3⟩ := h
  refine ⟨Move.move (a + ·) P, g, hg, ?_, by rw [Move.counts_move, h2], fun Q hQ hne => ?_⟩
  · exact Move.pack_move (φ := (a + ·)) (add_right_strictMono) (fun k _ => rfl) h1
  · have hQ' : Pack₀ x N (Move.move (-a + ·) Q) := by
      have := Move.pack_move (φ := (-a + ·)) (y := x) (add_right_strictMono)
        (fun k _ => neg_add_cancel_left a (x k)) hQ
      simp only [neg_add_cancel_left] at this
      exact this
    have e : Move.move (a + ·) (Move.move (-a + ·) Q) = Q := by
      simp [Move.move, Function.comp_def]
    have := h3 _ hQ' (by rwa [Move.counts_move])
    rw [← cost_shift, ← cost_shift, e] at this
    exact this

/-- The points of `Ξ` in a stretch, seen from its left end. -/
def seen (Ξ : Set ℝ) (a L : ℝ) : Set ℝ := (· - a) '' (Ξ ∩ Ioc a (a + L))

theorem mem_seen {y : ℝ} : y ∈ seen Ξ a L ↔ a + y ∈ Ξ ∧ y ∈ Ioc 0 L := by
  constructor
  · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨by simpa using h1, by simpa using h2, by simpa [add_comm] using h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a + y, ⟨h1, by linarith, by linarith⟩, by simp⟩

theorem between_shift (h1 : σ ∈ seen Ξ a L) (h2 : σ' ∈ seen Ξ a L)
    (h : Between (fun y => S (a + y)) (seen Ξ a L) σ σ' cs) :
    Between S Ξ (a + σ) (a + σ') cs := by
  obtain ⟨N, x, hN, hx, hb⟩ := h
  refine ⟨N, fun k => a + x k, hN, ⟨fun i hi j hj hij => ?_, ?_, ?_, ?_⟩, onlyBest_shift hb⟩
  · exact add_lt_add_right (hx.strict hi hj hij) a
  · rw [← image_image (a + ·) x, hx.image]
    ext y
    constructor
    · rintro ⟨y, ⟨h3, h4⟩, rfl⟩
      exact ⟨(mem_seen.1 h3).1, by simpa using h4.1, by simpa using h4.2⟩
    · rintro ⟨h3, h4, h5⟩
      have k1 := (mem_seen.1 h1).2
      have k2 := (mem_seen.1 h2).2
      exact ⟨y - a, ⟨mem_seen.2 ⟨by simpa using h3, by linarith [k1.1], by linarith [k2.2]⟩,
        by linarith, by linarith⟩, by simp⟩
  · simp [hx.first]
  · simp [hx.last]

end TameBins.Profile.Lln
