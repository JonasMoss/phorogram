module

public import TameBins.ProfileLlnTail
public import TameBins.ProfileLlnProb
import Mathlib.Tactic

/-!
# The law of large numbers: isolated points near the ends of a stretch

A stretch of length `L = q * q * W` consists of windows of length `W = 2 H + 2 G + 1`. Among `K`
windows near an end there is one with a local site in the middle, off a rare event.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open Greedy (gapLaw points time)
open TameBins.Sparse (num)

variable {Ξ : Set ℝ} {G H K W q s L t a : ℕ} {κ lam : ℝ}

/-- The probability that one window has no local site in the middle is at most this number. -/
def miss (G : ℕ) : ℝ := 1 - Real.exp (-1) ^ (2 * G + 1) / 2

theorem miss_mem (G : ℕ) : 0 ≤ miss G ∧ miss G < 1 := by
  have h1 : Real.exp (-1) ^ (2 * G + 1) ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by norm_num))
  have h2 := pow_pos (Real.exp_pos (-1)) (2 * G + 1)
  constructor <;> rw [miss] <;> linarith

/-- The window number `t` has a local site in the middle. -/
def Hit (G H W : ℕ) (Ξ : Set ℝ) (t : ℕ) : Prop := Site G H H (seen Ξ (t * W) W) H

theorem zone_fail {W m L : ℕ} (hW : W = 2 * H + 2 * G + 1) (hm : m * W ≤ L) (F : Finset ℕ)
    (hF : ∀ t ∈ F, t < m) :
    gapLaw {w | ∀ t ∈ F, ¬Hit G H W (part L w) t} ≤ ENNReal.ofReal (miss G ^ F.card) := by
  let B : Set (Set ℝ) := {x | ¬Site G H H x H}
  have hW0 : (0 : ℝ) < W := by rw [hW]; positivity
  have h1 := stretch_goal W hW0 m fun x => ∀ t (h : t ∈ F), x ⟨t, hF t h⟩ ∈ B
  have e : {w | ∀ t ∈ F, ¬Hit G H W (part L w) t} = {w | ∀ t (h : t ∈ F),
      ((· - ((⟨t, hF t h⟩ : Fin m) : ℕ) * (W : ℝ)) '' (points w ∩
        Ioc (((⟨t, hF t h⟩ : Fin m) : ℕ) * (W : ℝ)) ((((⟨t, hF t h⟩ : Fin m) : ℕ) + 1) * W))) ∈ B} := by
    ext w
    refine forall₂_congr fun t ht => ?_
    have e1 : seen (part L w) (t * W) W =
        (· - (t : ℝ) * W) '' (points w ∩ Ioc (t * W : ℝ) ((t + 1) * W)) := by
      rw [seen, part, inter_assoc]
      congr 2
      rw [show ((t : ℝ) + 1) * W = t * W + W by ring]
      refine inter_eq_right.2 fun x hx => ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ?_⟩
      have : (t + 1) * W ≤ L := (Nat.mul_le_mul_right _ (hF t ht)).trans hm
      have : (((t + 1) * W : ℕ) : ℝ) ≤ L := by exact_mod_cast this
      push_cast at this
      linarith
    change ¬Site G H H (seen (part L w) (t * W) W) H ↔ _
    rw [e1]; rfl
  rw [e]
  refine h1.trans ?_
  let T (i : Fin m) : Set (ℕ → ℝ) := if (i : ℕ) ∈ F then {w | part W w ∈ B} else univ
  have hT : {v : Fin m → ℕ → ℝ | ∀ t (h : t ∈ F), points (v ⟨t, hF t h⟩) ∩ Ioc 0 (W : ℝ) ∈ B} ⊆
      Set.pi univ T := by
    intro v hv i _
    simp only [T]
    split_ifs with hi
    · exact hv i hi
    · trivial
  refine (measure_mono hT).trans ?_
  rw [Measure.pi_pi]
  have hb : ∀ i : Fin m, gapLaw (T i) ≤ if (i : ℕ) ∈ F then ENNReal.ofReal (miss G) else 1 := by
    intro i
    simp only [T]
    split_ifs with hi
    · have := site_fail G H
      rw [← hW] at this
      exact this
    · exact prob_le_one
  refine (Finset.prod_le_prod fun i _ => hb i).trans ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    ENNReal.ofReal_pow (miss_mem G).1]
  refine le_of_eq ?_
  congr 1
  refine Finset.card_bij (fun i _ => (i : ℕ)) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i _ j _ h => Fin.ext h) fun t ht => ⟨⟨t, hF t ht⟩, by simp [ht], rfl⟩

theorem seen_seen {b L' : ℕ} (h : b + L' ≤ L) :
    seen (seen Ξ a L) (b : ℝ) L' = seen Ξ ((a + b : ℕ) : ℝ) L' := by
  have h' : (b : ℝ) + L' ≤ L := by exact_mod_cast h
  have hb := b.cast_nonneg (α := ℝ)
  ext y
  rw [mem_seen, mem_seen, mem_seen]
  push_cast
  rw [add_assoc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩, h.2⟩⟩

/-- A window with a site in the middle, and guards from the distance `H` on, give a local site of
the stretch. -/
theorem window_loc (hW : W = 2 * H + 2 * G + 1) (h1 : s ≤ t * W + H)
    (h2 : t * W + H + 2 * G + 1 + s ≤ L) (h3 : (t + 1) * W ≤ L) (h : Hit G H W (seen Ξ a L) t)
    (hg : GuardsAt Ξ G H (a + (t * W + H))) : Loc G s L (seen Ξ a L) (t * W + H) := by
  have h3' : t * W + W ≤ L := by linarith
  rw [Hit, show (t : ℝ) * W = ((t * W : ℕ) : ℝ) by push_cast; ring, seen_seen h3'] at h
  set u := t * W with hu
  have hc : (u : ℝ) + W ≤ L := by exact_mod_cast h3'
  have hW' : (W : ℝ) = 2 * H + 2 * G + 1 := by rw [hW]; push_cast; ring
  have hu0 := u.cast_nonneg (α := ℝ)
  have hH0 := H.cast_nonneg (α := ℝ)
  have hG0 := G.cast_nonneg (α := ℝ)
  -- the same interval, in the window and in the stretch
  have key : ∀ c d c' d' : ℝ, 0 ≤ c → d ≤ W → u + c = c' → u + d = d' →
      num (seen Ξ a L) (Ioc c' d') = num (seen Ξ ((a + u : ℕ) : ℝ) W) (Ioc c d) := by
    rintro c d _ _ hc' hd rfl rfl
    rw [num_seen (c' := a + u + c) (d' := a + u + d) (by linarith) (by linarith) (by ring) (by ring),
      num_seen (c' := a + u + c) (d' := a + u + d) hc' hd (by push_cast; ring) (by push_cast; ring)]
  refine ⟨h1, h2, ?_, ?_, ?_, fun m hm => ?_, fun m hm => ?_⟩
  · exact (key _ _ _ _ hH0 (by linarith) (by push_cast; ring) (by push_cast; ring)).trans h.before
  · exact (key _ _ _ _ (by positivity) (by linarith) (by push_cast; ring) (by push_cast; ring)).trans h.one
  · exact (key _ _ _ _ (by positivity) (by linarith) (by push_cast; ring) (by push_cast; ring)).trans h.after
  · rcases lt_or_ge m H with hm' | hm'
    · have hm1 : (m : ℝ) + 1 ≤ H := by exact_mod_cast hm'
      have := h.left m hm'
      rwa [← key _ _ _ _ (by linarith) (by linarith) (show _ = ((u + H : ℕ) : ℝ) - m - 1 by
        push_cast; ring) (show _ = ((u + H : ℕ) : ℝ) by push_cast; ring)] at this
    · have hm1 : (m : ℝ) + 1 ≤ ((u + H : ℕ) : ℝ) := by exact_mod_cast hm
      have := (hg m hm').1
      rwa [num_seen (c' := ((a + (u + H) : ℕ) : ℝ) - m - 1) (d' := ((a + (u + H) : ℕ) : ℝ))
        (by linarith) (by push_cast; linarith) (by push_cast; ring) (by push_cast; ring)]
  · have hm0 := m.cast_nonneg (α := ℝ)
    rcases lt_or_ge m H with hm' | hm'
    · have hm1 : (m : ℝ) + 1 ≤ H := by exact_mod_cast hm'
      have := h.right m hm'
      rwa [← key _ _ _ _ (by positivity) (by linarith)
        (show _ = ((u + H : ℕ) : ℝ) + 2 * G + 1 by push_cast; ring)
        (show _ = ((u + H : ℕ) : ℝ) + 2 * G + 1 + m + 1 by push_cast; ring)] at this
    · have hm1 : ((u + H : ℕ) : ℝ) + 2 * G + 1 + m + 1 ≤ L := by
        exact_mod_cast (by omega : u + H + 2 * G + 1 + m + 1 ≤ L)
      have := (hg m hm').2
      rwa [num_seen (c' := ((a + (u + H) : ℕ) : ℝ) + 2 * G + 1)
        (d' := ((a + (u + H) : ℕ) : ℝ) + 2 * G + 1 + m + 1)
        (by positivity) hm1 (by push_cast; ring) (by push_cast; ring)]

/-! ### The bad stretches -/

/-- The sizes of windows and stretches. -/
structure Shape' (G H K W q : ℕ) : Prop where
  window : W = 2 * H + 2 * G + 1
  room : K + 2 ≤ q

/-- The numbers of the windows near the two ends. -/
def nearLeft (K q : ℕ) : Finset ℕ := Finset.Ico q (q + K)
def nearRight (K q : ℕ) : Finset ℕ := Finset.Ico (q * q - q - K) (q * q - q)

/-- The best list is not stable, or there is no site near one of the ends. -/
def BadRow (G H K W q : ℕ) (κ lam : ℝ) (Ξ : Set ℝ) : Prop :=
  ¬Fine κ (q * q * W : ℕ) lam Ξ ∨ (∀ t ∈ nearLeft K q, ¬Hit G H W Ξ t) ∨
    ∀ t ∈ nearRight K q, ¬Hit G H W Ξ t

theorem Shape'.sizes (h : Shape' G H K W q) : q + K ≤ q * q - q - K ∧ q + K ≤ q * q ∧
    q * q - q - K + K = q * q - q ∧ q * q - q + q = q * q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h.room
  have : (K + 2 + r) * (K + 2 + r) = K * K + 4 * K + 4 + 2 * (K * r) + 4 * r + r * r := by ring
  have h1 := Nat.zero_le (K * K)
  have h2 := Nat.zero_le (K * r)
  have h3 := Nat.zero_le (r * r)
  omega

theorem badRow_fail (h : Shape' G H K W q) {η₁ η₂ : ℝ} (h0 : 0 ≤ η₁)
    (h1 : gapLaw {w | ¬Fine κ (q * q * W : ℕ) lam (part (q * q * W) w)} ≤ ENNReal.ofReal η₁)
    (h2 : miss G ^ K ≤ η₂) :
    gapLaw {w | BadRow G H K W q κ lam (part (q * q * W) w)} ≤ ENNReal.ofReal (η₁ + 2 * η₂) := by
  have hη : 0 ≤ η₂ := (pow_nonneg (miss_mem G).1 K).trans h2
  obtain ⟨s1, s2, s3, s4⟩ := h.sizes
  have z1 := zone_fail (G := G) (H := H) h.window (le_refl (q * q * W)) (nearLeft K q)
    fun t ht => by have := (Finset.mem_Ico.1 ht).2; omega
  have z2 := zone_fail (G := G) (H := H) h.window (le_refl (q * q * W)) (nearRight K q)
    fun t ht => by have := (Finset.mem_Ico.1 ht).2; omega
  have c1 : (nearLeft K q).card = K := by simp [nearLeft]
  have c2 : (nearRight K q).card = K := by simp only [nearRight, Nat.card_Ico]; omega
  rw [c1] at z1
  rw [c2] at z2
  have h3 := ENNReal.ofReal_le_ofReal h2
  refine (measure_union_le _ _).trans ((add_le_add h1 ((measure_union_le _ _).trans
    (add_le_add (z1.trans h3) (z2.trans h3)))).trans_eq ?_)
  rw [← ENNReal.ofReal_add hη hη, ← ENNReal.ofReal_add h0 (by positivity)]
  congr 1; ring

/-- A stretch that is not bad has local sites near both ends. -/
theorem near_locs (h : Shape' G H K W q) (hb : ¬BadRow G H K W q κ lam (seen Ξ a (q * q * W : ℕ)))
    (hg : ∀ t ∈ nearLeft K q ∪ nearRight K q, GuardsAt Ξ G H (a + (t * W + H))) :
    Fine κ (q * q * W : ℕ) lam (seen Ξ a (q * q * W : ℕ)) ∧ ∃ b b' : ℕ,
      Loc G (q * W) (q * q * W) (seen Ξ a (q * q * W : ℕ)) b ∧
      Loc G (q * W) (q * q * W) (seen Ξ a (q * q * W : ℕ)) b' ∧ b + 2 * G + 1 ≤ b' ∧
      b + 2 * G + 1 ≤ (q + K) * W ∧ q * q * W ≤ b' + (q + K) * W := by
  unfold BadRow at hb
  push Not at hb
  obtain ⟨h1, ⟨t, ht, h2⟩, t', ht', h3⟩ := hb
  obtain ⟨s1, s2, s3, s4⟩ := h.sizes
  have t1 := Finset.mem_Ico.1 ht
  have t2 := Finset.mem_Ico.1 ht'
  have hW := h.window
  have m1 : (t + 1) * W ≤ (q + K) * W := Nat.mul_le_mul_right W (by omega)
  have m2 : (q + K) * W ≤ t' * W := Nat.mul_le_mul_right W (by omega)
  have m3 : (t' + 1 + q) * W ≤ q * q * W := Nat.mul_le_mul_right W (by omega)
  have m4 : q * W ≤ t * W := Nat.mul_le_mul_right W (by omega)
  have m5 : q * q * W ≤ (t' + (q + K)) * W := Nat.mul_le_mul_right W (by omega)
  have m6 : (t + 1 + q) * W ≤ q * q * W := Nat.mul_le_mul_right W (by omega)
  rw [add_mul, add_mul, one_mul] at m3 m6
  rw [add_mul, one_mul] at m1
  rw [add_mul t'] at m5
  refine ⟨h1, _, _, window_loc hW ?_ ?_ ?_ h2 (hg t (Finset.mem_union_left _ ht)),
    window_loc hW ?_ ?_ ?_ h3 (hg t' (Finset.mem_union_right _ ht')), ?_, ?_, ?_⟩ <;>
    (try rw [add_mul, one_mul]) <;> omega

end TameBins.Profile.Lln
