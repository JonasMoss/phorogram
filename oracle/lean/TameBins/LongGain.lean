module

public import TameBins.LongInterface
public import TameBins.GapInside
public import TameBins.CriticalCrossCut
import Mathlib.Tactic

/-!
# No long bins: the gain of three cuts

If the count errors at two places in the stretch are not large (`Calm`), three knots in the stretch
make each histogram without a knot there better by `room` (`Calm.short`). The errors may grow with the
expected count, and no lengths are used: a bin of length `h` with the mean `F` of `f` gains at least
a multiple of `|E| ((s|E|)² + (F - φ)₊²)`, and this is at least a multiple of `(s²|E|³/φ) F h`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Long
open FreeCuts (Knot below upto loss binLoss)
open FreeCuts.Notch (chain_iff)
open Gap (err at' bin_err sq_div split_gap)
open Profile.Tails.Cut (dev pop dist dist_mono)
open Rigid (IsSeg)

/-! ## Numbers -/

/-- The noise of one piece of length `h`, with the error `w` and the expected count `m`. -/
theorem noise {e M a h m w : ℝ} (he : 0 < e) (ha : 0 < a) (haM : a ≤ M) (hh : e ≤ h)
    (hw : w ^ 2 ≤ e * a ^ 2 / (48 * M) * max (2 * M * e) m) :
    w ^ 2 / h ≤ e / 24 * (a ^ 2 + max 0 (m / h - M) ^ 2) := by
  have hM : 0 < M := ha.trans_le haM
  have h0 : 0 < h := he.trans_le hh
  have hk : 0 < e * a ^ 2 / (48 * M) := by positivity
  have e1 : e * a ^ 2 / (48 * M) * (2 * M * h) = e / 24 * a ^ 2 * h := by field_simp; norm_num
  rw [div_le_iff₀ h0]
  refine hw.trans ?_
  have h2 : 0 ≤ max 0 (m / h - M) ^ 2 := sq_nonneg _
  rcases le_total m (2 * M * h) with h3 | h3
  · calc _ ≤ e * a ^ 2 / (48 * M) * (2 * M * h) := by gcongr; exact max_le (by gcongr) h3
      _ = e / 24 * a ^ 2 * h := e1
      _ ≤ _ := by gcongr; linarith
  · set F := m / h
    have hF : m = F * h := by simp only [F]; field_simp
    have h4 : 2 * M ≤ F := by rwa [le_div_iff₀ h0]
    have h5 : max (2 * M * e) m = m := max_eq_right ((by gcongr : 2 * M * e ≤ 2 * M * h).trans h3)
    have h6 : F / 2 ≤ max 0 (F - M) := le_max_of_le_right (by linarith)
    have h7 : (F / 2) ^ 2 ≤ max 0 (F - M) ^ 2 := pow_le_pow_left₀ (by linarith) h6 2
    have h8 : e * a ^ 2 / (48 * M) ≤ e * M / 48 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha.le haM 2
      nlinarith
    rw [h5, hF, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    have h9 : 0 ≤ e * F := mul_nonneg he.le (by linarith)
    calc e * a ^ 2 / (48 * M) * F ≤ e * M / 48 * F := by gcongr; linarith
      _ ≤ e / 24 * (F / 2) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h4 h9]
      _ ≤ _ := by gcongr; nlinarith

/-- The gain from an outer piece and an inner one. -/
theorem outer {e M h m m' : ℝ} (he : 0 < e) (hh : e ≤ h) (hm : m' ≤ M * e) :
    e / 2 * max 0 (m / h - M) ^ 2 ≤ m ^ 2 / h + m' ^ 2 / e - (m + m') ^ 2 / (h + e) := by
  have h0 : 0 < h := he.trans_le hh
  have e1 : m ^ 2 / h + m' ^ 2 / e - (m + m') ^ 2 / (h + e) =
      h * e / (h + e) * (m / h - m' / e) ^ 2 := by field_simp; ring
  rw [e1]
  have h1 : e / 2 ≤ h * e / (h + e) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have h2 : m' / e ≤ M := by rwa [div_le_iff₀ he]
  refine mul_le_mul h1 ?_ (sq_nonneg _) (by positivity)
  rcases le_total (m / h - M) 0 with h3 | h3
  · rw [max_eq_left h3]; simpa using sq_nonneg (m / h - m' / e)
  · rw [max_eq_right h3]; exact pow_le_pow_left₀ h3 (by linarith) 2

/-- **The gain**: four pieces, the two inner ones with the length `e`. -/
theorem gain_four {e M a h₁ h₄ m₁ m₂ m₃ m₄ w₁ w₂ w₃ w₄ : ℝ} (he : 0 < e) (ha : 0 < a) (haM : a ≤ M)
    (h1 : e ≤ h₁) (h4 : e ≤ h₄) (hm2 : m₂ ≤ M * e) (hm3 : m₃ ≤ M * e) (hd : a * e ≤ |m₂ - m₃|)
    (k1 : w₁ ^ 2 ≤ e * a ^ 2 / (48 * M) * max (2 * M * e) m₁)
    (k2 : w₂ ^ 2 ≤ e * a ^ 2 / (48 * M) * max (2 * M * e) m₂)
    (k3 : w₃ ^ 2 ≤ e * a ^ 2 / (48 * M) * max (2 * M * e) m₃)
    (k4 : w₄ ^ 2 ≤ e * a ^ 2 / (48 * M) * max (2 * M * e) m₄) :
    (w₁ ^ 2 / h₁ - m₁ ^ 2 / h₁) + (w₂ ^ 2 / e - m₂ ^ 2 / e) + (w₃ ^ 2 / e - m₃ ^ 2 / e) +
      (w₄ ^ 2 / h₄ - m₄ ^ 2 / h₄) + (m₁ + m₂ + m₃ + m₄) ^ 2 / (h₁ + e + e + h₄) ≤
      -(e * a ^ 2 / 4) := by
  have i1 := noise he ha haM h1 k1
  have i2 := noise he ha haM le_rfl k2
  have i3 := noise he ha haM le_rfl k3
  have i4 := noise he ha haM h4 k4
  have z {m : ℝ} (hm : m ≤ M * e) : max 0 (m / e - M) = 0 :=
    max_eq_left (by rw [sub_nonpos, div_le_iff₀ he]; exact hm)
  rw [z hm2] at i2
  rw [z hm3] at i3
  have h1' : 0 < h₁ := he.trans_le h1
  have h4' : 0 < h₄ := he.trans_le h4
  have o1 := outer (m := m₁) he h1 hm2
  have o4 := outer (m := m₄) he h4 hm3
  have s1 := sq_div (m₁ + m₂) m₃ (add_pos h1' he) he
  have s2 := sq_div (m₁ + m₂ + m₃) m₄ (add_pos (add_pos h1' he) he) h4'
  have s3 := sq_div (m₁ + m₂) (m₄ + m₃) (add_pos h1' he) (add_pos h4' he)
  have s4 := sq_div m₁ (m₂ + m₃) h1' (add_pos he he)
  have s6 := sq_div m₁ m₂ h1' he
  have s5 := sq_div (m₁ + (m₂ + m₃)) m₄ (add_pos h1' (add_pos he he)) h4'
  rw [show m₁ + m₂ + (m₄ + m₃) = m₁ + m₂ + m₃ + m₄ by ring,
    show h₁ + e + (h₄ + e) = h₁ + e + e + h₄ by ring] at s3
  rw [show m₁ + (m₂ + m₃) + m₄ = m₁ + m₂ + m₃ + m₄ by ring,
    show h₁ + (e + e) + h₄ = h₁ + e + e + h₄ by ring] at s5
  have t1 : e / 2 * a ^ 2 ≤ m₂ ^ 2 / e + m₃ ^ 2 / e - (m₂ + m₃) ^ 2 / (e + e) := by
    have e1 : m₂ ^ 2 / e + m₃ ^ 2 / e - (m₂ + m₃) ^ 2 / (e + e) = |m₂ - m₃| ^ 2 / (2 * e) := by
      rw [sq_abs]; field_simp; ring
    rw [e1, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hd 2
    nlinarith
  set A := max 0 (m₁ / h₁ - M) ^ 2
  set B := max 0 (m₄ / h₄ - M) ^ 2
  set T := (m₁ + m₂ + m₃ + m₄) ^ 2 / (h₁ + e + e + h₄)
  set G := m₁ ^ 2 / h₁ + m₂ ^ 2 / e + m₃ ^ 2 / e + m₄ ^ 2 / h₄ - T
  have g1 : e / 2 * a ^ 2 ≤ G := by linarith
  have g2 : e / 2 * A ≤ G := by linarith
  have g3 : e / 2 * B ≤ G := by linarith
  have : e / 24 * (4 * a ^ 2 + A + B) + e * a ^ 2 / 4 ≤ G := by linarith
  linarith

/-! ## The errors of the counts -/

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {α β φ s κ v₀ v : ℝ} {z : Knot} {D : Set ℝ}

/-- The error of the count is not large at all distances from `v`. -/
def CalmAt (f : ℝ → ℝ) (X : Fin n → ℝ) (κ v₀ v : ℝ) : Prop :=
  ∀ t, dev f X v t ^ 2 ≤ κ * max v₀ (pop f n v t)

theorem dist_sub (hf : Density f) (x y : ℝ) : dist f y - dist f x = ∫ t in x..y, f t :=
  hf.cdf_diff x y

theorem continuous_dist (hf : Density f) : Continuous (dist f) := by
  have h := intervalIntegral.continuous_primitive (fun a b => hf.integrable.intervalIntegrable) 0
    (μ := volume) (f := f)
  have : dist f = fun x => dist f 0 + ∫ t in (0:ℝ)..x, f t := by
    ext x; rw [← dist_sub hf]; ring
  rw [this]; exact h.const_add _

/-- The same for knots with any count that is allowed. -/
theorem CalmAt.knot (h : CalmAt f X κ v₀ v) (hf : Density f)
    (hz : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) :
    ((z.2 - n * dist f z.1) - (below X v - n * dist f v)) ^ 2 ≤ κ * max v₀ (pop f n v z.1) := by
  have h1 := h z.1
  have hc := continuous_dist hf
  have h2 : (((upto X z.1 : ℕ) - n * dist f z.1) - (below X v - n * dist f v)) ^ 2 ≤
      κ * max v₀ (pop f n v z.1) := by
    have l1 : Tendsto (fun t => (((upto X z.1 : ℕ) - n * dist f t) - (below X v - n * dist f v)) ^ 2)
        (𝓝[>] z.1) (𝓝 ((((upto X z.1 : ℕ) - n * dist f z.1) - (below X v - n * dist f v)) ^ 2)) :=
      (Continuous.tendsto (by fun_prop) z.1).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun t => κ * max v₀ (pop f n v t)) (𝓝[>] z.1)
        (𝓝 (κ * max v₀ (pop f n v z.1))) := by
      unfold pop
      exact (Continuous.tendsto (by fun_prop) z.1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [FreeCuts.upto_right X z.1] with t ht
    have h3 := FreeCuts.below_le_upto X t
    have h4 : upto X z.1 = below X t := by omega
    rw [h4]; exact h t
  have a1 : (below X z.1 : ℝ) ≤ z.2 := by exact_mod_cast hz.1
  have a2 : (z.2 : ℝ) ≤ upto X z.1 := by exact_mod_cast hz.2
  unfold dev at h1
  rcases le_total 0 ((z.2 - n * dist f z.1) - (below X v - n * dist f v)) with h3 | h3
  · exact (pow_le_pow_left₀ h3 (by linarith) 2).trans h2
  · refine le_trans ?_ h1
    rw [← neg_sq]; nth_rw 2 [← neg_sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem mass_eq (hf : Density f) {x y : ℝ} (h : x ≤ y) :
    ∫ t in x..y, f t = |dist f y - dist f x| := by
  rw [abs_of_nonneg (sub_nonneg.2 (dist_mono f h)), dist_sub hf]

theorem CalmAt.right (h : CalmAt f X (n * κ) (n * v₀) v) (hf : Density f) (hn : 0 < n)
    (hz : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) (hv : v ≤ z.1) :
    err f n (at' X v) z ^ 2 ≤ κ * max v₀ (∫ t in v..z.1, f t) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := h.knot hf hz
  rw [pop, ← mass_eq hf hv, ← mul_max_of_nonneg _ _ hn'.le] at h1
  have e : (z.2 - n * dist f z.1) - (below X v - n * dist f v) = n * err f n (at' X v) z := by
    have h2 : (∫ x in (at' X v).1..z.1, f x) = dist f z.1 - dist f v := (dist_sub hf _ _).symm
    rw [err, h2, at']; field_simp; ring
  rw [e] at h1
  have : (n:ℝ) ^ 2 * err f n (at' X v) z ^ 2 ≤ n ^ 2 * (κ * max v₀ (∫ t in v..z.1, f t)) := by
    linarith
  exact le_of_mul_le_mul_left this (by positivity)

theorem CalmAt.left (h : CalmAt f X (n * κ) (n * v₀) v) (hf : Density f) (hn : 0 < n)
    (hz : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) (hv : z.1 ≤ v) :
    err f n z (at' X v) ^ 2 ≤ κ * max v₀ (∫ t in z.1..v, f t) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := h.knot hf hz
  rw [pop, abs_sub_comm, ← mass_eq hf hv, ← mul_max_of_nonneg _ _ hn'.le] at h1
  have e : (z.2 - n * dist f z.1) - (below X v - n * dist f v) = -(n * err f n z (at' X v)) := by
    have h2 : (∫ x in z.1..(at' X v).1, f x) = dist f v - dist f z.1 := (dist_sub hf _ _).symm
    rw [err, h2, at']; field_simp; ring
  rw [e] at h1
  have : (n:ℝ) ^ 2 * err f n z (at' X v) ^ 2 ≤ n ^ 2 * (κ * max v₀ (∫ t in z.1..v, f t)) := by
    linarith
  exact le_of_mul_le_mul_left this (by positivity)

end TameBins.Long
