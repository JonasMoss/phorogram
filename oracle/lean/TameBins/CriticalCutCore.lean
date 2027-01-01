module

public import TameBins.CriticalCutScales
import Mathlib.Tactic

/-!
# Cuts at one place are cheap, for all kinds of arms

`Sides` lists what is needed of the density around `v`. `Lo` is the side on which the density falls,
`Hi` the other one. `cut_core` bounds the cost of all cuts at `v`. Lemma C and Lemma E of
`oracle/notes/contents-proof.md` are the two cases of `Sides`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Cut
open OracleCount OracleCount.LineCount

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {A C R t v κ q lam : ℝ} {Hi Lo : Set ℝ}

/-- The expected counts on the two sides of `v`. The scale is `t`, and `lam` is `n t f(v)`. -/
structure Sides (f : ℝ → ℝ) (n : ℕ) (v t lam C q : ℝ) (Hi Lo : Set ℝ) : Prop where
  mid : ∀ a ∈ Hi, ∀ b ∈ Lo, Mid a v b
  low : ∀ b ∈ Lo, pop f n v b ≤ lam / t * |b - v|
  far : ∀ b ∈ Lo, t ≤ |b - v| → pop f n v b ≤ C * lam * √(|b - v| / t)
  near : ∀ a ∈ Hi, |a - v| ≤ t / 2 → pop f n v a ≤ 3 * lam / t * |a - v|
  high : ∀ a ∈ Hi, t / 2 < |a - v| → lam / 2 ≤ pop f n v a ∧
    (1.38 * (lam / t) * |a - v| ≤ pop f n v a ∨ q ≤ pop f n v a ∧ ∀ b ∈ Lo, pop f n v b ≤ q)

/-- The deterministic part. -/
theorem cut_det (h : Sides f n v t (R ^ 6) C q Hi Lo) (ht : 0 < t) (hq : 0 < q) (hκ : 0 < κ)
    (hR : 1 ≤ R)
    (g1 : ∀ s, |s - v| ≤ t → pop f n v s ≤ 3 * R ^ 6 / t * |s - v| →
      dev f X v s ^ 2 ≤ κ * R ^ 8 / t * |s - v|)
    (g2 : ∀ s ∈ {b ∈ Lo | t ≤ |b - v|}, dev f X v s ^ 2 ≤ κ * R ^ 8 / t * |s - v|)
    (g3 : ∀ s, R ^ 6 / 2 ≤ pop f n v s → dev f X v s ^ 2 ≤ 1 / 36 * pop f n v s ^ 2)
    (g4 : ∀ s, q ≤ pop f n v s → dev f X v s ^ 2 ≤ κ * R ^ 2 / q * pop f n v s ^ 2)
    {a b : ℝ} (ha : a ∈ Hi) (hb : b ∈ Lo) :
    val f X v a + val f X v b - val f X a b ≤ 6 * (κ * R ^ 8 / t) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hm := h.mid a ha b hb
  obtain ⟨h1, h2⟩ := hm.pos
  refine (split_le hm f X).trans ?_
  have low := h.low b hb
  have p2 : 0 ≤ pop f n v b := pop_nonneg
  have p1 : 0 ≤ pop f n v a := pop_nonneg
  have eb : dev f X v b ^ 2 ≤ κ * R ^ 8 / t * |b - v| := by
    rcases le_total |b - v| t with h3 | h3
    · refine g1 b h3 (low.trans ?_)
      gcongr; linarith [pow_pos hR0 6]
    · exact g2 b ⟨hb, h3⟩
  have ea : |a - v| ≤ t / 2 → dev f X v a ^ 2 ≤ κ * R ^ 8 / t * |a - v| := fun h3 =>
    g1 a (by linarith) (h.near a ha h3)
  have ea' : t / 2 < |a - v| → dev f X v a ^ 2 ≤ 1 / 36 * pop f n v a ^ 2 := fun h3 =>
    g3 a (h.high a ha h3).1
  have alt : t / 2 < |a - v| → 1.38 * (R ^ 6 / t) * |a - v| ≤ pop f n v a ∨
      dev f X v a ^ 2 ≤ κ * R ^ 2 / q * pop f n v a ^ 2 ∧ pop f n v b ≤ q := fun h3 =>
    (h.high a ha h3).2.imp id fun h4 => ⟨g4 a h4.1, h4.2 b hb⟩
  clear g1 g2 g3 g4 h hm
  generalize |a - v| = x at *
  generalize |b - v| = y at *
  generalize dev f X v a = d at *
  generalize dev f X v b = e at *
  generalize pop f n v a = P at *
  generalize pop f n v b = Q at *
  set E := κ * R ^ 8 / t
  have hE : 0 < E := by positivity
  set m := x * y / (x + y)
  have hm0 : 0 < m := by positivity
  have hmx : m ≤ x := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hmy : m ≤ y := by rw [div_le_iff₀ (by positivity)]; nlinarith
  -- the error of the low side
  have hey : m * (e / y) ^ 2 ≤ E := by
    calc m * (e / y) ^ 2 ≤ y * (e / y) ^ 2 := by gcongr
      _ = e ^ 2 / y := by field_simp
      _ ≤ E := by rwa [div_le_iff₀ h2]
  rcases le_or_gt x (t / 2) with h3 | h3
  · have hdx : m * (d / x) ^ 2 ≤ E := by
      calc m * (d / x) ^ 2 ≤ x * (d / x) ^ 2 := by gcongr
        _ = d ^ 2 / x := by field_simp
        _ ≤ E := by rw [div_le_iff₀ h1]; exact ea h3
    nlinarith [mul_nonneg hm0.le (sq_nonneg (P / x - Q / y))]
  have hdx : (d / x) ^ 2 ≤ 1 / 36 * (P / x) ^ 2 := by
    rw [div_pow, div_pow, mul_div_assoc']
    gcongr; exact ea' h3
  have hQ : Q / y ≤ R ^ 6 / t := by rwa [div_le_iff₀ h2]
  have hQ0 : 0 ≤ Q / y := by positivity
  have hP0 : 0 ≤ P / x := by positivity
  rcases le_or_gt (1.38 * (Q / y)) (P / x) with h4 | h4
  · have h5 : 2 * (d / x) ^ 2 ≤ (P / x - Q / y) ^ 2 := by
      have h6 : 0.27 * (P / x) ≤ P / x - Q / y := by linarith
      have h7 : (0.27 * (P / x)) ^ 2 ≤ (P / x - Q / y) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
      nlinarith [sq_nonneg (P / x)]
    nlinarith [mul_le_mul_of_nonneg_left h5 hm0.le]
  rcases alt h3 with h5 | ⟨h5, h6⟩
  · have : 1.38 * (R ^ 6 / t) ≤ P / x := by rwa [le_div_iff₀ h1]
    linarith
  have h7 : (d / x) ^ 2 ≤ κ * R ^ 2 / q * (P / x) ^ 2 := by
    rw [div_pow, div_pow, mul_div_assoc']
    gcongr
  have h8 : m * (d / x) ^ 2 ≤ 1.9044 * E := by
    calc m * (d / x) ^ 2 ≤ y * (κ * R ^ 2 / q * (1.38 * (Q / y)) ^ 2) := by gcongr; exact h7.trans (by gcongr)
      _ = 1.9044 * (κ * R ^ 2) * (Q / q) * (Q / y) := by field_simp; ring
      _ ≤ 1.9044 * (κ * R ^ 2) * 1 * (R ^ 6 / t) := by
        gcongr; rwa [div_le_one hq]
      _ = 1.9044 * E := by simp only [E]; ring
  nlinarith [mul_nonneg hm0.le (sq_nonneg (P / x - Q / y))]

/-- **All cuts at `v` are cheap.** -/
theorem cut_core (hA : MaxIneq A) (hf : Density f) (h : Sides f n v t (R ^ 6) C q Hi Lo)
    (ht : 0 < t) (hq : 0 < q) (hC : 0 < C) (hκ : 0 < κ) (hR : 1 ≤ R) (h1 : 12 ≤ R ^ 2)
    (h2 : 9 ≤ κ * R ^ 4) :
    Rare f n ((28 * A / κ + 4 * A * C / κ + 300 * A) / R) fun X => ∀ a ∈ Hi, ∀ b ∈ Lo,
      val f X v a + val f X v b - val f X a b ≤ 6 * (κ * R ^ 8 / t) := by
  have hA0 := hA.1
  have hR0 : 0 < R := one_pos.trans_le hR
  have e1 := dev_short (n := n) hA hf (B := 3) (by norm_num) hκ ht hR (by linarith) (by linarith) v
  have e2 := dev_long (n := n) (v := v) (S := {b ∈ Lo | t ≤ |b - v|}) hA hf (G := C * R ^ 6)
    (c := κ * R ^ 8 / t) (by positivity) (by positivity) ht fun s hs => ⟨hs.2, h.far s hs.1 hs.2⟩
  have e3 := dev_rel (n := n) (v := v) hA hf (q := R ^ 6 / 2) (η := 1 / 36) (by positivity)
    (by norm_num)
  have e4 := dev_rel (n := n) (v := v) hA hf (q := q) (η := κ * R ^ 2 / q) hq (by positivity)
  refine (((e1.and e2 (by positivity) (by positivity)).and e3 (by positivity)
    (by positivity)).and e4 (by positivity) (by positivity)).mono ?_
    fun X hX a ha b hb => cut_det h ht hq hκ hR hX.1.1.1 hX.1.1.2 hX.1.2 hX.2 ha hb
  have i2 : (R ^ 2)⁻¹ ≤ R⁻¹ := by gcongr; exact le_self_pow₀ hR two_ne_zero
  have i6 : (R ^ 6)⁻¹ ≤ R⁻¹ := by gcongr; exact le_self_pow₀ hR (by norm_num)
  calc _ = (24 * A / κ + 12 * A) * R⁻¹ + 4 * A * C / κ * (R ^ 2)⁻¹ + 288 * A * (R ^ 6)⁻¹ +
        4 * A / κ * (R ^ 2)⁻¹ := by field_simp; ring
    _ ≤ (24 * A / κ + 12 * A) * R⁻¹ + 4 * A * C / κ * R⁻¹ + 288 * A * R⁻¹ + 4 * A / κ * R⁻¹ := by
        gcongr
    _ = _ := by field_simp; ring

end TameBins.Profile.Tails.Cut
