module

public import RegularSecond.LineValues.Profile

/-! # The edges of a grid in the two lenses

In the variable $v=jNx-j^2$ the lenses are $θ(v)$ and $η(v-j^2)$. For every grid with 1/h near N the
sum of the squares over all edges is at most $T(w)$, $w=j^2(Nh-1)$, with equality if the origin is 0
and |w| ≤ 1/4. -/

open Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues

/-- Finitely many edges lie in a bounded set. -/
theorem edges_finite {h : ℝ} (hh : 0 < h) (a : ℝ) {F : ℝ → ℝ} {R : ℝ} (h0 : ∀ x, R < |x| → F x = 0) :
    (Function.support fun k : ℤ => F (a + k * h)).Finite := by
  refine (finite_Icc ⌈(-R - a) / h⌉ ⌊(R - a) / h⌋).subset fun k hk => ?_
  have : |a + k * h| ≤ R := by by_contra hc; exact hk (h0 _ (not_le.mp hc))
  obtain ⟨h1, h2⟩ := abs_le.mp this
  exact ⟨Int.ceil_le.mpr (by rw [div_le_iff₀ hh]; linarith),
    Int.le_floor.mpr (by rw [le_div_iff₀ hh]; linarith)⟩

theorem summable_edges {h : ℝ} (hh : 0 < h) (a : ℝ) {F : ℝ → ℝ} {R : ℝ}
    (h0 : ∀ x, R < |x| → F x = 0) : Summable fun k : ℤ => F (a + k * h) :=
  summable_of_hasFiniteSupport (edges_finite hh a h0)

/-- Neighbours that are never both nonzero. -/
theorem tsum_diff_sq {t : ℤ → ℝ} (ht : Summable fun k => t k ^ 2) (h0 : ∀ k, t k * t (k + 1) = 0) :
    ∑' k, (t (k + 1) - t k) ^ 2 = 2 * ∑' k, t k ^ 2 := by
  have h1 : Summable fun k => t (k + 1) ^ 2 := (Equiv.addRight (1:ℤ)).summable_iff.mpr ht
  have h2 : ∑' k, t (k + 1) ^ 2 = ∑' k, t k ^ 2 := (Equiv.addRight (1:ℤ)).tsum_eq fun k => t k ^ 2
  have h3 (k : ℤ) : (t (k + 1) - t k) ^ 2 = t (k + 1) ^ 2 + t k ^ 2 := by
    linear_combination -2 * h0 k
  simp_rw [h3]
  rw [h1.tsum_add ht, h2]; ring

/-- At most one nonzero term. -/
theorem exists_single {t : ℤ → ℝ} (h : ∀ k k', t k ≠ 0 → t k' ≠ 0 → k = k') :
    ∃ k₀, ∑' k, t k ^ 2 = t k₀ ^ 2 := by
  by_cases h0 : ∃ k, t k ≠ 0
  · obtain ⟨k₀, h1⟩ := h0
    refine ⟨k₀, tsum_eq_single k₀ fun k hk => ?_⟩
    have : t k = 0 := by by_contra hc; exact hk (h k k₀ hc h1)
    rw [this]; norm_num
  · push Not at h0
    exact ⟨0, by simp [h0]⟩

variable {j : ℕ} {C a h : ℝ} {N : ℕ} {θ θ₁ θ₂ η η₁ η₂ : ℝ → ℝ}

/-- The two lenses in one variable. -/
def two (θ η : ℝ → ℝ) (j : ℕ) (v : ℝ) : ℝ := θ v + η (v - j ^ 2)

/-- The position of an edge. -/
def pos (j N : ℕ) (x : ℝ) : ℝ := j * N * x - j ^ 2

/-- Everything assumed about the profiles. -/
structure Pair (C : ℝ) (j : ℕ) (θ θ₁ θ₂ η η₁ η₂ : ℝ → ℝ) : Prop where
  six : 6 ≤ j
  left : Prof C (sqA (1 / (j:ℝ) ^ 2)) θ θ₁ θ₂
  right : Prof C (sqB (1 / (j:ℝ) ^ 2)) η η₁ η₂

section
variable (H : Pair C j θ θ₁ θ₂ η η₁ η₂)
include H

theorem Pair.facts : (6:ℝ) ≤ j ∧ (36:ℝ) ≤ j ^ 2 ∧ 0 < 1 / (j:ℝ) ^ 2 ∧ 1 / (j:ℝ) ^ 2 ≤ 1 / 36 := by
  have h1 : (6:ℝ) ≤ j := by exact_mod_cast H.six
  have h2 : (36:ℝ) ≤ j ^ 2 := by nlinarith
  exact ⟨h1, h2, by positivity, one_div_le_one_div_of_le (by norm_num) h2⟩

theorem Pair.lt_left {v : ℝ} (h : θ v ≠ 0) : |v| < 1 := by
  by_contra hc; exact h (H.left.z _ (not_lt.mp hc))

theorem Pair.lt_right {v : ℝ} (h : η v ≠ 0) : |v| < 1 := by
  by_contra hc; exact h (H.right.z _ (not_lt.mp hc))

theorem Pair.two_ne {v : ℝ} (h : two θ η j v ≠ 0) : |v| < 1 ∨ |v - j ^ 2| < 1 := by
  by_contra hc
  push Not at hc
  exact h (by rw [two, H.left.z _ hc.1, H.right.z _ hc.2, add_zero])

theorem Pair.two_sq (v : ℝ) : two θ η j v ^ 2 = θ v ^ 2 + η (v - j ^ 2) ^ 2 := by
  have : θ v * η (v - j ^ 2) = 0 := by
    by_contra hc
    have h1 := abs_lt.mp (H.lt_left (left_ne_zero_of_mul hc))
    have h2 := abs_lt.mp (H.lt_right (right_ne_zero_of_mul hc))
    linarith [H.facts.2.1, h1.2, h2.1]
  rw [two]; linear_combination 2 * this

/-- Neighbouring edges are not both in a lens. -/
theorem Pair.neighbour (h1 : 10 / 11 ≤ N * h) (h2 : N * h ≤ 10 / 9) (a : ℝ) (k : ℤ) :
    two θ η j (pos j N (a + k * h)) * two θ η j (pos j N (a + (k + 1 : ℤ) * h)) = 0 := by
  obtain ⟨f1, f2, -, -⟩ := H.facts
  by_contra hc
  have k1 := H.two_ne (left_ne_zero_of_mul hc)
  have k2 := H.two_ne (right_ne_zero_of_mul hc)
  have e : pos j N (a + (k + 1 : ℤ) * h) = pos j N (a + k * h) + j * (N * h) := by
    simp only [pos]; push_cast; ring
  rw [e] at k2
  set v := pos j N (a + k * h)
  have g1 : 5 ≤ j * (N * h) := by nlinarith
  have g2 : j * (N * h) ≤ 10 / 9 * j := by nlinarith
  have g3 : 10 / 9 * (j:ℝ) + 2 < j ^ 2 := by nlinarith
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rw [abs_lt] at k1 k2 <;>
    linarith [k1.1, k1.2, k2.1, k2.2]

/-- **Every grid.** -/
theorem Pair.sum_le (h1 : 10 / 11 ≤ N * h) (hh : 0 < h) (hN : 0 < N) (a : ℝ) :
    ∑' k : ℤ, two θ η j (pos j N (a + k * h)) ^ 2 ≤ gap (1 / (j:ℝ) ^ 2) (j ^ 2 * (N * h - 1)) := by
  obtain ⟨f1, f2, f3, f4⟩ := H.facts
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hj : (0:ℝ) < j := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = N * h := ⟨_, rfl⟩
  rw [← hy] at h1 ⊢
  set w := (j:ℝ) ^ 2 * (y - 1) with hw
  let v : ℤ → ℝ := fun k => pos j N (a + k * h)
  have hv (k k' : ℤ) : v k' - v k = (k' - k) * (j * y) := by simp only [v, pos, hy]; ring
  have g1 : 5 ≤ j * y := by nlinarith
  have uniq {k k' : ℤ} (h3 : |v k' - v k| < 2) : k = k' := by
    by_contra hc
    have : (1:ℝ) ≤ |(k':ℝ) - k| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hc))
    rw [hv, abs_mul, abs_of_pos (by linarith : 0 < j * y)] at h3
    nlinarith
  obtain ⟨k₀, e0⟩ := exists_single (t := fun k => θ (v k)) fun k k' hk hk' => uniq (by
    have a1 := abs_lt.mp (H.lt_left hk); have a2 := abs_lt.mp (H.lt_left hk')
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
  obtain ⟨k₁, e1⟩ := exists_single (t := fun k => η (v k - j ^ 2)) fun k k' hk hk' => uniq (by
    have a1 := abs_lt.mp (H.lt_right hk); have a2 := abs_lt.mp (H.lt_right hk')
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
  have hp : (0:ℝ) < j * N := by positivity
  have s1 : Summable fun k => θ (v k) ^ 2 := by
    refine summable_edges hh a (F := fun x => θ (pos j N x) ^ 2) (R := (j ^ 2 + 1) / (j * N))
      fun x hx => ?_
    rw [H.left.z _ ?_]; · norm_num
    rw [div_lt_iff₀ hp] at hx
    have := abs_sub_abs_le_abs_sub (j * N * x) ((j:ℝ) ^ 2)
    rw [abs_mul, abs_of_pos hp, abs_of_pos (by positivity : (0:ℝ) < j ^ 2)] at this
    rw [pos]; linarith
  have s2 : Summable fun k => η (v k - j ^ 2) ^ 2 := by
    refine summable_edges hh a (F := fun x => η (pos j N x - j ^ 2) ^ 2)
      (R := (2 * j ^ 2 + 1) / (j * N)) fun x hx => ?_
    rw [H.right.z _ ?_]; · norm_num
    rw [div_lt_iff₀ hp] at hx
    have := abs_sub_abs_le_abs_sub (j * N * x) (2 * (j:ℝ) ^ 2)
    rw [abs_mul, abs_of_pos hp, abs_of_pos (by positivity : (0:ℝ) < 2 * j ^ 2)] at this
    rw [pos, show (j:ℝ) * N * x - j ^ 2 - j ^ 2 = j * N * x - 2 * j ^ 2 by ring]; linarith
  have e2 : ∑' k, two θ η j (v k) ^ 2 = θ (v k₀) ^ 2 + η (v k₁ - j ^ 2) ^ 2 := by
    simp_rw [H.two_sq]; rw [s1.tsum_add s2, e0, e1]
  have eg : gap (1 / (j:ℝ) ^ 2) w = w ^ 2 * (2 + y) + 16 * y := by
    rw [gap, hw]; field_simp; ring
  have lo : 14 ≤ gap (1 / (j:ℝ) ^ 2) w := by
    rw [eg]; nlinarith [mul_nonneg (sq_nonneg w) (by linarith : 0 ≤ 2 + y)]
  change ∑' k, two θ η j (v k) ^ 2 ≤ _
  rw [e2]
  by_cases c1 : θ (v k₀) = 0
  · rw [c1]
    by_cases c2 : η (v k₁ - j ^ 2) = 0
    · rw [c2]; linarith
    · have b := (H.lt_right c2).le
      have b2 := sqB_le f3.le f4 b
      linarith [H.right.le b b2.1, b2.2]
  · have b := (H.lt_left c1).le
    have b2 := sqA_le f3.le f4 b
    have b3 := H.left.le b b2.1
    by_cases c2 : η (v k₁ - j ^ 2) = 0
    · rw [c2]; linarith [b2.2]
    · have d := (H.lt_right c2).le
      have d2 := sqB_le f3.le f4 d
      have d3 := H.right.le d d2.1
      by_cases c3 : k₁ - k₀ = j
      · have : (v k₁ - j ^ 2) - v k₀ = w := by
          have h4 := hv k₀ k₁
          have h5 : (k₁:ℝ) - k₀ = j := by exact_mod_cast c3
          rw [h5] at h4; rw [hw]; linarith
        have := sq_add_le (u := v k₀) f3.le (by linarith) d
        rw [‹(v k₁ - j ^ 2) - v k₀ = w›] at this
        linarith
      · have h4 := hv k₀ k₁
        set q := (k₁:ℝ) - k₀
        have h5 : 1 ≤ |q - j| := by
          have := Int.one_le_abs (sub_ne_zero.mpr c3)
          have k : (1:ℝ) ≤ |((k₁ - k₀ - j : ℤ) : ℝ)| := by exact_mod_cast this
          push_cast at k; exact k
        have h6 : |j * (q * y - j)| ≤ 2 := by
          have : (j:ℝ) * (q * y - j) = (v k₁ - j ^ 2) - v k₀ := by linarith
          rw [this]; exact (abs_sub _ _).trans (by linarith)
        rw [abs_mul, abs_of_pos hj] at h6
        have h7 : |q * y - j| ≤ 1 / 3 := by nlinarith [abs_nonneg (q * y - j)]
        have h8 : 1 / 2 ≤ j * |y - 1| := by
          have e3 : (q - j) * y = (q * y - j) - j * (y - 1) := by ring
          have := abs_sub (q * y - j) (j * (y - 1))
          rw [← e3, abs_mul, abs_mul, abs_of_pos hj, abs_of_pos (by linarith : 0 < y)] at this
          nlinarith
        have h9 : 3 ≤ |w| := by
          rw [hw, abs_mul, abs_of_pos (by positivity)]
          calc (3:ℝ) ≤ j * (j * |y - 1|) := by nlinarith
            _ = _ := by ring
        have h10 : 9 ≤ w ^ 2 := by rw [← sq_abs]; nlinarith
        rw [eg]; nlinarith [b2.2, d2.2]

/-- **Origin 0.** -/
theorem Pair.sum_ge (hh : 0 < h) (hN : 0 < N) (hw : |(j:ℝ) ^ 2 * (N * h - 1)| ≤ 1 / 4) :
    gap (1 / (j:ℝ) ^ 2) (j ^ 2 * (N * h - 1)) ≤ ∑' k : ℤ, two θ η j (pos j N (0 + k * h)) ^ 2 := by
  obtain ⟨f1, f2, f3, f4⟩ := H.facts
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hj : (0:ℝ) < j := by linarith
  have hp : (0:ℝ) < j * N := by positivity
  set w := (j:ℝ) ^ 2 * (N * h - 1) with hwd
  have hs : Summable fun k : ℤ => two θ η j (pos j N (0 + k * h)) ^ 2 := by
    refine summable_edges hh 0 (F := fun x => two θ η j (pos j N x) ^ 2)
      (R := (2 * j ^ 2 + 1) / (j * N)) fun x hx => ?_
    rw [div_lt_iff₀ hp] at hx
    have : two θ η j (pos j N x) = 0 := by
      by_contra hc
      have h3 : |x| * (j * N) = |j * N * x| := by rw [abs_mul, abs_of_pos hp]; ring
      rw [h3] at hx
      rcases H.two_ne hc with h4 | h4 <;> rw [pos, abs_lt] at h4 <;>
        rcases lt_abs.mp hx with h5 | h5 <;> linarith [h4.1, h4.2]
    rw [this]; norm_num
  have hne : (j:ℤ) ≠ 2 * j := by have := H.six; omega
  have h1 := hs.sum_le_tsum {(j:ℤ), 2 * (j:ℤ)} fun _ _ => sq_nonneg _
  rw [Finset.sum_pair hne] at h1
  refine le_trans (le_of_eq ?_) h1
  have e1 : pos j N (0 + ((j:ℤ):ℝ) * h) = w := by rw [pos, hwd]; push_cast; ring
  have e2 : pos j N (0 + ((2 * (j:ℤ) : ℤ):ℝ) * h) = 2 * w + j ^ 2 := by rw [pos, hwd]; push_cast; ring
  obtain ⟨w1, w2⟩ := abs_le.mp hw
  rw [e1, e2, H.two_sq, H.two_sq, add_sub_cancel_right, H.right.z (w - j ^ 2) ?_,
    H.left.z (2 * w + j ^ 2) ?_, H.left.eq (by linarith), H.right.eq ?_, ← sq_add]
  · ring
  · rw [abs_mul, abs_two]; linarith
  · rw [le_abs]; left; linarith
  · rw [le_abs]; right; linarith

end

end OracleCount.RegularSecond.LineValues
