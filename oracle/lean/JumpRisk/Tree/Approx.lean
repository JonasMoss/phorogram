module

public import JumpRisk.Tree.Cut

/-! # Trees approximate functions of bounded variation

G is a set of points where f is close to a line at the scale h. A block of length h that meets G
is one piece. In a block that does not meet G, all of the block is missing from G, so its number
of pieces is at most a multiple of the missing length, plus a multiple of the variation. Both are
additive, and there is nothing to count: `glue` is an induction over the halves. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {f g U : ℝ → ℝ} {a w h ω : ℝ} {G : Set ℝ}

/-- The points of [0,1] where f is within ω|y-x| of a line, for |y-x| ≤ h. -/
def flatSet (f : ℝ → ℝ) (ω h : ℝ) : Set ℝ := {x | x ∈ Icc (0:ℝ) 1 ∧
  ∃ β : ℝ, ∀ y ∈ Icc (0:ℝ) 1, |y - x| ≤ h → |f y - f x - β * (y - x)| ≤ ω * |y - x|}

/-- The length missing from G in (a, a+w]. -/
def miss (G : Set ℝ) (a w : ℝ) : ℝ := w - volume.real (G ∩ Ioc a (a+w))

theorem miss_nonneg (hw : 0 ≤ w) : 0 ≤ miss G a w := by
  have := measureReal_mono (μ := volume) (inter_subset_right (s := G) (t := Ioc a (a+w)))
    (by simp)
  rw [Real.volume_real_Ioc_of_le (by linarith)] at this
  unfold miss; linarith

/-- Additive for every set G, measurable or not, since the pieces are measurable. -/
theorem miss_add (_hw : 0 ≤ w) : miss G a (w/2) + miss G (a + w/2) (w/2) = miss G a w := by
  have h1 := measureReal_inter_add_sdiff (μ := volume) (s := G ∩ Ioc a (a+w))
    (t := Iic (a + w/2)) measurableSet_Iic
    (measure_ne_top_of_subset inter_subset_right (by simp))
  have e1 : G ∩ Ioc a (a+w) ∩ Iic (a + w/2) = G ∩ Ioc a (a + w/2) := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, by linarith [h.2.2]⟩, h.2.2⟩⟩
  have e2 : (G ∩ Ioc a (a+w)) \ Iic (a + w/2) = G ∩ Ioc (a + w/2) (a + w/2 + w/2) := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic, mem_sdiff, not_le]
    exact ⟨fun h => ⟨h.1.1, h.2, by linarith [h.1.2.2]⟩,
      fun h => ⟨⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩, h.2.1⟩⟩
  rw [e1, e2] at h1
  unfold miss; linarith

/-- The additive bound on the number of extra pieces. -/
def extra (G : Set ℝ) (U : ℝ → ℝ) (h : ℝ) (s : ℕ) (a w : ℝ) : ℝ :=
  2 ^ s * (miss G a w / h) + 4 * (U (a+w) - U a) * √(h / 2 ^ s / h ^ 3)

theorem glue (hU : Ctrl f U) (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) (hh : 0 < h) (hω : 0 ≤ ω)
    (s J : ℕ) : ∀ a : ℝ, 0 ≤ a → a + 2 ^ J * h ≤ 1 →
    ∃ T : Tree, (T.leaves : ℝ) ≤ 2 ^ J + extra (flatSet f ω h) U h s a (2 ^ J * h) ∧
      Good g T a (2 ^ J * h)
        (h ^ 3 * (2 ^ J * ω ^ 2 + extra (flatSet f ω h) U h s a (2 ^ J * h))) := by
  induction J with
  | zero =>
    intro a ha h1
    rw [pow_zero, one_mul] at *
    have hm := miss_nonneg (G := flatSet f ω h) (a := a) hh.le
    have hv := sub_nonneg.mpr (hU.mono ha (by linarith) h1)
    by_cases hne : (flatSet f ω h ∩ Ioc a (a+h)).Nonempty
    · obtain ⟨x, ⟨hx, β, hβ⟩, hxa⟩ := hne
      have he : 0 ≤ extra (flatSet f ω h) U h s a h := by unfold extra; positivity
      refine ⟨.leaf, by simpa [Tree.leaves] using he, ?_⟩
      refine (good_leaf (f := f) (c := f x + β * (a + h/2 - x)) (s := β) (δ := ω * h) hg ha hh.le h1
        fun y hy => ?_).mono ?_
      · have hyx : |y - x| ≤ h := abs_le.mpr ⟨by linarith [hy.1, hxa.2], by linarith [hy.2, hxa.1]⟩
        have h2 := hβ y ⟨ha.trans hy.1.le, hy.2.trans h1⟩ hyx
        rw [abs_sub_comm]
        refine le_trans (le_of_eq (congrArg _ ?_)) (h2.trans (mul_le_mul_of_nonneg_left hyx hω))
        ring
      · have := mul_nonneg (pow_pos hh 3).le he
        rw [mul_add]
        linarith
    · obtain ⟨T, t1, t2⟩ := rounds_exists hU hg (pow_pos hh 3) s a h ha hh h1
      have e : miss (flatSet f ω h) a h = h := by
        rw [miss, not_nonempty_iff_eq_empty.mp hne]; simp
      have e2 : extra (flatSet f ω h) U h s a h =
          2 ^ s + 4 * (U (a+h) - U a) * √(h / 2 ^ s / h ^ 3) := by
        rw [extra, e, div_self hh.ne', mul_one]
      rw [← e2] at t1
      exact ⟨T, by linarith, t2.mono (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))⟩
  | succ J ih =>
    intro a ha h1
    have hw : (0:ℝ) < 2 ^ (J+1) * h := by positivity
    have e0 : (2:ℝ) ^ J * h = 2 ^ (J+1) * h / 2 := by ring
    rw [e0] at ih
    set w := (2:ℝ) ^ (J+1) * h
    have e1 : extra (flatSet f ω h) U h s a (w/2) + extra (flatSet f ω h) U h s (a + w/2) (w/2) =
        extra (flatSet f ω h) U h s a w := by
      have h2 : U (a + w/2 + w/2) = U (a + w) := congrArg U (by ring)
      rw [extra, extra, extra, ← miss_add hw.le, h2]
      ring
    obtain ⟨l, l1, l2⟩ := ih a ha (by linarith)
    obtain ⟨r, r1, r2⟩ := ih (a + w/2) (by linarith) (by linarith)
    refine ⟨.node l r, ?_, _, _, le_of_eq ?_, l2, r2⟩
    · rw [Tree.leaves, Nat.cast_add, ← e1, pow_succ]; linarith
    · rw [← e1]; ring

end OracleCount.JumpRisk
