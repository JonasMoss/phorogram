module

public import RoughRisk.Interface
public import JumpRisk.LineTree.Main

/-! # Halving as long as the best line is bad

An interval is halved if no line is within e of f in squared L². `cnt f e l a w` is the number of
bad intervals among the 2^l equal parts of (a,a+w].

* `tree_cnt`: the tree has at most 1 + the sum of `cnt` pieces, and each has error at most e.
* `cnt_rough`: the count is bounded by the roughness, for all levels at once. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk
variable {f : ℝ → ℝ} {M a w e e' : ℝ}

open Classical in
/-- The number of bad intervals among the 2^l equal parts of (a,a+w]. -/
def cnt (f : ℝ → ℝ) (e : ℝ) : ℕ → ℝ → ℝ → ℕ
  | 0, a, w => if JumpRisk.Good f .leaf a w e then 0 else 1
  | l+1, a, w => cnt f e l a (w/2) + cnt f e l (a + w/2) (w/2)

theorem cnt_le : ∀ (l : ℕ) (a w : ℝ), cnt f e l a w ≤ 2 ^ l
  | 0, a, w => by rw [cnt]; split_ifs <;> simp
  | l+1, a, w => by
      have h1 := cnt_le l a (w/2)
      have h2 := cnt_le l (a + w/2) (w/2)
      rw [cnt, pow_succ]; omega

theorem cnt_anti (h : e' ≤ e) : ∀ (l : ℕ) (a w : ℝ), cnt f e l a w ≤ cnt f e' l a w
  | 0, a, w => by
      unfold cnt
      split_ifs with h1 h2 <;> first | omega | exact absurd (Good.mono ‹_› h) ‹_›
  | l+1, a, w => Nat.add_le_add (cnt_anti h l _ _) (cnt_anti h l _ _)

/-- **Cutting by the error of the best line.** -/
theorem tree_cnt (he : 0 ≤ e) (d : ℕ) : ∀ a w : ℝ,
    (∀ b, JumpRisk.Good f .leaf b (w / 2 ^ d) e) →
    ∃ T : Tree, T.leaves ≤ 1 + ∑ l ∈ Finset.range d, cnt f e l a w ∧
      JumpRisk.Good f T a w (e * T.leaves) := by
  induction d with
  | zero => exact fun a w h => ⟨.leaf, by simp [Tree.leaves], by simpa [Tree.leaves] using h a⟩
  | succ d ih =>
    intro a w h
    by_cases h1 : JumpRisk.Good f .leaf a w e
    · exact ⟨.leaf, by simp [Tree.leaves], by simpa [Tree.leaves] using h1⟩
    have h2 : ∀ b, JumpRisk.Good f .leaf b (w/2 / 2 ^ d) e := fun b => by
      rw [div_div, ← pow_succ']; exact h b
    obtain ⟨l, l1, l2⟩ := ih a (w/2) h2
    obtain ⟨r, r1, r2⟩ := ih (a + w/2) (w/2) h2
    refine ⟨.node l r, ?_, _, _, ?_, l2, r2⟩
    · rw [Finset.sum_range_succ', cnt, if_neg h1]
      simp only [cnt, Finset.sum_add_distrib, Tree.leaves]
      omega
    · simp only [Tree.leaves, Nat.cast_add]; linarith

/-- The bad intervals, as a family. -/
theorem cnt_family (l : ℕ) : ∀ a w : ℝ, 0 < w → ∃ S : Finset (ℝ × ℝ), S.card = cnt f e l a w ∧
    (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧
    ∀ I ∈ S, a ≤ I.1 ∧ I.2 ≤ a + w ∧ I.2 - I.1 = w / 2 ^ l ∧
      ¬ JumpRisk.Good f .leaf I.1 (I.2 - I.1) e := by
  classical
  induction l with
  | zero =>
    intro a w hw
    by_cases h : JumpRisk.Good f .leaf a w e
    · exact ⟨∅, by simp [cnt, h], by simp, by simp⟩
    · exact ⟨{(a, a+w)}, by simp [cnt, h], by simp, by simpa using h⟩
  | succ l ih =>
    intro a w hw
    obtain ⟨S, s1, s2, s3⟩ := ih a (w/2) (half_pos hw)
    obtain ⟨S', t1, t2, t3⟩ := ih (a + w/2) (w/2) (half_pos hw)
    have hx : ∀ I ∈ S, ∀ I' ∈ S', Disjoint (Ioc I.1 I.2) (Ioc I'.1 I'.2) := fun I h I' h' =>
      Ioc_disjoint_Ioc_of_le ((s3 I h).2.1.trans (t3 I' h').1)
    have hp : 0 < w/2 / 2 ^ l := by positivity
    have hd : Disjoint S S' := Finset.disjoint_left.mpr fun I h h' => by
      have := hx I h I h'
      rw [disjoint_self, bot_eq_empty, Ioc_eq_empty_iff] at this
      linarith [(s3 I h).2.2.1]
    refine ⟨S ∪ S', by rw [Finset.card_union_of_disjoint hd, s1, t1, cnt], ?_, fun I hI => ?_⟩
    · rw [Finset.coe_union, pairwiseDisjoint_union]
      exact ⟨s2, t2, fun I h I' h' _ => hx I h I' h'⟩
    · rw [pow_succ', ← div_div]
      rcases Finset.mem_union.mp hI with h | h
      · have := s3 I h; exact ⟨this.1, by linarith [this.2.1], this.2.2⟩
      · have := t3 I h; exact ⟨by linarith [this.1], by linarith [this.2.1], this.2.2⟩

/-- The same on [0,1]. -/
theorem unit_family (f : ℝ → ℝ) (e : ℝ) (l : ℕ) : ∃ S : Finset (ℝ × ℝ), S.card = cnt f e l 0 1 ∧
    Family S ∧ len S = cnt f e l 0 1 / 2 ^ l ∧
    ∀ I ∈ S, I.2 - I.1 = 1 / 2 ^ l ∧ ¬ JumpRisk.Good f .leaf I.1 (I.2 - I.1) e := by
  obtain ⟨S, h1, h2, h3⟩ := cnt_family (f := f) (e := e) l 0 1 one_pos
  have hp : (0:ℝ) < 1 / 2 ^ l := by positivity
  refine ⟨S, h1, ⟨fun I hI => ?_, h2⟩, ?_, fun I hI => (h3 I hI).2.2⟩
  · have := h3 I hI
    exact ⟨this.1, by linarith [this.2.2.1], by linarith [this.2.1]⟩
  · rw [len, Finset.sum_congr rfl fun I hI => (h3 I hI).2.2.1, Finset.sum_const, h1, nsmul_eq_mul]
    ring

/-- A bad interval has a large bias. -/
theorem bias_of_bad {l r : ℝ} (h : ¬ JumpRisk.Good f .leaf l (r - l) e) : e < bias f l r := by
  by_contra h1
  refine h ⟨(prim f r - prim f l) / (r - l), 0, ?_⟩
  rw [add_sub_cancel]
  refine le_trans (le_of_eq ?_) (not_lt.mp h1)
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- **The count of short bad intervals.** With e = r^(-3) and levels with 2^l ≥ V r 2^i. -/
theorem cnt_rough {A : ℕ → ℝ} (hA : ∀ i S, Family S → len S ≤ (1/2:ℝ) ^ i → rough f S ≤ A i)
    {V r : ℝ} (hV : A 0 ≤ V) (hr : 0 < r) {l i : ℕ} (hl : r * V * 2 ^ i ≤ 2 ^ l) :
    (cnt f (1 / r ^ 3) l 0 1 : ℝ) ≤ r * A i := by
  obtain ⟨S, h1, h2, h3, h4⟩ := unit_family f (1 / r ^ 3) l
  have h5 : (cnt f (1 / r ^ 3) l 0 1 : ℝ) * (1 / r) ≤ rough f S := by
    rw [← h1, ← nsmul_eq_mul, rough]
    refine Finset.card_nsmul_le_sum _ _ _ fun I hI => ?_
    have e1 : 1 / r = (1 / r ^ 3) ^ (1/3:ℝ) := by
      rw [← one_div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [e1]
    exact Real.rpow_le_rpow (by positivity) (bias_of_bad (h4 I hI).2).le (by norm_num)
  have key : ∀ j, len S ≤ (1/2:ℝ) ^ j → (cnt f (1 / r ^ 3) l 0 1 : ℝ) ≤ r * A j := fun j hj => by
    have := h5.trans (hA j S h2 hj)
    rwa [mul_one_div, div_le_iff₀ hr, mul_comm] at this
  have h6 := key 0 (by
    rw [h3, pow_zero, div_le_one (by positivity)]; exact_mod_cast cnt_le l 0 1)
  refine key i ?_
  rw [h3, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans ?_ hl
  gcongr
  exact h6.trans (mul_le_mul_of_nonneg_left hV hr.le)

end OracleCount.RoughRisk
