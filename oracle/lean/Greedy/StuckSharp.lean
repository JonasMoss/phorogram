import Greedy.StuckLinear
import Mathlib.Topology.Order.IntermediateValue

/-!
# The factor two cannot be improved

The example of oracle/notes/greedy-refinement.md, section 1, "Sharpness", with a finite sample. The
density is 1/2 + x on [0,1]. The sample consists of the quantiles i/N of the distribution function
G below, so its counts exceed N G by at most 1. That error has the helpful sign for single cuts.
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyStuck

def lo (s x : ℝ) : ℝ := max 0 (s - x)
def hi (s x : ℝ) : ℝ := max 0 (x - (1 - s))

/-- The distribution function the sample imitates. -/
def G (s x : ℝ) : ℝ := x - (s^2 - lo s x ^ 2 - hi s x ^ 2) / 2

/-- Primitive of the difference of the squared slopes. -/
def Phi (s x : ℝ) : ℝ :=
  (1 - 2*s) * (hi s x ^ 2 - lo s x ^ 2) / 2 + (hi s x ^ 3 - lo s x ^ 3) / 3

variable {s x y : ℝ}

theorem G_continuous (s : ℝ) : Continuous (G s) := by unfold G lo hi; fun_prop

theorem G_zero (hs : 0 ≤ s) (hs' : s ≤ 1/2) : G s 0 = 0 := by
  rw [G, lo, hi, max_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem G_one (hs : 0 ≤ s) (hs' : s ≤ 1/2) : G s 1 = 1 := by
  rw [G, lo, hi, max_eq_left (by linarith), max_eq_right (by linarith)]; ring

theorem G_strict (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hx : 0 ≤ x) (hxy : x < y) : G s x < G s y := by
  have h1 : hi s x ^ 2 ≤ hi s y ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2
  have h2 : lo s x ^ 2 - lo s y ^ 2 ≤ 2 * s * (y - x) := by
    have a1 : lo s x - lo s y ≤ y - x := by
      unfold lo
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [le_max_left (0:ℝ) (s-y)]) (by linarith [le_max_right (0:ℝ) (s-y)])
    have a2 : lo s x ≤ s := max_le hs (by linarith)
    have a3 : lo s y ≤ s := max_le hs (by linarith)
    have a4 : 0 ≤ lo s x := le_max_left _ _
    have a5 : 0 ≤ lo s y := le_max_left _ _
    calc lo s x ^ 2 - lo s y ^ 2 = (lo s x - lo s y) * (lo s x + lo s y) := by ring
      _ ≤ (y - x) * (lo s x + lo s y) := mul_le_mul_of_nonneg_right a1 (by linarith)
      _ ≤ (y - x) * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := by ring
  unfold G
  nlinarith

/-- The distance of G to its bounds, for one cut. -/
theorem G_bounds (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x/2 + x^2/2 ≤ G s x ∧ x - s^2/2 ≤ G s x ∧ G s x ≤ x := by
  unfold G lo hi
  rcases le_total x s with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  rcases le_total x (1 - s) with h' | h'
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Gain of a cell of the grid. The cell must not contain s or 1 - s inside. -/
theorem cell_gain {a b e e' ε : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h : b ≤ s ∨ (s ≤ a ∧ b ≤ 1 - s) ∨ 1 - s ≤ a)
    (he : 0 ≤ e ∧ e ≤ ε) (he' : 0 ≤ e' ∧ e' ≤ ε) (hε : ε ≤ 1) :
    Phi s b - Phi s a - (b-a)^3/12 - 3*ε/(b-a) ≤
      ((b*(1-b)/2 - a*(1-a)/2)^2 -
        ((G s b + e' - (b/2+b^2/2)) - (G s a + e - (a/2+a^2/2)))^2) / (b-a) := by
  have hd := sub_pos.mpr hab
  let D := (G s b - (b/2+b^2/2)) - (G s a - (a/2+a^2/2))
  have key : Phi s b - Phi s a - (b-a)^3/12 ≤
      ((b*(1-b)/2 - a*(1-a)/2)^2 - D^2) / (b-a) := by
    rw [le_div_iff₀ hd]
    unfold D Phi G lo hi
    rcases h with h | ⟨h, h'⟩ | h
    · rw [max_eq_right (by linarith : 0 ≤ s - b), max_eq_right (by linarith : 0 ≤ s - a),
        max_eq_left (by linarith : b - (1 - s) ≤ 0), max_eq_left (by linarith : a - (1 - s) ≤ 0)]
      exact le_of_eq (by ring)
    · rw [max_eq_left (by linarith : s - b ≤ 0), max_eq_left (by linarith : s - a ≤ 0),
        max_eq_left (by linarith : b - (1 - s) ≤ 0), max_eq_left (by linarith : a - (1 - s) ≤ 0)]
      nlinarith [pow_pos hd 4]
    · rw [max_eq_left (by linarith : s - b ≤ 0), max_eq_left (by linarith : s - a ≤ 0),
        max_eq_right (by linarith : 0 ≤ b - (1 - s)), max_eq_right (by linarith : 0 ≤ a - (1 - s))]
      exact le_of_eq (by ring)
  refine (sub_le_sub_right key _).trans ?_
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  have hDa := G_bounds hs hs' ha (hab.le.trans hb)
  have hDb := G_bounds hs hs' (ha.trans hab.le) hb
  have h1 : |D| ≤ 1 := by
    unfold D
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : |e' - e| ≤ ε := abs_le.mpr ⟨by linarith [he.2, he'.1], by linarith [he.1, he'.2]⟩
  have hε0 : 0 ≤ ε := he.1.trans he.2
  have h3 : D * (e' - e) ≤ ε := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h4 : (e' - e)^2 ≤ ε := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (e' - e)]
  have h5 : (G s b + e' - (b/2+b^2/2)) - (G s a + e - (a/2+a^2/2)) = D + (e' - e) := by
    unfold D; ring
  rw [h5]
  nlinarith

/-- Counting integers below u. -/
theorem count_lower (u : ℝ) (N : ℕ) :
    min (N:ℝ) u ≤ ((List.range N).countP (fun i : ℕ => (i:ℝ) < u) : ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append]
    by_cases h : (N:ℝ) < u
    · rw [min_eq_left h.le] at ih
      have : [N].countP (fun i : ℕ => (i:ℝ) < u) = 1 := by simp [h]
      rw [this]; push_cast
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right (not_lt.mp h)] at ih
      push_cast
      exact (min_le_right _ _).trans (ih.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem count_upper {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    (((List.range N).countP (fun i : ℕ => (i:ℝ) ≤ u) : ℕ) : ℝ) ≤ min (N:ℝ) (u + 1) := by
  induction N with
  | zero => simp; linarith
  | succ N ih =>
    rw [List.range_succ, List.countP_append]
    obtain ⟨h1, h2⟩ := le_min_iff.mp ih
    by_cases h : (N:ℝ) ≤ u
    · have : [N].countP (fun i : ℕ => (i:ℝ) ≤ u) = 1 := by simp [h]
      rw [this]; push_cast
      exact le_min (by linarith) (by linarith)
    · have : [N].countP (fun i : ℕ => (i:ℝ) ≤ u) = 0 := by simp [h]
      rw [this]; push_cast
      exact le_min (by linarith) (by linarith)

/-- A sample whose counts, with either choice at a cut, lie between N G and N G + 1. -/
theorem exists_sample (hs : 0 ≤ s) (hs' : s ≤ 1/2) {N : ℕ} (hN : 0 < N) :
    ∃ X : List ℝ, X.length = N ∧ (∀ y ∈ X, y ∈ Ico (0:ℝ) 1) ∧
      ∀ c : Cut X, 0 ≤ c.x → c.x ≤ 1 → N * G s c.x ≤ c.k ∧ (c.k:ℝ) ≤ N * G s c.x + 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hex : ∀ i : ℕ, ∃ y : ℝ, i < N → y ∈ Ico (0:ℝ) 1 ∧ G s y = i / N := by
    intro i
    by_cases hi : i < N
    · have hi' : (i:ℝ) < N := by exact_mod_cast hi
      have : (i:ℝ)/N ∈ Icc (G s 0) (G s 1) := by
        rw [G_zero hs hs', G_one hs hs']
        exact ⟨by positivity, (div_le_one hN').mpr hi'.le⟩
      obtain ⟨y, hy, he⟩ := intermediate_value_Icc zero_le_one (G_continuous s).continuousOn this
      refine ⟨y, fun _ => ⟨⟨hy.1, lt_of_le_of_ne hy.2 ?_⟩, he⟩⟩
      rintro rfl
      rw [G_one hs hs', eq_comm, div_eq_one_iff_eq hN'.ne'] at he
      exact hi'.ne he
    · exact ⟨0, fun h => absurd h hi⟩
  choose y hy using hex
  have mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ G s a < G s b :=
    ⟨G_strict hs hs' ha, fun h => by
      by_contra h'
      rcases (not_lt.mp h').eq_or_lt with rfl | h'
      · exact lt_irrefl _ h
      · exact lt_asymm h (G_strict hs hs' hb h')⟩
  refine ⟨(List.range N).map y, by simp, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact (hy i (List.mem_range.mp hi)).1
  · intro c hc hc'
    have hG0 : 0 ≤ G s c.x := le_trans (by positivity) (G_bounds hs hs' hc hc').1
    have hG1 : G s c.x ≤ 1 := (G_bounds hs hs' hc hc').2.2.trans hc'
    have e1 : ((List.range N).map y).countP (fun z => z < c.x) =
        (List.range N).countP (fun i : ℕ => (i:ℝ) < N * G s c.x) := by
      rw [List.countP_map]
      refine List.countP_congr fun i hi => ?_
      obtain ⟨h1, h2⟩ := hy i (List.mem_range.mp hi)
      simp only [Function.comp, decide_eq_true_eq]
      rw [mono h1.1 hc, h2, div_lt_iff₀ hN', mul_comm]
    have e2 : ((List.range N).map y).countP (fun z => z ≤ c.x) =
        (List.range N).countP (fun i : ℕ => (i:ℝ) ≤ N * G s c.x) := by
      rw [List.countP_map]
      refine List.countP_congr fun i hi => ?_
      obtain ⟨h1, h2⟩ := hy i (List.mem_range.mp hi)
      simp only [Function.comp, decide_eq_true_eq]
      rw [← not_lt, mono hc h1.1, not_lt, h2, div_le_iff₀ hN', mul_comm]
    have b1 := c.below
    have b2 := c.above
    rw [e1] at b1
    rw [e2] at b2
    constructor
    · have h := count_lower (N * G s c.x) N
      rw [min_eq_right (by nlinarith)] at h
      exact h.trans (by exact_mod_cast b1)
    · have h := (count_upper (by positivity : 0 ≤ N * G s c.x) N).trans (min_le_right _ _)
      exact le_trans (by exact_mod_cast b2) h

end GreedyStuck
