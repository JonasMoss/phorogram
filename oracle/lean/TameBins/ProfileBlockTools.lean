module

public import TameBins.ProfileInterface
public import TameBins.SparseDetMain
public import TameBins.SparseProbConst
import Mathlib.Tactic

/-!
# Knots after isolated points: tools

Section 2 of `oracle/notes/contents-proof.md`. The constants exist (`exists_sizes`), empty bins
can be dropped (`near_drop`, `lastAt_drop`), and a near fit can be compared with a list of bins
that may have empty gaps between them (`best_run`). `Env` collects what is used of a far region
and a near fit, and `Env.late_gap` is the exclusion that Lemma 6 uses twice.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile
open OracleCount (Bins LineFit binValue sampleMass sampleMass_card IsKnot insideBins Patch)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks decay num Frame)
open TameBins.Sparse.Det

/-- The constants of a block exist. -/
theorem exists_sizes : ∀ M : ℝ, 0 < M → ∀ B : ℝ, 1 ≤ B → ∃ u₀ G, Sizes M B u₀ G := by
  intro M hM B hB
  have h1 : Tendsto (fun u : ℝ => 6 * M ^ 3 / u ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h2 : Tendsto (fun u : ℝ => 6 * M ^ 3 / u ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h3 : Tendsto (fun u => decay M u) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with u hu using Sparse.Prob.decay_nonneg hM hu.le
    · filter_upwards [eventually_gt_atTop 0] with u hu using Sparse.Prob.decay_le hM hu
  have h4 : Tendsto (fun u => u * decay M u) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with u hu using
        mul_nonneg hu.le (Sparse.Prob.decay_nonneg hM hu.le)
    · filter_upwards [eventually_gt_atTop 0] with u hu
      refine (mul_le_mul_of_nonneg_left (Sparse.Prob.decay_le hM hu) hu.le).trans_eq ?_
      field_simp
  have h5 : Tendsto (fun u => (B + 1 + 2 * u) ^ 2 * decay M u ^ 2 +
      2 * decay M u * (3 * u + B + 2)) atTop (𝓝 0) := by
    have h6 := (((h3.const_mul (B + 1)).add (h4.const_mul 2)).pow 2).add
      ((h4.const_mul 6).add (h3.const_mul (2 * (B + 2))))
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h6
    exact h6.congr fun u => by ring
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 (h5.eventually (ge_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 16)))
  obtain ⟨G, hG⟩ := exists_nat_ge (B + 8 + 2 * max u₁ 1 + 2 * M)
  exact ⟨max u₁ 1, G, ⟨hM, hB, by positivity⟩, fun u hu => hu₁ u ((le_max_left _ _).trans hu), hG⟩

namespace Blk

variable {n : ℕ} {X : Fin n → ℝ} {V f : ℝ → ℝ} {D Ξ I : Set ℝ} {P C : Bins}
  {a b l r w x y q τ z r₀ Y b₀ M B u₀ : ℝ} {r₁ : EReal} {G : ℕ}

/-! ### Empty bins -/

/-- The occupied bins. -/
def drop (X : Fin n → ℝ) (P : Bins) : Bins := P.filter fun e => 1 ≤ obs X e.1 e.2

theorem binValue_empty (h : obs X a b = 0) : binValue f X a b = 0 := by
  have : sampleMass X a b = 0 := by
    rw [obs] at h; rw [sampleMass_card, h]; simp
  simp [binValue, this]

theorem near_drop (h : NearD D f X τ P) : NearD D f X τ (drop X P) := by
  have hs : drop X P ⊆ P := Finset.filter_subset _ _
  refine ⟨⟨⟨fun e he => h.1.1.proper e (hs he),
    fun e he d hd => h.1.1.sep e (hs he) d (hs hd), fun k => ?_⟩,
    fun e he => h.1.2 e (hs he)⟩, fun C hC => ?_⟩
  · obtain ⟨e, he, hk⟩ := h.1.1.covers k
    exact ⟨e, Finset.mem_filter.2 ⟨he, obs_pos.2 ⟨k, hk⟩⟩, hk⟩
  · refine le_trans (le_of_eq ?_) (h.2 C hC)
    refine Finset.sum_filter_of_ne fun e _ hne => ?_
    by_contra h1
    exact hne (binValue_empty (by omega))

theorem lastAt_drop (J : Set ℝ) (k : ℕ) :
    lastAt f r₀ r₁ J X (drop X P) k = lastAt f r₀ r₁ J X P k := by
  rw [lastAt, lastAt]; congr 1; ext e
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(Finset.mem_filter.1 h1).1, h2⟩
  · rintro ⟨h1, h2, i, h3, h4⟩
    exact ⟨Finset.mem_filter.2 ⟨h1, obs_pos.2 ⟨i, h3⟩⟩, h2, i, h3, h4⟩

/-! ### Lists of bins with gaps -/

/-- The bins of the list lie in `[a, b)` from left to right, and they contain all observations in
`[a, b)`. -/
def Run (X : Fin n → ℝ) (b : ℝ) : ℝ → List (ℝ × ℝ) → Prop
  | a, [] => a ≤ b ∧ ∀ i, X i ∉ Ico a b
  | a, e :: L => a ≤ e.1 ∧ e.1 < e.2 ∧ (∀ i, X i ∉ Ico a e.1) ∧ Run X b e.2 L

theorem patch_gap (hab : a ≤ b) (h : ∀ i, X i ∉ Ico a b) :
    ∃ C, Patch (fun _ => True) a b C ∧ ∑ e ∈ C, cost V X e.1 e.2 = 0 := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  · refine ⟨{(a, b)}, patch_one hab, ?_⟩
    rw [Finset.sum_singleton]
    refine cost_empty (Nat.eq_zero_of_not_pos fun h1 => ?_)
    obtain ⟨i, hi⟩ := obs_pos.1 h1; exact h i hi

theorem run_patch (V : ℝ → ℝ) {L : List (ℝ × ℝ)} (h : Run X b a L) :
    a ≤ b ∧ ∃ C, Patch (fun _ => True) a b C ∧
      ∑ e ∈ C, cost V X e.1 e.2 = (L.map fun e => cost V X e.1 e.2).sum := by
  induction L generalizing a with
  | nil => simpa using ⟨h.1, patch_gap h.1 h.2⟩
  | cons e L ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h5, C, hC, hs⟩ := ih h4
    obtain ⟨C', hC', hs'⟩ := patch_gap (V := V) h1 h3
    have h6 := hC'.append (patch_one h2) h1 h2.le
    refine ⟨(h1.trans h2.le).trans h5, _, h6.append hC (h1.trans h2.le) h5, ?_⟩
    rw [Finset.sum_union (h6.disjoint hC), Finset.sum_union (hC'.disjoint (patch_one h2)), hs, hs']
    simp

/-- Between two knots a near fit is about as good as a list of bins. -/
theorem best_run (h : Sparse.Det.Near V D X q P) (ha : a ∈ D) (hb : b ∈ D) (hka : IsKnot P a)
    (hkb : IsKnot P b) {L : List (ℝ × ℝ)} (hL : Run X b a L) :
    ∑ e ∈ insideBins P a b, cost V X e.1 e.2 ≤ (L.map fun e => cost V X e.1 e.2).sum + q := by
  obtain ⟨-, C, hC, hs⟩ := run_patch V hL
  rw [← hs]; exact h.best a b C ha hb hka hkb hC

/-! ### The setting -/

/-- A near fit without empty bins, seen on the scale `V`. `b₀` is a bound for the bins from the left
of the region. -/
structure Env (V : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (P : Bins) (Ξ : Set ℝ)
    (M z r₀ Y b₀ h q : ℝ) : Prop where
  chart : Chart V D n M z r₀ Y
  near : Sparse.Det.Near V D X q P
  occ : ∀ e ∈ P, 1 ≤ obs X e.1 e.2
  inj : Function.Injective X
  marks : Ξ = V '' (range X ∩ {x | 0 < V x ∧ V x < Y})
  cross : ∀ e ∈ P, e.1 < r₀ → V e.2 < b₀
  start : r₀ ∈ D
  conc : ∀ a l x, r₀ ≤ a → a ≤ l → l ≤ x → V x < Y → (V x - V l) * (l - a) ≤ (V l - V a) * (x - l)
  room : 0 < h
  tol : ∀ x, r₀ < x → V x < Y - h → q * (x - z) < 1 / 16
  late : (n : ℝ) ^ 2 * decay M h ^ 2 + 2 * decay M h * (2 * n + 1) ≤ 1 / 16

namespace Env

variable (h : Env V D X P Ξ M z r₀ Y b₀ y q)
include h

theorem finite : Ξ.Finite := by
  rw [h.marks]; exact ((finite_range X).subset inter_subset_left).image _

theorem mem_iff {ξ : ℝ} : ξ ∈ Ξ ↔ ∃ i, V (X i) = ξ ∧ 0 < ξ ∧ ξ < Y := by
  rw [h.marks]
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, h1, h2⟩, rfl⟩; exact ⟨i, rfl, h1, h2⟩
  · rintro ⟨i, rfl, h1, h2⟩; exact ⟨_, ⟨⟨i, rfl⟩, h1, h2⟩, rfl⟩

theorem mem {i : Fin n} (h1 : 0 < V (X i)) (h2 : V (X i) < Y) : V (X i) ∈ Ξ :=
  h.mem_iff.2 ⟨i, rfl, h1, h2⟩

/-- An empty set of places. -/
theorem num_zero (h0 : num Ξ I = 0) {i : Fin n} (h1 : 0 < V (X i)) (h2 : V (X i) < Y) :
    V (X i) ∉ I := fun h3 => by
  have := (num_pos h.finite).2 ⟨_, h.mem h1 h2, h3⟩; omega

/-- All observations but one, at `c`, have their places in `I`. -/
theorem obs_le_succ {c : ℝ} (h1 : ∀ i, X i ∈ Ico a b → X i = c ∨ 0 < V (X i) ∧ V (X i) < Y ∧ V
    (X i) ∈ I) :
    obs X a b ≤ num Ξ I + 1 := by
  classical
  have h3 : (Finset.univ.filter fun i => X i = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj => h.inj
      ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  set T := Finset.univ.filter fun i => 0 < V (X i) ∧ V (X i) < Y ∧ V (X i) ∈ I with hT
  have h4 : T.card ≤ num Ξ I := by
    rw [num, ← Finset.card_image_of_injOn (s := T) (f := fun i => V (X i)), ← ncard_coe_finset]
    · refine ncard_le_ncard ?_ (h.finite.subset inter_subset_left)
      intro ξ hξ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hξ)
      have := (Finset.mem_filter.1 hi).2
      exact ⟨h.mem this.1 this.2.1, this.2.2⟩
    · intro i hi j _ hij
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      exact h.inj (h.chart.inj this.1 this.2.1 hij)
  have h2 : (Finset.univ.filter fun i => X i ∈ Ico a b) ⊆ T ∪
      (Finset.univ.filter fun i => X i = c) := by
    intro i hi
    simp only [hT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h1 i hi).symm
  exact (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (by omega))

/-- If a bin after the knot `a` could end at `w`, then it ends before `V w + u₀`. -/
theorem late_gap (hS : Sizes M B u₀ G) (ha : IsKnot P a) (haD : a ∈ D) (hra : r₀ ≤ a) (haw : a < w)
    (hw : V w < Y - y) (hF : First X P a l r) (hc : 1 ≤ obs X a w)
    (hcA : (obs X a w : ℝ) ≤ 2 * (V w - V a) - 1 / 8 * (1 + (V w - V a)))
    (hc' : ∀ u, 0 ≤ u → u ≤ y → V r = V w + u → (obs X w r : ℝ) ≤ B + 1 + 2 * u) :
    V r < V w + u₀ := by
  by_contra! hr
  have hu₀ := hS.pos.2.2
  have hM := hS.pos.1
  have hy := h.room
  have hrw : r₀ < w := hra.trans_lt haw
  have hwr : w < r := h.chart.lt_of_lt (by linarith)
  have hza : z ≤ a := h.chart.left.trans hra
  have ht := h.tol w hrw hw
  refine ht.not_ge ?_
  rcases le_or_gt (V r - V w) y with hu | hu
  · obtain ⟨-, -, h3, h4⟩ := h.chart.ratio (y := r) (u := V r - V w) hrw (by linarith)
      (by linarith) (by rw [min_eq_left (by linarith)])
    have h5 := hS.late (V r - V w) (by linarith)
    have h6 := hc' (V r - V w) (by linarith) hu (by ring)
    have := not_late (μ := 1 / 8) h.chart.mono h.near haD ha hza haw hF hwr hc hcA (by norm_num)
      h3.le h4 (by
        refine le_trans ?_ (h5.trans (by norm_num))
        have h7 : (obs X w r : ℝ) ^ 2 ≤ (B + 1 + 2 * (V r - V w)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h6 2
        have h8 : V r - V w + obs X w r + 1 ≤ 3 * (V r - V w) + B + 2 := by linarith
        gcongr)
    linarith
  · obtain ⟨-, -, h3, h4⟩ := h.chart.ratio (y := r) (u := y) hrw (by linarith) hy
      (by rw [le_sub_iff_add_le]; exact le_min (by linarith) (by linarith))
    have h6 : (obs X w r : ℝ) ≤ n := by exact_mod_cast obs_le X w r
    have := not_late (μ := 1 / 8) h.chart.mono h.near haD ha hza haw hF hwr hc hcA (by norm_num)
      h3.le h4 (by
        refine le_trans ?_ (h.late.trans (by norm_num))
        have h7 : (obs X w r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h6 2
        have h8 : V r - V w + obs X w r + 1 ≤ 2 * n + 1 := by linarith [h.chart.total w r]
        gcongr)
    linarith

end Env
end Blk
end TameBins.Profile
