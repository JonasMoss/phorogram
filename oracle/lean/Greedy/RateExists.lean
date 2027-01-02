import Greedy.RateBin
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Best cuts exist

There are infinitely many cuts, so it has to be shown that a best one exists whenever some cut lowers
the loss. The gain of a cut tends to zero at the ends of the bin. For a fixed count on the left, the
allowed places are a closed set, and the loss is continuous there. So every sample has a greedy rule.
-/

open MeasureTheory Set
noncomputable section
namespace GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ}

theorem lower_count (X : List ℝ) : LowerSemicontinuous fun x => X.countP (fun y => y < x) := by
  induction X with
  | nil => simpa using lowerSemicontinuous_const
  | cons a X ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    refine ih.add ?_
    have := (isOpen_Ioi (a := a)).lowerSemicontinuous_indicator (y := (1:ℕ)) (by norm_num)
    have e : (Ioi a).indicator (fun _ => 1) = fun x => if a < x then (1:ℕ) else 0 := by
      ext x; simp [indicator]
    rwa [e] at this

theorem upper_count (X : List ℝ) : UpperSemicontinuous fun x => X.countP (fun y => y ≤ x) := by
  induction X with
  | nil => simpa using upperSemicontinuous_const
  | cons a X ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    refine ih.add ?_
    have := (isClosed_Ici (a := a)).upperSemicontinuous_indicator (y := (1:ℕ)) (by norm_num)
    have e : (Ici a).indicator (fun _ => 1) = fun x => if a ≤ x then (1:ℕ) else 0 := by
      ext x; simp [indicator]
    rwa [e] at this

/-- The places of a cut with k observations on its left. -/
def places (X : List ℝ) (k : ℕ) : Set ℝ :=
  {x | X.countP (fun y => y < x) ≤ k} ∩ {x | k ≤ X.countP (fun y => y ≤ x)}

theorem places_closed (X : List ℝ) (k : ℕ) : IsClosed (places X k) :=
  ((lower_count X).isClosed_preimage k).inter ((upper_count X).isClosed_preimage k)

/-- The gain of the cut at x with k observations on its left. -/
def gainAt (f : ℝ → ℝ) (l r : Cut X) (k : ℕ) (x : ℝ) : ℝ :=
  fac l.x r.x x * (tilt f l.x r.x x ^ 2 -
    (((k:ℝ) - l.k) / X.length - (∫ y in l.x..x, f y) - (x-l.x)/(r.x-l.x) * err f l r)^2)

theorem gainAt_eq (hf : Continuous f) {l r c : Cut X} (h1 : l.x < c.x) (h2 : c.x < r.x) :
    loss f l [] r - loss f l [c] r = gainAt f l r c.k c.x := by
  rw [loss_one hf h1 h2, gainAt, drop, rise, err]; ring

theorem gainAt_cont (hf : Continuous f) (l r : Cut X) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (gainAt f l r k) (Icc (l.x+δ) (r.x-δ)) := by
  have hi : Continuous fun x => ∫ y in l.x..x, f y :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) _
  have h0 : ContinuousOn (fun x => (x - l.x) * (r.x - x)) (Icc (l.x+δ) (r.x-δ)) := by fun_prop
  have hne : ∀ x ∈ Icc (l.x+δ) (r.x-δ), (x - l.x) * (r.x - x) ≠ 0 := fun x hx =>
    mul_ne_zero (sub_pos.mpr (by linarith [hx.1])).ne' (sub_pos.mpr (by linarith [hx.2])).ne'
  have h1 : ContinuousOn (fun x => (r.x - l.x) / ((x - l.x) * (r.x - x))) (Icc (l.x+δ) (r.x-δ)) :=
    continuousOn_const.div h0 hne
  have h2 : Continuous fun x => tilt f l.x r.x x := by
    change Continuous fun x => (∫ y in l.x..x, f y) - (x-l.x)/(r.x-l.x) * ∫ y in l.x..r.x, f y
    fun_prop
  have h3 : Continuous fun x => tilt f l.x r.x x ^ 2 -
      (((k:ℝ) - l.k) / X.length - (∫ y in l.x..x, f y) - (x-l.x)/(r.x-l.x) * err f l r)^2 := by
    fun_prop
  exact h1.mul h3.continuousOn

/-- If some cut of the bin lowers the loss, then there is a best cut, and it lowers the loss. -/
theorem exists_best (hf : Continuous f) {l r c₀ : Cut X} (h1 : l.x < c₀.x) (h2 : c₀.x < r.x)
    (h : loss f l [c₀] r < loss f l [] r) :
    ∃ c : Cut X, (l.x < c.x ∧ c.x < r.x) ∧ loss f l [c] r < loss f l [] r ∧
      ∀ d : Cut X, l.x < d.x → d.x < r.x → loss f l [c] r ≤ loss f l [d] r := by
  set γ := loss f l [] r - loss f l [c₀] r with hγ
  have hγ0 : 0 < γ := sub_pos.mpr h
  have hlr := h1.trans h2
  obtain ⟨A, hA0, hA⟩ : ∃ A, 0 < A ∧ ∀ x ∈ Icc l.x r.x, |avg f l.x r.x - f x| ≤ A := by
    obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr.le)
      ((continuous_const.sub hf).abs.continuousOn (s := Icc l.x r.x)
        (f := fun x => |avg f l.x r.x - f x|))
    exact ⟨|avg f l.x r.x - f y| + 1, by positivity, fun x hx => (hy hx).trans (le_add_of_nonneg_right zero_le_one)⟩
  set δ := γ/(2*A^2) with hδ
  have hδ0 : 0 < δ := by positivity
  -- cuts with at least the gain of c₀ keep distance δ to the ends
  have hin (d : Cut X) (h3 : l.x < d.x) (h4 : d.x < r.x) (h5 : γ ≤ gainAt f l r d.k d.x) :
      d.x ∈ Icc (l.x+δ) (r.x-δ) := by
    set s := min (d.x-l.x) (r.x-d.x) with hs
    have hs0 : 0 < s := lt_min (sub_pos.mpr h3) (sub_pos.mpr h4)
    have ht := tilt_le hf h3 h4 hA
    have ht' : |tilt f l.x r.x d.x| ≤ A*s := by
      rcases min_choice (d.x-l.x) (r.x-d.x) with h' | h' <;> rw [hs, h']
      exacts [ht.1, ht.2]
    have h6 : tilt f l.x r.x d.x ^ 2 ≤ (A*s)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
    have h7 : γ ≤ 2*s*A^2 := calc
      γ ≤ fac l.x r.x d.x * tilt f l.x r.x d.x ^ 2 := h5.trans
          (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (fac_pos h3 h4).le)
      _ ≤ 2/s * (A*s)^2 := mul_le_mul (fac_le h3 h4 hs0 (min_le_left _ _) (min_le_right _ _)) h6
          (sq_nonneg _) (by positivity)
      _ = 2*s*A^2 := by field_simp
    have h8 : δ ≤ s := by rw [hδ, div_le_iff₀ (by positivity)]; linarith
    exact ⟨by linarith [min_le_left (d.x-l.x) (r.x-d.x)], by linarith [min_le_right (d.x-l.x) (r.x-d.x)]⟩
  let S (k : ℕ) : Set ℝ := Icc (l.x+δ) (r.x-δ) ∩ places X k
  have hmax (k : ℕ) : ∃ x, (S k).Nonempty → x ∈ S k ∧ ∀ y ∈ S k, gainAt f l r k y ≤ gainAt f l r k x := by
    by_cases hk : (S k).Nonempty
    · obtain ⟨x, hx, hx'⟩ := (isCompact_Icc.inter_right (places_closed X k)).exists_isMaxOn hk
        ((gainAt_cont hf l r k hδ0).mono inter_subset_left)
      exact ⟨x, fun _ => ⟨hx, fun y hy => hx' hy⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose x hx using hmax
  classical
  let T := (Finset.range (X.length+1)).filter fun k => (S k).Nonempty
  have hT (d : Cut X) (hd : d.x ∈ Icc (l.x+δ) (r.x-δ)) : d.k ∈ T ∧ d.x ∈ S d.k := by
    have h3 : d.x ∈ S d.k := ⟨hd, d.below, d.above⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨_, h3⟩⟩, h3⟩
    exact Nat.lt_succ_of_le (d.above.trans List.countP_le_length)
  have e₀ := gainAt_eq hf h1 h2
  have hc₀ := hT c₀ (hin c₀ h1 h2 (hγ.trans e₀).le)
  obtain ⟨k, hk, hk'⟩ := T.exists_max_image (fun k => gainAt f l r k (x k)) ⟨_, hc₀.1⟩
  have hS := (Finset.mem_filter.mp hk).2
  obtain ⟨hxS, -⟩ := hx k hS
  let c : Cut X := ⟨x k, k, hxS.2.1, hxS.2.2⟩
  have hc1 : l.x < c.x := by have := hxS.1.1; change l.x < x k; linarith
  have hc2 : c.x < r.x := by have := hxS.1.2; change x k < r.x; linarith
  have ec := gainAt_eq hf hc1 hc2
  have hbest (d : Cut X) (h3 : l.x < d.x) (h4 : d.x < r.x) (h5 : γ ≤ gainAt f l r d.k d.x) :
      gainAt f l r d.k d.x ≤ gainAt f l r c.k c.x := by
    have h6 := hT d (hin d h3 h4 h5)
    exact ((hx d.k ⟨_, h6.2⟩).2 _ h6.2).trans (hk' _ h6.1)
  have h3 := hbest c₀ h1 h2 (hγ.trans e₀).le
  refine ⟨c, ⟨hc1, hc2⟩, by linarith, fun d h4 h5 => ?_⟩
  have ed := gainAt_eq hf h4 h5
  by_cases h6 : γ ≤ gainAt f l r d.k d.x
  · linarith [hbest d h4 h5 h6]
  · linarith

/-- Every sample has a greedy rule. -/
theorem exists_greedy (hf : Continuous f) (X : List ℝ) : ∃ pick : Rule X, Greedy f pick := by
  classical
  have h : ∀ l r : Cut X, ∃ o : Option (Cut X),
      (o = none → ∀ c : Cut X, l.x < c.x → c.x < r.x → loss f l [] r ≤ loss f l [c] r) ∧
      ∀ c, o = some c → (l.x < c.x ∧ c.x < r.x) ∧ loss f l [c] r < loss f l [] r ∧
        ∀ d : Cut X, l.x < d.x → d.x < r.x → loss f l [c] r ≤ loss f l [d] r := by
    intro l r
    by_cases h : ∃ c : Cut X, (l.x < c.x ∧ c.x < r.x) ∧ loss f l [c] r < loss f l [] r
    · obtain ⟨c₀, ⟨h1, h2⟩, h3⟩ := h
      obtain ⟨c, hc⟩ := exists_best hf h1 h2 h3
      exact ⟨some c, by simp, fun d hd => by obtain rfl := Option.some.inj hd; exact hc⟩
    · push Not at h
      exact ⟨none, fun _ c h1 h2 => h c ⟨h1, h2⟩, by simp⟩
  choose pick h1 h2 using h
  exact ⟨pick, fun l r _ _ _ => h1 l r, fun l r c _ _ _ => h2 l r c⟩

end GreedyStuck
