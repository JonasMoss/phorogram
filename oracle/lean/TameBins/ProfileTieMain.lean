module

public import TameBins.ProfileTieChain
import Mathlib.Tactic

/-!
# No ties, part 4: for almost all points only one list of counts is best
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile
namespace Tie

variable {x : ℕ → ℝ} {N : ℕ} {lam : ℝ} {P Q : List (ℕ × ℝ)}

/-- **Sign of the force.** A knot of a best row that can move to the right alone has a force
`≥ 0`, and one that can move to the left alone has a force `≤ 0`. -/
theorem Best.sign (hl : 0 < lam) (h : Best lam x N P) {s : ℝ} (h0 : s ≠ x 0) (hN : s ≠ x N) :
    ((∀ p ∈ P, p.2 = s → s < x (p.1 + 1)) → 0 ≤ dcost lam (ind s) N (x N) P) ∧
      ((∀ p ∈ P, p.2 = s → x p.1 < s) → dcost lam (ind s) N (x N) P ≤ 0) := by
  refine ⟨fun hs => h.dcost_nonneg hl (ind_ne h0.symm) (ind_ne hN.symm) fun p hp => ?_,
    fun hs => ?_⟩
  · by_cases e : p.2 = s
    · exact .inr (.inl ⟨by rw [e, ind_self]; exact one_pos, e ▸ hs p hp e⟩)
    · exact .inl (ind_ne e)
  · have := h.dcost_nonneg hl (v := fun t => -ind s t) (by simp [ind_ne h0.symm])
      (by simp [ind_ne hN.symm]) fun p hp => ?_
    · rw [dcost_neg] at this; linarith
    · by_cases e : p.2 = s
      · exact .inr (.inr ⟨by simp [e, ind_self], e ▸ hs p hp e⟩)
      · exact .inl (by simp [ind_ne e])

/-- There is no force away from the points. -/
theorem Best.free (hl : 0 < lam) (h : Best lam x N P) {s : ℝ} (hs : ∀ i ≤ N, s ≠ x i) :
    dcost lam (ind s) N (x N) P = 0 := by
  have h1 := h.sign hl (hs 0 (Nat.zero_le _)) (hs N le_rfl)
  refine le_antisymm (h1.2 fun p hp e => ?_) (h1.1 fun p hp e => ?_) <;> have g := h.1.mem p hp
  · exact lt_of_le_of_ne (e ▸ g.2.1) (hs _ g.1.le).symm
  · exact lt_of_le_of_ne (e ▸ g.2.2.1) (hs _ g.1)

theorem Best.signs (hl : 0 < lam) (hx : ∀ i j, i < j → j ≤ N → x i < x j) (h : Best lam x N P) :
    Signs x (fun s => dcost lam (ind s) N (x N) P) P := by
  intro p hp h0
  have g := h.1.mem p hp
  have h1 := h.sign hl h0 (h.1.lt p hp).ne
  have h2 := hx p.1 (p.1 + 1) (by omega) g.1
  refine ⟨fun e => h1.1 fun q hq e' => ?_, fun e => h1.2 fun q hq e' => ?_⟩ <;>
    rw [h.1.unique q hq p hp e', e] <;> exact h2

/-- **One best list.** Almost surely all best rows have the same counts. -/
theorem ae_nums_eq (hl : 0 < lam) (N : ℕ) : ∀ᵐ x : Fin (N + 1) → ℝ, StrictMono x →
    ∀ P Q, Best lam (pad x) N P → Best lam (pad x) N Q → nums N P = nums N Q := by
  filter_upwards [ae_common hl N, ae_generic hl N] with x hc hg hx P Q hP hQ
  have hx' : ∀ i j, i < j → j ≤ N → pad x i < pad x j := fun i j h h' => by
    rw [pad_eq x h', pad_eq x (h.le.trans h')]; exact hx h
  have h1 (s : ℝ) : dcost lam (ind s) N (pad x N) Q = dcost lam (ind s) N (pad x N) P := by
    by_cases hs : ∃ i ≤ N, s = pad x i
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [pad_eq x hi]
      exact (hc hx P Q hP hQ _).symm
    · push Not at hs
      rw [hP.free hl hs, hQ.free hl hs]
  refine nums_eq (G := fun s => dcost lam (ind s) N (pad x N) P) hl hx' hg (fun s hs => ?_) _ P Q N
    _ le_rfl le_rfl ⟨N, le_rfl, rfl⟩ hP.1 hQ.1 (fun _ _ => rfl) (fun s _ => h1 s) ?_
    (hP.signs hl hx') ?_
  · by_contra! h
    exact hs (hP.free hl h)
  · have h2 := h1 (pad x N)
    rw [dcost_top hP.1, dcost_top hQ.1] at h2
    exact (neg_injective (mul_right_cancel₀ (div_pos (model_pos lam _) hl).ne' h2)).symm
  · have := hQ.signs hl hx'
    simpa only [h1] using this

/-- If all best rows have the same counts, this list is the only best one, with a gap. -/
theorem onlyBest (hl : 0 < lam) (hN : 1 ≤ N) (hx : ∀ i j, i < j → j ≤ N → x i < x j)
    (h : ∀ P Q, Best lam x N P → Best lam x N Q → nums N P = nums N Q) :
    ∃ cs, OnlyBest (model lam) x N cs := by
  have hS := model_strictMono hl
  have hc := model_continuous lam
  have hB := model_steep hl (x 0)
  have one : Row x N (x N) [(0, x 0)] :=
    ⟨hN, hx _ _ hN le_rfl, le_rfl, (hx _ _ one_pos hN).le, rfl, rfl⟩
  obtain ⟨P, p1, -, p3⟩ := exists_best hS hc hB N (x N) (fun _ => True) ⟨_, one, trivial⟩
  have hP : Best lam x N P := ⟨p1, fun Q hQ => p3 Q hQ trivial⟩
  obtain ⟨g, hg, hg'⟩ : ∃ g, 0 < g ∧ ∀ Q, Row x N (x N) Q → nums N Q ≠ nums N P →
      cost (model lam) N (x N) P + g ≤ cost (model lam) N (x N) Q := by
    by_cases he : ∃ Q, Row x N (x N) Q ∧ nums N Q ≠ nums N P
    · obtain ⟨R, r1, r2, r3⟩ := exists_best hS hc hB N (x N) (fun cs => cs ≠ nums N P) he
      refine ⟨cost (model lam) N (x N) R - cost (model lam) N (x N) P, sub_pos.2 ?_,
        fun Q hQ hQ' => by linarith [r3 Q hQ hQ']⟩
      by_contra! hle
      exact r2 (h R P ⟨r1, fun Q hQ => hle.trans (hP.2 Q hQ)⟩ hP)
    · push Not at he
      exact ⟨1, one_pos, fun Q hQ hQ' => absurd (he Q hQ) hQ'⟩
  obtain ⟨a1, a2, a3⟩ := p1.pack (S := model lam) (s := x N) (R := []) le_rfl le_rfl
    (fun h => absurd h (lt_irrefl _)) ⟨rfl, le_rfl⟩
  refine ⟨(nums N P).reverse, _, g, hg, a1, by simpa [counts] using a2, fun Q hQ hne => ?_⟩
  obtain ⟨Q', b1, b2, b3⟩ := exists_row (P := []) hS (model_convex lam) hQ ⟨rfl, rfl⟩ le_rfl
  have := hg' Q' b1 fun e => hne (by rw [← e, b2]; simp [nums])
  rw [a3]
  simp only [packCost, List.map_nil, List.sum_nil, cost] at b3 this ⊢
  linarith

end Tie

/-- **No ties.** For almost all points exactly one list of counts is best in the model. -/
theorem no_tie_goal : NoTieGoal := by
  intro lam hl N hN
  filter_upwards [Tie.ae_nums_eq hl N] with x h hx
  exact Tie.onlyBest hl hN (fun i j a b => by
    rw [Tie.pad_eq x b, Tie.pad_eq x (a.le.trans b)]; exact hx a) (h hx)

end TameBins.Profile
