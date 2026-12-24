module

public import HaarRisk.DictBase

/-! Truncate a legal interval tree at the first width at most d. The pruning
depends only on the tree and d, and works simultaneously for all leaf costs
whose increase on each stopped subtree is covered by an additive charge. -/

noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {D : ℝ → ℝ → Finset ℝ} {T : Tree} {η d l r : ℝ}

/-- The same pruning works for all choices of the objective, including
sample-dependent costs. Only the charge needs to be additive. -/
theorem truncate_tree (hη : 0 < η) (hw : η*d ≤ r-l) (hv : T.Valid η l r)
    (ha : T.Allowed D l r) :
    ∃ U : Tree, Prunes U T ∧ U.Valid η l r ∧ U.Allowed D l r ∧
      (∀ e ∈ U.bins l r, η*d ≤ e.2-e.1) ∧
      ∀ c E : ℝ → ℝ → ℝ,
        (∀ a b, l ≤ a → a < b → b ≤ r → 0 ≤ E a b) →
        (∀ a t b, l ≤ a → a < t → t < b → b ≤ r → E a b = E a t + E t b) →
        (∀ (V : Tree) a b, l ≤ a → a < b → b ≤ r → V.Valid η a b → V.Allowed D a b →
          b-a ≤ d → c a b ≤ V.fold (fun _ _ _ => 0) c a b + E a b) →
        U.fold (fun _ _ _ => 0) c l r ≤ T.fold (fun _ _ _ => 0) c l r + E l r := by
  induction T generalizing l r with
  | leaf =>
    exact ⟨.leaf, .stop _, hv, ha, by simpa [Tree.bins] using hw,
      fun _ _ h _ _ => le_add_of_nonneg_right (h l r le_rfl hv.lt le_rfl)⟩
  | split t L R ih jh =>
    by_cases hs : r-l ≤ d
    · exact ⟨.leaf, .stop _, hv.lt, trivial, by simpa [Tree.bins] using hw,
        fun _ _ _ _ h => h _ l r le_rfl hv.lt le_rfl hv ha hs⟩
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at ha
    obtain ⟨hl,hr,hwL,hwR,hL,hR⟩ := hv
    obtain ⟨ht,haL,haR⟩ := ha
    have h := mul_le_mul_of_nonneg_left (le_of_not_ge hs) hη.le
    obtain ⟨A,hpA,hvA,haA,hwA,hcA⟩ := ih (h.trans hwL) hL haL
    obtain ⟨B,hpB,hvB,haB,hwB,hcB⟩ := jh (h.trans hwR) hR haR
    refine ⟨.split t A B, .keep t hpA hpB, ⟨hl,hr,hwL,hwR,hvA,hvB⟩,
      ⟨ht,haA,haB⟩, ?_, fun c E hE hadd hstop => ?_⟩
    · intro e he
      rw [Tree.bins] at he
      exact (Finset.mem_union.mp he).elim (hwA e) (hwB e)
    have left := hcA c E (fun a b u v w => hE a b u v (w.trans hr.le))
      (fun a x b u v w z => hadd a x b u v w (z.trans hr.le))
      (fun V a b u v w => hstop V a b u v (w.trans hr.le))
    have right := hcB c E (fun a b u => hE a b (hl.le.trans u))
      (fun a x b u => hadd a x b (hl.le.trans u))
      (fun V a b u => hstop V a b (hl.le.trans u))
    rw [Tree.fold,Tree.fold,zero_add,zero_add,hadd l t r le_rfl hl hr le_rfl,add_add_add_comm]
    exact add_le_add left right

end OracleCount.HaarRisk
