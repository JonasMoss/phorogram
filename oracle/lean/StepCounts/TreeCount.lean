module

public import StepCounts.MapTrees
public import StepCounts.BlockCells
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Blocks of cells and trees of maps have the same counts. Both the assignments of n labels to n
cells and the maps of n points to themselves number n^n, and both are sums, over all ways to share
out the labels, of a product over the parts. Such a sum determines the factor for a part by
induction on its size. So there are as many trees with a root on k points as assignments of
k labels to k cells that meet only at the end. -/

open Finset Function
noncomputable section
@[expose] public section
namespace OracleCount
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r n : ℕ}

/-- Number of labels in each part. -/
def sizes (b : ι → Fin r) (i : Fin r) : ℕ := Fintype.card {x // b x = i}

open Classical in
/-- A set with r points has r! lists, any other set has none. -/
theorem lists_card (g : ι → ι) :
    #{a : Fin r → ι | Lists g a} = if #(roots g) = r then r.factorial else 0 := by
  have e : {a : Fin r → ι // Lists g a} ≃ (Fin r ≃ roots g) :=
    { toFun := fun a => Equiv.ofBijective (fun i => ⟨a.1 i, (a.2.2 _).2 ⟨i, rfl⟩⟩)
        ⟨fun i j h => a.2.1 (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
          obtain ⟨i, hi⟩ := (a.2.2 x).1 hx; exact ⟨i, Subtype.ext hi⟩⟩
      invFun := fun s => ⟨fun i => s i, Subtype.val_injective.comp s.injective, fun x =>
        ⟨fun hx => ⟨s.symm ⟨x, hx⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (s i).2⟩⟩
      left_inv := fun a => rfl
      right_inv := fun s => by ext i; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  split_ifs with h
  · rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [h])), Fintype.card_fin]
  · refine Fintype.card_eq_zero_iff.2 ⟨fun s => h ?_⟩
    have := Fintype.card_congr s
    simpa using this.symm

open Classical in
/-- Sum over the ways to share out the points among the trees. -/
theorem listed_card (Q : (Fin r → ℕ) → Prop) :
    ∑ g : ι → ι, #{a : Fin r → ι | Lists g a ∧ Q fun i => #(tree g (a i))} =
      r.factorial * ∑ b : ι → Fin r with Q (sizes b), ∏ i, rooted {x // b x = i} := by
  have h1 : ∑ g : ι → ι, #{a : Fin r → ι | Lists g a ∧ Q fun i => #(tree g (a i))} =
      #{p : (ι → ι) × (Fin r → ι) | Lists p.1 p.2 ∧ Q fun i => #(tree p.1 (p.2 i))} := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [h1, mul_sum, sum_congr rfl fun b _ => (labels_card b).symm, ← card_biUnion]
  · congr 1
    ext ⟨g, a⟩
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    have hs {b} (hl : Labels g a b) : (fun i => #(tree g (a i))) = sizes b := by
      funext i; rw [hl.tree_eq, sizes, Fintype.card_subtype]
    constructor
    · rintro ⟨h, hq⟩
      obtain ⟨b, hb, _⟩ := exists_labels h
      exact ⟨b, hs hb ▸ hq, hb⟩
    · rintro ⟨b, hq, hb⟩
      exact ⟨hb.lists, (hs hb).symm ▸ hq⟩
  · intro b _ c _ hbc
    rw [Function.onFun, disjoint_left]
    rintro ⟨g, a⟩ h1 h2
    have h1 : Labels g a b := (mem_filter.1 h1).2
    exact hbc ((exists_labels h1.lists).unique h1 (mem_filter.1 h2).2)

/-- The maps with r trees. -/
theorem maps_card : #{g : ι → ι | #(roots g) = r} =
    ∑ b : ι → Fin r, ∏ i, rooted {x // b x = i} := by
  classical
  have h := listed_card (ι := ι) (r := r) fun _ => True
  simp only [and_true, lists_card, filter_true] at h
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left r.factorial_pos h

open Classical in
/-- Sum over the ways to share out the labels among the blocks. -/
theorem blocked_card (Q : (Fin r → ℕ) → Prop) :
    #{c ∈ cells ι (Fintype.card ι) | ∃ b : ι → Fin r, Blocks c b ∧ Q (sizes b)} =
      ∑ b : ι → Fin r with Q (sizes b), ∏ i, once {x // b x = i} := by
  rw [sum_congr rfl fun b _ => (blocks_card b).symm, ← card_biUnion]
  · congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨hc, b, hb, hq⟩; exact ⟨b, hq, hc, hb⟩
    · rintro ⟨b, hq, hc, hb⟩; exact ⟨hc, b, hb, hq⟩
  · intro b _ c _ hbc
    rw [Function.onFun, disjoint_left]
    intro d h1 h2
    exact hbc ((mem_filter.1 h1).2.unique (mem_filter.1 h2).2)

/-- The assignments with r meetings. -/
theorem cells_blocks_card : exactly ι (Fintype.card ι) r =
    ∑ b : ι → Fin r, ∏ i, once {x // b x = i} := by
  classical
  have h := blocked_card (ι := ι) (r := r) fun _ => True
  simp only [and_true, filter_true] at h
  rw [← h, exactly]
  congr 1
  refine filter_congr fun c hc => ⟨fun h => exists_blocks hc h, fun ⟨b, hb⟩ => hb.card⟩

omit [DecidableEq ι] in
theorem roots_le (g : ι → ι) : #(roots g) ≤ Fintype.card ι := card_le_univ _

/-- **Trees and blocks.** There are as many trees with a root on a finite set as assignments that
meet only at the end. -/
theorem rooted_eq_once : ∀ n, ∀ (κ : Type*) [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
    rooted κ = once κ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro κ _ _ hn
  have empty (α : Type _) [Fintype α] [DecidableEq α] (h : Fintype.card α = 0) :
      rooted α = 0 ∧ once α = 0 := by
    constructor
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ hg => ?_)
      have := roots_le g; omega
    · rw [once, h]; exact exactly_eq_zero zero_lt_one
  have other (r : ℕ) (hr : r ≠ 1) : #{g : κ → κ | #(roots g) = r} = exactly κ (Fintype.card κ) r := by
    rw [maps_card, cells_blocks_card]
    refine sum_congr rfl fun b _ => ?_
    by_cases hall : ∀ i, Fintype.card {x // b x = i} < n
    · exact prod_congr rfl fun i _ => ih _ (hall i) _ rfl
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : ∀ x, b x = i := by
        have h2 : #{x | b x = i} = #(univ : Finset κ) := by
          rw [← Fintype.card_subtype, card_univ]
          exact le_antisymm (Fintype.card_subtype_le _) (hn ▸ hi)
        exact fun x => (filter_card_eq h2 x (mem_univ x))
      have : ∃ j, j ≠ i := by
        by_contra! h
        have h3 : Fintype.card (Fin r) = 1 := Fintype.card_eq_one_iff.2 ⟨i, h⟩
        exact hr (by simpa using h3)
      obtain ⟨j, hj⟩ := this
      have h2 : Fintype.card {x // b x = j} = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨fun y => hj (y.2.symm.trans (h1 y))⟩
      rw [prod_eq_zero (mem_univ j) (empty _ h2).1, prod_eq_zero (mem_univ j) (empty _ h2).2]
  have h1 : ∑ r ∈ range (n + 1), #{g : κ → κ | #(roots g) = r} = n ^ n := by
    rw [← card_eq_sum_card_fiberwise (s := (univ : Finset (κ → κ))) fun g _ => by
      simpa using Nat.lt_succ_of_le (hn ▸ roots_le g)]
    rw [card_univ, Fintype.card_fun, hn]
  have h2 : ∑ r ∈ range (n + 1), exactly κ (Fintype.card κ) r = n ^ n := by
    unfold exactly
    rw [← card_eq_sum_card_fiberwise (s := cells κ (Fintype.card κ)) fun c _ => by
      simpa using Nat.lt_succ_of_le (hn ▸ meetTimes_card_le (c := c) (Fintype.card κ))]
    rw [card_cells, hn]
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · rw [(empty κ hn).1, (empty κ hn).2]
  have hm : 1 ∈ range (n + 1) := mem_range.2 (by omega)
  rw [← add_sum_erase _ _ hm] at h1 h2
  rw [sum_congr rfl fun r hr => other r (ne_of_mem_erase hr)] at h1
  exact Nat.add_right_cancel (h1.trans h2.symm)

/-- **Cayley's formula.** There are k^(k-1) trees with a root on k points. -/
theorem rooted_card {κ : Type*} [Fintype κ] [DecidableEq κ] (h : 1 ≤ Fintype.card κ) :
    rooted κ = Fintype.card κ ^ (Fintype.card κ - 1) := by
  rw [rooted_eq_once _ κ rfl, once, exactly_congr (Fintype.equivFin κ)]
  have h1 := (meet_counts (r := 1) le_rfl _ h).2
  have h2 : (Fintype.card κ : ℝ) * abelWeight 1 (Fintype.card κ - 1) =
      (Fintype.card κ : ℝ) ^ (Fintype.card κ - 1) := by
    generalize Fintype.card κ = k at h ⊢
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rcases m with _ | m
    · simp [abelWeight]
    · simp only [abelWeight, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [ite_eq_right (by omega), pow_succ]; push_cast; ring
  rw [Nat.descFactorial_one, Nat.cast_one, h2] at h1
  exact_mod_cast h1

/-- The ways to share out n labels with given sizes. -/
theorem shares_card (k : Fin r → ℕ) (hk : ∑ i, k i = Fintype.card ι) :
    #{b : ι → Fin r | sizes b = k} * ∏ i, (k i).factorial = (Fintype.card ι).factorial := by
  classical
  have h1 : Fintype.card (ι ≃ Σ i, Fin (k i)) = (Fintype.card ι).factorial :=
    Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hk]))
  have h0 := card_eq_sum_card_fiberwise (s := (univ : Finset (ι ≃ Σ i, Fin (k i))))
    (f := fun (e : ι ≃ Σ i, Fin (k i)) x => (e x).1) (t := {b : ι → Fin r | sizes b = k})
    fun e _ => by
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, funext fun i => ?_⟩)
      have : {x // (e x).1 = i} ≃ Fin (k i) := (e.subtypeEquiv fun x => Iff.rfl).trans
        (Equiv.sigmaSubtype i)
      rw [sizes, Fintype.card_congr this, Fintype.card_fin]
  rw [← h1, ← card_univ, h0, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun b hb => ?_
  have hb := (mem_filter.1 hb).2
  have h2 (i) : Fintype.card ({x // b x = i} ≃ Fin (k i)) = (k i).factorial := by
    have h3 : Fintype.card {x // b x = i} = k i := congrFun hb i
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [h3])), h3]
  rw [← prod_congr rfl fun i _ => h2 i, ← Fintype.card_pi, ← card_univ]
  refine card_bij (fun t _ => (Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight t))
    ?_ ?_ ?_
  · intro t _; exact mem_filter.2 ⟨mem_univ _, rfl⟩
  · intro t _ u _ h
    funext i; ext ⟨x, rfl⟩
    have := Equiv.congr_fun h x
    simp only [Equiv.sigmaFiberEquiv, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
      Equiv.sigmaCongrRight_apply, Sigma.mk.injEq, heq_eq_eq, true_and] at this
    exact congrArg Fin.val this
  · intro e he
    have he : (fun x => (e x).1) = b := (mem_filter.1 he).2
    subst he
    refine ⟨fun i => (e.subtypeEquiv fun x => Iff.rfl).trans (Equiv.sigmaSubtype i),
      mem_univ _, ?_⟩
    exact Equiv.ext fun x => rfl

end OracleCount
