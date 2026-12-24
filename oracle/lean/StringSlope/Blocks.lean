module

public import Mathlib

/-! # Runs of blocks in a random order

U is a list of m different labels with weights d. A nonempty block b of labels is `Good` if the
weight of each beginning of b is at most its share. A `Run` of length K in an ordering of U consists
of K consecutive good blocks whose means decrease. These are K consecutive faces of a convex
minorant. `run_count`: at most (m+1) H^K / K! of all orderings contain a run of length K, where
H = 1 + 1/2 + … + 1/m. -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope

variable {α : Type*} [DecidableEq α] {d : α → ℝ} {b c : List α} {U : List α} {K : ℕ}

/-- The weight of a list. -/
def wt (d : α → ℝ) (b : List α) : ℝ := (b.map d).sum

/-- The mean weight. -/
def mean (d : α → ℝ) (b : List α) : ℝ := wt d b / b.length

/-- Every beginning weighs at most its share. -/
def Good (d : α → ℝ) (b : List α) : Prop := b ≠ [] ∧ ∀ i ≤ b.length, wt d (b.take i) ≤ i * mean d b

/-- No proper nonempty part of a set of labels has the mean of the set. -/
def Generic (d : α → ℝ) (U : List α) : Prop :=
  ∀ A B : Finset α, A ⊂ B → A.Nonempty → B ⊆ U.toFinset →
    (B.card : ℝ) * ∑ x ∈ A, d x ≠ A.card * ∑ x ∈ B, d x

omit [DecidableEq α] in
@[simp] theorem wt_append (b c : List α) : wt d (b ++ c) = wt d b + wt d c := by simp [wt]

omit [DecidableEq α] in
theorem wt_perm (h : b.Perm c) : wt d b = wt d c := (h.map d).sum_eq

omit [DecidableEq α] in
theorem mean_perm (h : b.Perm c) : mean d b = mean d c := by
  rw [mean, mean, wt_perm h, h.length_eq]

theorem wt_toFinset (h : b.Nodup) : wt d b = ∑ x ∈ b.toFinset, d x :=
  (List.sum_toFinset d h).symm

/-- **The cycle lemma**: a good block has no other good rotation. -/
theorem Good.rotate (hb : b.Nodup) (hU : b ⊆ U) (hg : Generic d U) (h : Good d b) {i : ℕ}
    (hi : i < b.length) (h' : Good d (b.rotate i)) : i = 0 := by
  by_contra h0
  have e := List.rotate_eq_drop_append_take hi.le
  have h1 := h.2 i hi.le
  have h2 := h'.2 (b.length - i) (by simp)
  rw [mean_perm (List.rotate_perm b i), e, List.take_left' (by simp)] at h2
  have h3 : wt d (b.take i) + wt d (b.drop i) = wt d b := by
    rw [← wt_append, List.take_append_drop]
  have hl : (0:ℝ) < b.length := by exact_mod_cast (by omega : 0 < b.length)
  have h4 : wt d b = b.length * mean d b := by rw [mean]; field_simp
  rw [Nat.cast_sub hi.le] at h2
  have h5 : wt d (b.take i) = i * mean d b := by nlinarith
  have hn : (b.take i).Nodup := hb.sublist (List.take_sublist _ _)
  refine hg (b.take i).toFinset b.toFinset ?_ ?_ ?_ ?_
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun he => ?_⟩
    · rw [List.mem_toFinset] at hx ⊢; exact List.mem_of_mem_take hx
    · have := congrArg Finset.card he
      rw [List.toFinset_card_of_nodup hn, List.toFinset_card_of_nodup hb, List.length_take] at this
      omega
  · rw [← Finset.card_pos, List.toFinset_card_of_nodup hn, List.length_take]; omega
  · exact fun x hx => List.mem_toFinset.mpr (hU (List.mem_toFinset.mp hx))
  · rw [← wt_toFinset hn, ← wt_toFinset hb, List.toFinset_card_of_nodup hn,
      List.toFinset_card_of_nodup hb, List.length_take, min_eq_left hi.le, h5, h4]
    ring

/-- A beginning, K blocks and an end. -/
abbrev Cut (α : Type*) (K : ℕ) := List α × (Fin K → List α) × List α

/-- The whole list. -/
def Cut.all (p : Cut α K) : List α := p.1 ++ (List.ofFn p.2.1).flatten ++ p.2.2

/-- The lengths. -/
def Cut.len (p : Cut α K) : ℕ × (Fin K → ℕ) := (p.1.length, fun j => (p.2.1 j).length)

omit [DecidableEq α] in
theorem flatten_ofFn_perm (b : Fin K → List α) (τ : Equiv.Perm (Fin K)) :
    (List.ofFn (b ∘ τ)).flatten.Perm (List.ofFn b).flatten :=
  (Equiv.Perm.ofFn_comp_perm τ b).flatten

omit [DecidableEq α] in
theorem flatten_ofFn_congr : ∀ {K : ℕ} {b c : Fin K → List α}, (∀ j, (b j).Perm (c j)) →
    (List.ofFn b).flatten.Perm (List.ofFn c).flatten
  | 0, _, _, _ => by simp
  | K+1, b, c, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
    exact (h 0).append (flatten_ofFn_congr fun j => h j.succ)

omit [DecidableEq α] in
theorem flatten_ofFn_inj : ∀ {K : ℕ} {b c : Fin K → List α}, (∀ j, (b j).length = (c j).length) →
    ∀ s t, (List.ofFn b).flatten ++ s = (List.ofFn c).flatten ++ t → b = c ∧ s = t
  | 0, b, c, _, s, t, e => ⟨funext fun j => j.elim0, by simpa using e⟩
  | K+1, b, c, h, s, t, e => by
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (h 0)
    obtain ⟨e3, e4⟩ := flatten_ofFn_inj (fun j => h j.succ) s t e2
    refine ⟨funext fun j => ?_, e4⟩
    refine Fin.cases e1 (fun i => congrFun e3 i) j

omit [DecidableEq α] in
/-- The list and the lengths determine the cut. -/
theorem Cut.ext_all {p q : Cut α K} (h : p.all = q.all) (hl : p.len = q.len) : p = q := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  simp only [Cut.all, Cut.len, Prod.mk.injEq, List.append_assoc] at h hl
  obtain ⟨e1, e2⟩ := List.append_inj h hl.1
  obtain ⟨e3, e4⟩ := flatten_ofFn_inj (fun j => congrFun hl.2 j) _ _ e2
  rw [e1, e3, e4]

omit [DecidableEq α] in
theorem Cut.block_sublist (p : Cut α K) (j : Fin K) : (p.2.1 j).Sublist p.all := by
  have h1 : (p.2.1 j).Sublist (List.ofFn p.2.1).flatten :=
    List.sublist_flatten_of_mem (List.mem_ofFn.mpr ⟨j, rfl⟩)
  exact (h1.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)

/-- The cuts of all orderings of U with good blocks. -/
def goodCuts (d : α → ℝ) (U : List α) (K : ℕ) : Set (Cut α K) :=
  {p | p.all.Perm U ∧ ∀ j, Good d (p.2.1 j)}

/-- Those with decreasing means. -/
def runs (d : α → ℝ) (U : List α) (K : ℕ) : Set (Cut α K) :=
  {p ∈ goodCuts d U K | StrictAnti fun j => mean d (p.2.1 j)}

omit [DecidableEq α] in
theorem Cut.len_le {p : Cut α K} (h : p.all.Perm U) :
    p.1.length ≤ U.length ∧ ∀ j, (p.2.1 j).length ≤ U.length := by
  rw [← h.length_eq]
  exact ⟨((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).length_le,
    fun j => (p.block_sublist j).length_le⟩

theorem goodCuts_finite (d : α → ℝ) (U : List α) (K : ℕ) : (goodCuts d U K).Finite := by
  have h1 : ((U.permutations.toFinset : Set (List α)) ×ˢ
      ((Set.Iic U.length) ×ˢ (Set.univ.pi fun _ : Fin K => Set.Iic U.length))).Finite :=
    (Finset.finite_toSet _).prod ((Set.finite_Iic _).prod (Set.Finite.pi fun _ => Set.finite_Iic _))
  refine Set.Finite.of_finite_image (f := fun p : Cut α K => (p.all, p.len)) (h1.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨by simpa using hp.1, (Cut.len_le hp.1).1, fun j _ => (Cut.len_le hp.1).2 j⟩
  · intro p _ q _ e
    exact Cut.ext_all (Prod.ext_iff.mp e).1 (Prod.ext_iff.mp e).2

/-- Permuting the blocks of the runs gives different good cuts. -/
theorem runs_card (d : α → ℝ) (U : List α) (K : ℕ) :
    K.factorial * (runs d U K).ncard ≤ (goodCuts d U K).ncard := by
  have e : K.factorial * (runs d U K).ncard =
      ((Set.univ : Set (Equiv.Perm (Fin K))) ×ˢ runs d U K).ncard := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
  rw [e]
  refine Set.ncard_le_ncard_of_injOn (fun q => (q.2.1, q.2.2.1 ∘ q.1, q.2.2.2)) ?_ ?_
    (goodCuts_finite d U K)
  · rintro ⟨τ, p⟩ ⟨-, hp⟩
    refine ⟨?_, fun j => hp.1.2 _⟩
    exact (((flatten_ofFn_perm p.2.1 τ).append_left p.1).append_right p.2.2).trans hp.1.1
  · rintro ⟨τ, a, b, c⟩ ⟨-, hp⟩ ⟨τ', a', b', c'⟩ ⟨-, hq⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e2, rfl⟩ := e
    have h1 : StrictAnti fun j => mean d (b j) := hp.2
    have h2 : StrictAnti fun j => mean d (b' j) := hq.2
    have e3 (j) : mean d (b (τ j)) = mean d (b' (τ' j)) := by
      have := congrFun e2 j; simp only [Function.comp] at this; rw [this]
    have h3 : StrictMono (τ'.symm.trans τ) := fun i j hij => by
      have h4 := h2 hij
      simp only at h4
      have h5 := e3 (τ'.symm i)
      have h6 := e3 (τ'.symm j)
      simp only [Equiv.apply_symm_apply] at h5 h6
      rw [← h5, ← h6] at h4
      exact h1.lt_iff_gt.mp h4
    have h4 : τ'.symm.trans τ = Equiv.refl _ := by
      have h7 := Subsingleton.elim (h3.orderIsoOfSurjective _ (Equiv.surjective _)) (OrderIso.refl _)
      ext j
      exact congrArg Fin.val (congrArg (fun g : Fin K ≃o Fin K => g j) h7)
    have h5 : τ = τ' := by
      ext j
      have := congrArg (fun g : Equiv.Perm (Fin K) => g (τ' j)) h4
      simpa using congrArg Fin.val this
    subst h5
    have h6 : b = b' := by
      funext j; have := congrFun e2 (τ.symm j); simpa using this
    rw [h6]

/-- Rotating the blocks: the good cuts with block lengths a are at most m!/∏ a. -/
theorem goodCuts_len_card (hU : U.Nodup) (hg : Generic d U) (a : ℕ × (Fin K → ℕ)) :
    (∏ j, a.2 j) * {p ∈ goodCuts d U K | p.len = a}.ncard ≤ U.length.factorial := by
  set T := {p ∈ goodCuts d U K | p.len = a}
  have hT : T.Finite := (goodCuts_finite d U K).subset fun p hp => hp.1
  have e : (∏ j, a.2 j) * T.ncard =
      ((Set.univ.pi fun j => Set.Iio (a.2 j)) ×ˢ T).ncard := by
    have : (Set.univ.pi fun j => Set.Iio (a.2 j)) =
        ((Fintype.piFinset fun j => Finset.range (a.2 j) : Finset (Fin K → ℕ)) : Set _) := by
      ext r; simp
    rw [Set.ncard_prod, this, Set.ncard_coe_finset, Fintype.card_piFinset]
    simp
  let rot (q : (Fin K → ℕ) × Cut α K) : Cut α K :=
    (q.2.1, fun j => (q.2.2.1 j).rotate (q.1 j), q.2.2.2)
  have hlen (q) : (rot q).len = q.2.len := by simp [rot, Cut.len]
  have hall (q) : (rot q).all.Perm q.2.all :=
    ((flatten_ofFn_congr fun j => List.rotate_perm _ _).append_left _).append_right _
  rw [e, ← List.toFinset_card_of_nodup (List.nodup_permutations U hU) |>.trans
    (List.length_permutations U), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun q => (rot q).all) ?_ ?_ (Finset.finite_toSet _)
  · rintro q ⟨-, hq⟩
    simpa using (hall q).trans hq.1.1
  · rintro q ⟨hr, hq⟩ q' ⟨hr', hq'⟩ e
    have e1 : rot q = rot q' := Cut.ext_all e (by rw [hlen, hlen, hq.2, hq'.2])
    simp only [rot, Prod.mk.injEq] at e1
    obtain ⟨e1, e2, e3⟩ := e1
    have key (j) : q.2.2.1 j = q'.2.2.1 j ∧ q.1 j = q'.1 j := by
      have l1 : (q.2.2.1 j).length = a.2 j := congrFun (Prod.ext_iff.mp hq.2).2 j
      have l2 : (q'.2.2.1 j).length = a.2 j := congrFun (Prod.ext_iff.mp hq'.2).2 j
      have r1 : q.1 j < a.2 j := hr j trivial
      have r2 : q'.1 j < a.2 j := hr' j trivial
      have n1 : (q.2.2.1 j).Nodup := (hq.1.1.nodup_iff.mpr hU).sublist (q.2.block_sublist j)
      have s1 : q.2.2.1 j ⊆ U := fun x hx => hq.1.1.subset ((q.2.block_sublist j).subset hx)
      have e4 := congrFun e2 j
      -- the second block is a rotation of the first
      have e5 : q'.2.2.1 j = (q.2.2.1 j).rotate ((q.1 j + (a.2 j - q'.1 j)) % a.2 j) := by
        have := congrArg (fun l => l.rotate (a.2 j - q'.1 j)) e4
        simp only [List.rotate_rotate] at this
        rw [Nat.add_sub_cancel' r2.le] at this
        conv_rhs => rw [← l1, List.rotate_mod, l1, this, ← l2, List.rotate_length]
      have h0 := (hq.1.2 j).rotate n1 s1 hg (i := (q.1 j + (a.2 j - q'.1 j)) % a.2 j)
        (by rw [l1]; exact Nat.mod_lt _ (by omega)) (by rw [← e5]; exact hq'.1.2 j)
      rw [h0, List.rotate_zero] at e5
      refine ⟨e5.symm, ?_⟩
      have h1 := Nat.dvd_of_mod_eq_zero h0
      have h2 : q.1 j + (a.2 j - q'.1 j) = a.2 j := by
        obtain ⟨k, hk⟩ := h1
        have : k = 1 := by
          have : 0 < k := by by_contra h; simp at h; subst h; omega
          have : k < 2 := by
            by_contra h; have := Nat.mul_le_mul_left (a.2 j) (not_lt.mp h); omega
          omega
        rw [hk, this, mul_one]
      omega
    refine Prod.ext (funext fun j => (key j).2) (Prod.ext e1 (Prod.ext (funext fun j => (key j).1) e3))

/-- The harmonic sum. -/
def harm (m : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 m, (1:ℝ) / i

theorem goodCuts_card (hU : U.Nodup) (hg : Generic d U) :
    ((goodCuts d U K).ncard : ℝ) ≤ U.length.factorial * ((U.length + 1) * harm U.length ^ K) := by
  classical
  set m := U.length
  let I : Finset (ℕ × (Fin K → ℕ)) :=
    Finset.range (m+1) ×ˢ Fintype.piFinset fun _ => Finset.Icc 1 m
  let F := (goodCuts_finite d U K).toFinset
  have hmap : ∀ p ∈ F, p.len ∈ I := fun p hp => by
    have hp' : p ∈ goodCuts d U K := by simpa [F] using hp
    have := Cut.len_le hp'.1
    simp only [I, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨Nat.lt_succ_of_le this.1, fun j =>
      ⟨List.length_pos_iff.mpr (hp'.2 j).1, this.2 j⟩⟩
  have h1 : (goodCuts d U K).ncard = F.card := Set.ncard_eq_toFinset_card _ _
  rw [h1, Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  have h2 : ∀ a ∈ I, (({p ∈ F | p.len = a}.card : ℕ) : ℝ) ≤ m.factorial * ∏ j, (1:ℝ)/a.2 j := by
    intro a ha
    simp only [I, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset, Finset.mem_Icc] at ha
    have h3 := goodCuts_len_card hU hg a
    have h4 : {p ∈ goodCuts d U K | p.len = a}.ncard = {p ∈ F | p.len = a}.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [F]
    rw [h4] at h3
    have h5 : (0:ℝ) < ∏ j, (a.2 j : ℝ) := Finset.prod_pos fun j _ => by exact_mod_cast (ha.2 j).1
    have h6 : (∏ j, (a.2 j : ℝ)) * (({p ∈ F | p.len = a}.card : ℕ) : ℝ) ≤ m.factorial := by
      exact_mod_cast h3
    rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div, le_div_iff₀ h5, mul_comm]
    exact h6
  refine (Finset.sum_le_sum h2).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_range,
    ← Finset.prod_univ_sum (fun _ : Fin K => Finset.Icc 1 m) (fun _ i => (1:ℝ)/i)]
  simp [harm]

/-- **Few orderings contain a run of length K.** -/
theorem run_count (hU : U.Nodup) (hg : Generic d U) :
    ({l | l.Perm U ∧ ∃ p ∈ runs d U K, p.all = l}.ncard : ℝ) ≤
      U.length.factorial * ((U.length + 1) * harm U.length ^ K / K.factorial) := by
  have hf : (runs d U K).Finite := (goodCuts_finite d U K).subset fun p hp => hp.1
  have h1 : {l | l.Perm U ∧ ∃ p ∈ runs d U K, p.all = l}.ncard ≤ (runs d U K).ncard :=
    (Set.ncard_le_ncard (t := Cut.all '' runs d U K) (by rintro l ⟨-, h⟩; exact h) (hf.image _)).trans (Set.ncard_image_le hf)
  have h2 : ((K.factorial : ℝ) * (runs d U K).ncard) ≤ (goodCuts d U K).ncard := by
    exact_mod_cast runs_card d U K
  have h3 : (0:ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  rw [← mul_div_assoc, le_div_iff₀ h3, mul_comm]
  exact ((mul_le_mul_of_nonneg_left (by exact_mod_cast h1) h3.le).trans h2).trans
    (goodCuts_card hU hg)

end OracleCount.StringSlope
