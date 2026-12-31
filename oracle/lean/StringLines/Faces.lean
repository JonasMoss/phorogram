module

public import StringSlope.Blocks

/-! # The mean number of faces of a convex minorant

Lemma 1 of `oracle/notes/string-pilot-samples.md`, as an upper bound. U is a list of m different
labels with weights d. For an ordering a ++ b ++ c of U the block b is a `Face` if it is good and
the path of the other labels, seen from a line with the slope of b, is highest between a and c.
These are the blocks between neighbouring vertices of the convex minorant.

`face_count`: over all orderings of U, the number of faces with a mean in A is at most the sum over
j of 1/j times the number of orderings whose first j labels have a mean in A. So for gaps in random
order the mean number of faces is at most ∑ (1/j) P(mean of the first j gaps in A). Nothing is
assumed on A. In particular no logarithm of m appears when A is short. -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope

variable {α : Type*} [DecidableEq α] {d : α → ℝ} {U : List α} {A : Set ℝ} {j : ℕ}

/-- The height of the path l after i steps above a line with slope μ. -/
def lift (d : α → ℝ) (μ : ℝ) (l : List α) (i : ℕ) : ℝ := wt d (l.take i) - i * μ

/-- b is a face of the ordering a ++ b ++ c. -/
def Face (d : α → ℝ) (p : List α × List α × List α) : Prop :=
  Good d p.2.1 ∧ ∀ i ≤ (p.1 ++ p.2.2).length,
    lift d (mean d p.2.1) (p.1 ++ p.2.2) i ≤ lift d (mean d p.2.1) (p.1 ++ p.2.2) p.1.length

/-- The faces of all orderings of U that have j labels and a mean in A. -/
def faces (d : α → ℝ) (U : List α) (A : Set ℝ) (j : ℕ) : Set (List α × List α × List α) :=
  {p | (p.1 ++ p.2.1 ++ p.2.2).Perm U ∧ Face d p ∧ mean d p.2.1 ∈ A ∧ p.2.1.length = j}

/-- The orderings of U whose first j labels have a mean in A. -/
def starts (d : α → ℝ) (U : List α) (A : Set ℝ) (j : ℕ) : Set (List α) :=
  {l | l.Perm U ∧ mean d (l.take j) ∈ A}

omit [DecidableEq α] in
theorem perms_finite (U : List α) : {l : List α | l.Perm U}.Finite := by
  classical
  exact (U.permutations.toFinset.finite_toSet).subset fun l hl => by simpa using hl

/-- Two labelled parts without a common label do not have the same mean. -/
theorem Generic.mean_ne (hg : Generic d U) {b e : List α} (hb : b ≠ []) (he : e ≠ [])
    (hn : (b ++ e).Nodup) (hU : b ++ e ⊆ U) : wt d e ≠ e.length * mean d b := by
  intro h
  have hbn := hn.sublist (List.sublist_append_left b e)
  have hl : (0:ℝ) < b.length := by exact_mod_cast List.length_pos_iff.mpr hb
  have h4 : wt d b = b.length * mean d b := by rw [mean]; field_simp
  have hc : 0 < e.length := List.length_pos_iff.mpr he
  refine hg b.toFinset (b ++ e).toFinset ?_ ?_ ?_ ?_
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun h0 => ?_⟩
    · rw [List.mem_toFinset] at hx ⊢; exact List.mem_append_left _ hx
    · have := congrArg Finset.card h0
      rw [List.toFinset_card_of_nodup hbn, List.toFinset_card_of_nodup hn, List.length_append] at this
      omega
  · rw [← Finset.card_pos, List.toFinset_card_of_nodup hbn]; exact List.length_pos_iff.mpr hb
  · exact fun x hx => List.mem_toFinset.mpr (hU (List.mem_toFinset.mp hx))
  · rw [← wt_toFinset hbn, ← wt_toFinset hn, List.toFinset_card_of_nodup hbn,
      List.toFinset_card_of_nodup hn, List.length_append, wt_append, h]
    push_cast
    linear_combination (e.length : ℝ) * h4

/-- There is only one place for the block b. -/
theorem place_unique (hU : U.Nodup) (hg : Generic d U) {a a' b c c' : List α}
    (hp : (a ++ b ++ c).Perm U) (h : Face d (a, b, c)) (h' : Face d (a', b, c'))
    (e : a ++ c = a' ++ c') : a = a' ∧ c = c' := by
  suffices hl : a.length = a'.length from List.append_inj e hl
  by_contra hne
  wlog hlt : a.length < a'.length generalizing a a' c c'
  · refine this ?_ h' h e.symm (Ne.symm hne) (by omega)
    have h1 : (a' ++ b ++ c').Perm (b ++ (a' ++ c')) := by
      rw [List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _
    have h2 : (a ++ b ++ c).Perm (b ++ (a ++ c)) := by
      rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
    exact (h1.trans (by rw [← e])).trans (h2.symm.trans hp)
  have hle : a'.length ≤ (a ++ c).length := by rw [e]; simp
  have h1 := h.2 a'.length hle
  have h2 := h'.2 a.length (by simp only; rw [← e]; simp)
  simp only [← e] at h1 h2
  -- the labels between the two places
  set t := (a ++ c).take a'.length with ht
  have h3 : t = a ++ t.drop a.length := by
    conv_lhs => rw [← List.take_append_drop a.length t]
    rw [ht, List.take_take, min_eq_left hlt.le, List.take_left' rfl]
  set f := t.drop a.length
  have hfl : f.length = a'.length - a.length := by
    simp only [f, List.length_drop, t, List.length_take, min_eq_left hle]
  have h4 : wt d t = wt d a + wt d f := by conv_lhs => rw [h3, wt_append]
  have h5 : lift d (mean d b) (a ++ c) a.length = wt d a - a.length * mean d b := by
    rw [lift, List.take_left' rfl]
  have h6 : lift d (mean d b) (a ++ c) a'.length = wt d t - a'.length * mean d b := rfl
  rw [h5, h6, h4] at h1 h2
  have h7 : wt d f = f.length * mean d b := by
    rw [hfl, Nat.cast_sub hlt.le]; linarith
  have hs : f.Sublist c := by
    have : t.Sublist (a ++ c) := List.take_sublist _ _
    rw [h3] at this
    exact (List.append_sublist_append_left a).mp this
  have hbf : (b ++ f).Sublist (a ++ b ++ c) := by
    rw [List.append_assoc]
    exact (hs.append_left b).trans (List.sublist_append_right _ _)
  exact Generic.mean_ne hg h.1.1 (List.length_pos_iff.mp (by omega))
    ((hp.nodup_iff.mpr hU).sublist hbf) (fun x hx => hp.subset (hbf.subset hx)) h7

/-- A block and one of its rotations are both good only if they are equal. -/
theorem rotate_unique {b b' : List α} (hg : Generic d U) (hn : b.Nodup) (hU : b ⊆ U)
    (h : Good d b) (h' : Good d b') {r r' : ℕ} (hr : r < b.length) (hr' : r' < b.length)
    (hl : b'.length = b.length) (e : b.rotate r = b'.rotate r') : b = b' ∧ r = r' := by
  have e5 : b' = b.rotate ((r + (b.length - r')) % b.length) := by
    have := congrArg (fun l => l.rotate (b.length - r')) e
    simp only [List.rotate_rotate] at this
    rw [Nat.add_sub_cancel' hr'.le] at this
    rw [List.rotate_mod, this, ← hl, List.rotate_length]
  have h0 := h.rotate hn hU hg (i := (r + (b.length - r')) % b.length)
    (Nat.mod_lt _ (by omega)) (by rw [← e5]; exact h')
  rw [h0, List.rotate_zero] at e5
  refine ⟨e5.symm, ?_⟩
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
  have h1 : 0 < k := by by_contra h; simp at h; subst h; omega
  have h2 : k < 2 := by
    by_contra h; have := Nat.mul_le_mul_left b.length (not_lt.mp h); omega
  have h3 : k = 1 := by omega
  rw [h3, mul_one] at hk
  omega

omit [DecidableEq α] in
theorem faces_finite (d : α → ℝ) (U : List α) (A : Set ℝ) (j : ℕ) : (faces d U A j).Finite := by
  refine Set.Finite.of_finite_image (f := fun p => (p.1 ++ p.2.1 ++ p.2.2, p.1.length))
    (((perms_finite U).prod (Set.finite_Iic U.length)).subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨hp.1, ?_⟩
    have := hp.1.length_eq
    simp only [List.length_append] at this
    simp only [Set.mem_Iic]; omega
  · rintro ⟨a, b, c⟩ hp ⟨a', b', c'⟩ hq e
    simp only [Prod.mk.injEq, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e.1 e.2
    obtain ⟨e3, e4⟩ := List.append_inj e2 (hp.2.2.2.trans hq.2.2.2.symm)
    rw [e1, e3, e4]

/-- **The faces with j labels**: j times their number is at most the number of orderings whose first
j labels have a mean in A. -/
theorem faces_card (hU : U.Nodup) (hg : Generic d U) (A : Set ℝ) (j : ℕ) :
    j * (faces d U A j).ncard ≤ (starts d U A j).ncard := by
  have e : j * (faces d U A j).ncard = ((Set.Iio j) ×ˢ faces d U A j).ncard := by
    rw [Set.ncard_prod, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  rw [e]
  refine Set.ncard_le_ncard_of_injOn (fun q => q.2.2.1.rotate q.1 ++ (q.2.1 ++ q.2.2.2)) ?_ ?_
    ((perms_finite U).subset fun l hl => hl.1)
  · rintro ⟨r, a, b, c⟩ ⟨-, h1, h2, h3, h4⟩
    refine ⟨?_, ?_⟩
    · refine ((List.rotate_perm b r).append_right _).trans (List.Perm.trans ?_ h1)
      dsimp only
      rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
    · dsimp only at h4 h3 ⊢
      rw [List.take_left' (by rw [List.length_rotate, h4]), mean_perm (List.rotate_perm b r)]
      exact h3
  · rintro ⟨r, a, b, c⟩ ⟨hr, h1, h2, h3, h4⟩ ⟨r', a', b', c'⟩ ⟨hr', h1', h2', h3', h4'⟩ e
    dsimp only [Set.mem_Iio] at e h1 h2 h3 h4 h1' h2' h3' h4' hr hr'
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [h4, h4'])
    have hs : b.Sublist (a ++ b ++ c) :=
      (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    obtain ⟨rfl, rfl⟩ := rotate_unique hg ((h1.nodup_iff.mpr hU).sublist hs)
      (fun x hx => h1.subset (hs.subset hx)) h2.1 h2'.1 (h4 ▸ hr) (h4 ▸ hr') (h4'.trans h4.symm) e1
    obtain ⟨rfl, rfl⟩ := place_unique hU hg h1 h2 h2' e2
    rfl

/-- The number of faces of the ordering l with a mean in A. -/
def faceNum (d : α → ℝ) (A : Set ℝ) (l : List α) : ℕ :=
  {p : List α × List α × List α | p.1 ++ p.2.1 ++ p.2.2 = l ∧ Face d p ∧ mean d p.2.1 ∈ A}.ncard

/-- **The mean number of faces with a mean in A**, summed over the orderings of U. -/
theorem face_count (hU : U.Nodup) (hg : Generic d U) (A : Set ℝ) :
    ∑ l ∈ U.permutations.toFinset, (faceNum d A l : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 U.length, (1:ℝ)/j * (starts d U A j).ncard := by
  classical
  let F (j : ℕ) := (faces_finite d U A j).toFinset
  let T := (Finset.Icc 1 U.length).biUnion F
  have hT (p : List α × List α × List α) : p ∈ T ↔
      (p.1 ++ p.2.1 ++ p.2.2).Perm U ∧ Face d p ∧ mean d p.2.1 ∈ A := by
    simp only [T, F, Finset.mem_biUnion, Set.Finite.mem_toFinset, faces, Set.mem_ofPred_eq,
      Finset.mem_Icc]
    constructor
    · rintro ⟨j, -, h1, h2, h3, -⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨_, ⟨List.length_pos_iff.mpr h2.1.1, ?_⟩, h1, h2, h3, rfl⟩
      rw [← h1.length_eq]; simp only [List.length_append]; omega
  have h1 (l) (hl : l ∈ U.permutations.toFinset) : faceNum d A l =
      (T.filter fun p => p.1 ++ p.2.1 ++ p.2.2 = l).card := by
    rw [faceNum, ← Set.ncard_coe_finset]
    congr 1; ext p
    have hl' : l.Perm U := by simpa using hl
    simp only [Finset.coe_filter, hT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨⟨hl', h⟩, rfl⟩
    · rintro ⟨⟨_, h⟩, h0⟩; exact ⟨h0, h⟩
  have h2 : ∑ l ∈ U.permutations.toFinset, faceNum d A l = T.card := by
    rw [Finset.sum_congr rfl h1, ← Finset.card_eq_sum_card_fiberwise]
    intro p hp
    have := ((hT p).mp hp).1
    simpa using this
  have h3 : T.card ≤ ∑ j ∈ Finset.Icc 1 U.length, (faces d U A j).ncard := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Set.ncard_eq_toFinset_card _ (faces_finite d U A j)]
  rw [← Nat.cast_sum, h2]
  refine (Nat.cast_le.mpr h3).trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj0 : (0:ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have h4 : (j:ℝ) * (faces d U A j).ncard ≤ (starts d U A j).ncard := by
    exact_mod_cast faces_card hU hg A j
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hj0]; linarith

end OracleCount.StringLines
