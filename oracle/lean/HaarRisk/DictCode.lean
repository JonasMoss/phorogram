module

public import HaarRisk.DictBase
import Mathlib.Tactic

/-! # A finite code for trees from a local dictionary

At each interval, label its permitted cuts injectively by elements of Fin q.
A preorder traversal writes one symbol per node, reserving a separate symbol
for leaves. A reader knows the current interval before reading its cut label.
Thus the dictionary may vary arbitrarily with the interval. -/

noncomputable section
namespace OracleCount.HaarRisk

namespace DictCode

variable {q : ℕ} {D : ℝ → ℝ → Finset ℝ}
    (label : ∀ l r, ↥(D l r) ↪ Fin q)

private def word (l r : ℝ) : Tree → List (Option (Fin q))
  | .leaf => [none]
  | .split t L R =>
    (if h : t ∈ D l r then some (label l r ⟨t,h⟩) else none) ::
      (word l t L ++ word t r R)

/-- Decoding a prefix recovers both the tree and the unconsumed suffix. -/
private theorem prefix_unique {l r : ℝ} {T U : Tree}
    (ht : T.Allowed D l r) (hu : U.Allowed D l r)
    {a b : List (Option (Fin q))}
    (h : word label l r T ++ a = word label l r U ++ b) : T = U ∧ a = b := by
  induction T generalizing l r U a b with
  | leaf =>
    cases U with
    | leaf => simpa [word] using h
    | split t L R =>
      rw [Tree.Allowed] at hu
      simp [word,hu.1] at h
  | split t L R ih jh =>
    rw [Tree.Allowed] at ht
    cases U with
    | leaf => simp [word,ht.1] at h
    | split u A B =>
      rw [Tree.Allowed] at hu
      simp only [word,dite_eq_left ht.1,dite_eq_left hu.1,List.cons_append,List.append_assoc,
        List.cons.injEq,Option.some.injEq] at h
      have he : t = u := congrArg Subtype.val ((label l r).injective h.1)
      subst u
      obtain ⟨rfl,h'⟩ := ih ht.2.1 hu.2.1 h.2
      obtain ⟨rfl,rfl⟩ := jh ht.2.2 hu.2.2 h'
      exact ⟨rfl,rfl⟩

private theorem length {η l r : ℝ} {T : Tree} (hv : T.Valid η l r) :
    (word label l r T).length + 1 = 2 * (T.bins l r).card := by
  induction T generalizing l r with
  | leaf => simp [word,Tree.bins]
  | split t L R ih jh =>
    rw [hv.bins_card]
    rw [Tree.Valid] at hv
    have h₁ := ih hv.2.2.2.2.1
    have h₂ := jh hv.2.2.2.2.2
    simp only [word,List.length_cons,List.length_append]
    omega

private def decode (w : List (Option (Fin q))) : Bins := by
  classical
  exact if h : ∃ T : Tree, T.Allowed D 0 1 ∧ ∃ a, word label 0 1 T ++ a = w then
    h.choose.bins 0 1 else ∅

private theorem decode_word {T : Tree} (ht : T.Allowed D 0 1) (a : List (Option (Fin q))) :
    decode label (word label 0 1 T ++ a) = T.bins 0 1 := by
  unfold decode
  split
  · rename_i h
    obtain ⟨hu,b,hb⟩ := h.choose_spec
    rw [(prefix_unique label hu ht hb).1]
  · rename_i h
    exact (h ⟨T,ht,a,rfl⟩).elim

end DictCode

namespace DictCode

variable {q : ℕ} {D : ℝ → ℝ → Finset ℝ}

/-- The cut labels alone use one fewer symbol than the number of leaves. -/
private theorem label_count (label : ∀ l r, ↥(D l r) ↪ Fin q)
    {η l r : ℝ} {T : Tree} (ht : T.Allowed D l r) (hv : T.Valid η l r) :
    ((word label l r T).filter Option.isSome).length + 1 = (T.bins l r).card := by
  induction T generalizing l r with
  | leaf => simp [word,Tree.bins]
  | split t L R ih jh =>
    rw [hv.bins_card]
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at ht
    have h₁ := ih ht.2.1 hv.2.2.2.2.1
    have h₂ := jh ht.2.2 hv.2.2.2.2.2
    simp [word,ht.1,List.filter_append]
    omega

/-- At a split bit, consume one label. A leaf bit consumes none. -/
private def unpack : List Bool → List (Option (Fin q)) → List (Option (Fin q))
  | [], _ => []
  | false :: bs, xs => none :: unpack bs xs
  | true :: bs, x :: xs => x :: unpack bs xs
  | true :: _, [] => []

private theorem unpack_word (w : List (Option (Fin q))) (bs : List Bool)
    (xs : List (Option (Fin q))) :
    unpack (w.map Option.isSome ++ bs) (w.filter Option.isSome ++ xs) = w ++ unpack bs xs := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp [unpack,ih]

end DictCode

/-- Keep the shape and cut labels separate. There are at most 2j shape bits
and j dictionary symbols, so only one log(q+1) term per bin is needed. -/
public theorem dict_code_quant (q : ℕ) (D : ℝ → ℝ → Finset ℝ)
    (hD : ∀ l r, (D l r).card ≤ q) (j : ℕ) :
    ∃ S : Finset Bins, (S.card:ℝ) ≤ Real.exp (Real.log (4*((q:ℝ)+1))*j) ∧
      ∀ T : Tree, T.Allowed D 0 1 → ∀ η : ℝ, T.Valid η 0 1 →
        (T.bins 0 1).card ≤ j → T.bins 0 1 ∈ S := by
  classical
  have he (l r) : Nonempty (↥(D l r) ↪ Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hD l r)
  let label := fun l r => (he l r).some
  let read := fun w : List.Vector Bool (2*j) × List.Vector (Option (Fin q)) j =>
    DictCode.decode label (DictCode.unpack w.1.toList w.2.toList)
  refine ⟨Finset.univ.image read,?_,?_⟩
  · rw [mul_comm _ (j:ℝ),Real.exp_natCast_mul,Real.exp_log (by positivity)]
    refine (Nat.cast_le (α:=ℝ) |>.mpr Finset.card_image_le).trans_eq ?_
    rw [Finset.card_univ,Fintype.card_prod,card_vector,card_vector,Fintype.card_bool,
      Fintype.card_option,Fintype.card_fin,pow_mul,← mul_pow]
    push_cast
    norm_num
  · intro T ht η hv hj
    let w := DictCode.word label 0 1 T
    let bs := List.replicate (2*j - w.length) false
    let xs := List.replicate (j - (w.filter Option.isSome).length) (none : Option (Fin q))
    have hb : (w.map Option.isSome ++ bs).length = 2*j := by
      have hw : w.length + 1 = 2*(T.bins 0 1).card := DictCode.length label hv
      rw [List.length_append,List.length_map,List.length_replicate]
      omega
    have hx : (w.filter Option.isSome ++ xs).length = j := by
      have hw : (w.filter Option.isSome).length + 1 = (T.bins 0 1).card :=
        DictCode.label_count label ht hv
      rw [List.length_append,List.length_replicate]
      omega
    refine Finset.mem_image.mpr ⟨(⟨_,hb⟩,⟨_,hx⟩),Finset.mem_univ _,?_⟩
    simp only [read,List.Vector.toList_mk,DictCode.unpack_word]
    exact DictCode.decode_word label ht _

end OracleCount.HaarRisk
