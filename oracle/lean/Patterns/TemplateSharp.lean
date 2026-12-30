module
public import Patterns.TemplateOrder
import Mathlib.Tactic

/-! # The exact minimum for a menu of templates

See oracle/notes/split-patterns.md, §8, Corollary 12. Count distinct
patterns, with the base split excluded. No arithmetic restriction on
the ordered lengths is needed.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Template
open OracleCount.Patterns.Template.Tree Set
open scoped Classical

/-- Adding the omitted base split to this finite menu of templates
leaves the limiting profile unchanged. -/
def Preserves (π : Pattern) (S : Finset Pattern) : Prop :=
  S.Nonempty ∧ π ∉ S ∧ (∀ Q ∈ S, ∃ x, Represents π x Q) ∧
    ∃ P, Profile (fun i : S => i.val) P ∧ Profile (fun i : (insert π S : Finset Pattern) => i.val) P

private theorem ranges (π : Pattern) (S : Finset Pattern) :
    range (fun i : (insert π S : Finset Pattern) => i.val) =
    insert π (range (fun i : S => i.val)) := by
  ext Q
  simp


theorem Represents.pattern_unique {π Q R : Pattern} {x : Tree π.k}
    (h : Represents π x Q) (g : Represents π x R) : Q = R := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := g
  let f := e.symm.trans d
  have eq (i : Fin Q.k) : cell Q 0 1 i = cell R 0 1 (f i) := by
    simpa [f] using (he (e.symm i)).symm.trans (hd (e.symm i))
  have mono : StrictMono f := by
    intro i j hij
    by_contra! hji
    have lt := (Q.knot_lt zero_lt_one i).trans_le
      (Q.knot_mono zero_le_one (show i.val+1 ≤ j.val from hij))
    have le := R.knot_mono (l := 0) (r := 1) zero_le_one
      (show (f j).val ≤ (f i).val from hji)
    exact lt.not_ge ((congrArg Prod.fst (eq j)).trans_le
      (le.trans_eq (congrArg Prod.fst (eq i)).symm))
  have widths (i : Fin Q.k) : Q.p i = R.p (f i) := by
    have heq := congrArg (fun z : ℝ × ℝ => z.2 - z.1) (eq i)
    simpa only [cell,Pattern.knot_diff,sub_zero,mul_one] using heq
  have size : Q.k = R.k := by simpa using Fintype.card_congr f
  clear eq he hd
  cases Q with
  | mk n u hn hu hsum =>
    cases R with
    | mk m v hm hv gsum =>
      change n = m at size
      subst m
      have iso := Subsingleton.elim (StrictMono.orderIsoOfSurjective f mono f.surjective)
        (OrderIso.refl (Fin n))
      have fix (i : Fin n) : f i = i := DFunLike.congr_fun iso i
      have : u = v := funext fun i => (widths i).trans (congrArg v (fix i))
      subst v
      rfl

theorem Preserves.bound {π : Pattern} {S : Finset Pattern} (h : Preserves π S) :
    2^π.k - 1 ≤ S.card := by
  obtain ⟨hne,omitπ,rep,P,hP,hQ⟩ := h
  have : Nonempty S := hne.to_subtype
  have : Nonempty (insert π S : Finset Pattern) := ⟨⟨π,Finset.mem_insert_self ..⟩⟩
  choose p hp using fun i : S => rep i.val i.property
  have all := (criterion hp (ranges π S) hP hQ).1.mp rfl
  have ho (i : S) : p i ≠ once π.k := by
    intro e
    have hi := hp i
    rw [e] at hi
    exact omitπ (hi.pattern_unique (represents_base π) ▸ i.property)
  simpa using lower (fun i => (hp i).nontrivial) ho all

theorem minimum (π : Pattern) :
    IsLeast {n : ℕ | ∃ S : Finset Pattern, Preserves π S ∧ S.card = n} (2^π.k - 1) := by
  classical
  refine ⟨?_,?_⟩
  · choose Q hQ using fun i : Choice π.k => pattern_exists π (double i) (by simp [double])
    let S := Finset.univ.image Q
    have inject : Function.Injective Q := by
      intro i j e
      exact double_inj ((hQ i).unique (e.symm ▸ hQ j))
    have empty : π ∉ S := by
      intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have g := hQ i
      rw [hi] at g
      exact double_ne i (g.unique (represents_base π))
    let j : Fin π.k := ⟨0,π.kpos⟩
    let a : Choice π.k := ⟨{j},Finset.singleton_nonempty j⟩
    have hne : S.Nonempty := ⟨Q a,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have : Nonempty S := hne.to_subtype
    have : Nonempty (insert π S : Finset Pattern) := ⟨⟨π,Finset.mem_insert_self ..⟩⟩
    have rep (i : S) : ∃ b, Q b = i.val := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp i.property
      exact ⟨j,hj⟩
    choose b hb using rep
    have hp (i : S) : Represents π (double (b i)) i.val := by rw [← hb]; exact hQ _
    have sur : Function.Surjective b := by
      intro i
      exact ⟨⟨Q i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,inject (hb _)⟩
    have all (x : Tree π.k) : Occurs (fun i => double (b i)) x := by
      obtain ⟨y,h,part⟩ := sufficient π.kpos x
      refine ⟨y,?_,part⟩
      clear part
      induction h with
      | leaf => exact .leaf
      | graft i f _ ih =>
        obtain ⟨j,rfl⟩ := sur i
        exact Builds.graft (p := fun i => double (b i)) j f ih
    obtain ⟨P,hP,_⟩ := exists_profile (fun i : S => i.val)
    obtain ⟨R,hR,_⟩ := exists_profile (fun i : (insert π S : Finset Pattern) => i.val)
    have eq := (criterion hp (ranges π S) hP hR).1.mpr all
    subst R
    refine ⟨S,⟨hne,empty,fun q hq => ⟨_,hp ⟨q,hq⟩⟩,P,hP,hR⟩,?_⟩
    rw [show S = Finset.univ.image Q from rfl,Finset.card_image_of_injective _ inject,
      Finset.card_univ,choices_card]
  · rintro _ ⟨S,h,rfl⟩
    exact h.bound

#print axioms minimum

end OracleCount.Patterns.Template
