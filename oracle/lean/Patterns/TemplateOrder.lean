module
public import Patterns.TemplateProfile
public import Patterns.TemplateMinimum
import Mathlib.Tactic

/-! # The pattern of a base tree

See oracle/notes/split-patterns.md, §§5 and 8. Enumerating slots by
their left endpoints gives the ordered piece lengths. The pattern
determines the shape even if pieces have equal lengths.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Template
open OracleCount.Patterns.Template.Tree Set

variable {π Q : Pattern} {x y : Tree π.k} {l r : ℝ}

theorem slot_mem (π : Pattern) (x : Tree π.k) (l r : ℝ) (z : ℝ × ℝ) :
    z ∈ (draw π x).bins l r ↔ ∃ j, slot π x l r j = z := by
  induction x generalizing l r with
  | leaf =>
    simp only [draw,PTree.bins,Finset.mem_singleton]
    exact ⟨fun h => ⟨(),h.symm⟩,by rintro ⟨⟨⟩,h⟩; exact h.symm⟩
  | node c ih =>
    rw [draw,PTree.bins,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,_,hi⟩
      obtain ⟨j,hj⟩ := (ih i _ _).mp hi
      exact ⟨⟨i,j⟩,hj⟩
    · rintro ⟨⟨i,j⟩,hj⟩
      exact ⟨i,Finset.mem_univ _,(ih i _ _).mpr ⟨j,hj⟩⟩

theorem slot_inside (π : Pattern) (x : Tree π.k) (hlr : l < r) (j : x.Slot) :
    l ≤ (slot π x l r j).1 ∧ (slot π x l r j).1 < (slot π x l r j).2 ∧
    (slot π x l r j).2 ≤ r :=
  (draw π x).inside hlr ((slot_mem π x l r _).mpr ⟨j,rfl⟩)

theorem start_inj (π : Pattern) (x : Tree π.k) (hlr : l < r) :
    Function.Injective (fun j => (slot π x l r j).1) := by
  induction x generalizing l r with
  | leaf => exact fun _ _ _ => Unit.ext _ _
  | node c ih =>
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    simp only [slot] at h
    obtain ⟨h₁,h₂,h₃⟩ := slot_inside π (c i) (π.knot_lt hlr i) u
    obtain ⟨g₁,g₂,g₃⟩ := slot_inside π (c j) (π.knot_lt hlr j) v
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ((h₂.trans_le (h₃.trans ((π.knot_mono hlr.le
        (show i.val+1 ≤ j.val from lt)).trans g₁))).ne h).elim
    · exact congrArg (Sigma.mk i) (ih i (π.knot_lt hlr i) h)
    · exact ((g₂.trans_le (g₃.trans ((π.knot_mono hlr.le
        (show j.val+1 ≤ i.val from gt)).trans h₁))).ne h.symm).elim

theorem slot_inj (π : Pattern) (x : Tree π.k) :
    Function.Injective (slot π x 0 1) :=
  fun _ _ h => start_inj π x zero_lt_one (congrArg Prod.fst h)

theorem represents_iff : Represents π x Q ↔
    (draw π x).bins 0 1 = (draw Q (once Q.k)).bins 0 1 := by
  have cell_mem (z : ℝ × ℝ) :
      z ∈ (draw Q (once Q.k)).bins 0 1 ↔ ∃ j, cell Q 0 1 j = z := by
    rw [slot_mem]
    exact ⟨by rintro ⟨⟨j,_⟩,h⟩; exact ⟨j,h⟩,by rintro ⟨j,h⟩; exact ⟨⟨j,()⟩,h⟩⟩
  have inj : Function.Injective (cell Q 0 1) := by
    intro i j e
    have eq := slot_inj Q (once Q.k) (a₁ := ⟨i,()⟩) (a₂ := ⟨j,()⟩) e
    exact congrArg Sigma.fst eq
  constructor
  · rintro ⟨e,he⟩
    ext z
    rw [slot_mem,cell_mem]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨e j,(he j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨e.symm j,by rw [he,e.apply_symm_apply]⟩
  · intro eq
    have h (i : x.Slot) : ∃ j, cell Q 0 1 j = slot π x 0 1 i := by
      rw [← cell_mem,← eq,slot_mem]
      exact ⟨i,rfl⟩
    choose f hf using h
    have bij : Function.Bijective f := by
      constructor
      · intro i j e
        exact slot_inj π x (by rw [← hf,← hf,e])
      · intro j
        obtain ⟨i,hi⟩ := (slot_mem π x 0 1 (cell Q 0 1 j)).mp
          (by rw [eq,cell_mem]; exact ⟨j,rfl⟩)
        exact ⟨i,inj ((hf i).trans hi)⟩
    exact ⟨Equiv.ofBijective f bij,fun i => (hf i).symm⟩

theorem Represents.unique (h : Represents π x Q) (g : Represents π y Q) : x = y := by
  obtain ⟨δ,hd,uniq⟩ := isolated π x zero_lt_one
  apply uniq y δ le_rfl
  rw [marks_eq ((represents_iff.mp h).trans (represents_iff.mp g).symm)]
  exact ⟨fun z hz => ⟨z,hz,by simpa⟩,fun z hz => ⟨z,hz,by simpa⟩⟩

@[instance_reducible] def slotCount {k : ℕ} : (x : Tree k) → Fintype x.Slot
  | leaf => inferInstanceAs (Fintype Unit)
  | node c =>
    letI (j : Fin k) : Fintype (c j).Slot := slotCount (c j)
    inferInstanceAs (Fintype (Σ j, (c j).Slot))

attribute [local instance] slotCount

theorem slot_sum (π : Pattern) (x : Tree π.k) (l r : ℝ) (g : ℝ → ℝ) :
    ∑ j, (g (slot π x l r j).2 - g (slot π x l r j).1) = g r - g l := by
  induction x generalizing l r with
  | leaf =>
    change ∑ _ : Unit, (g r - g l) = _
    simp
  | node c ih =>
    let (j : Fin π.k) : Fintype (c j).Slot := slotCount (c j)
    change ∑ j : Σ i, (c i).Slot, (g (slot π (node c) l r j).2 - g (slot π (node c) l r j).1) = _
    rw [Fintype.sum_sigma]
    simp only [slot,ih]
    simpa only [← Fin.sum_univ_eq_sum_range,π.knot_top,π.knot_zero] using
      Finset.sum_range_sub (fun i => g (π.knot l r i)) π.k

private theorem inhabited_slot (π : Pattern) (x : Tree π.k) : Nonempty x.Slot := by
  induction x with
  | leaf => exact ⟨()⟩
  | node c ih =>
    let i : Fin π.k := ⟨0,π.kpos⟩
    exact ⟨⟨i,(ih i).some⟩⟩

theorem pattern_exists (π : Pattern) (x : Tree π.k) (hx : x ≠ leaf) :
    ∃ Q, Represents π x Q := by
  classical
  have two : 2 ≤ Fintype.card x.Slot := by
    cases x with
    | leaf => contradiction
    | node c =>
      let f : Fin π.k → (node c).Slot := fun i => ⟨i,(inhabited_slot π (c i)).some⟩
      have hi : Function.Injective f := fun _ _ h => congrArg Sigma.fst h
      exact π.two.trans (by simpa using Fintype.card_le_of_injective f hi)
  let n := Fintype.card x.Slot
  let s := slot π x 0 1
  let order := LinearOrder.lift' (fun i => (s i).1) (start_inj π x zero_lt_one)
  let e : Fin n ≃o x.Slot := Fintype.orderIsoFinOfCardEq _ rfl
  let w := fun j : Fin n => (s (e j)).2 - (s (e j)).1
  have total : ∑ j, w j = 1 := by
    rw [show ∑ j, w j = ∑ j, ((s j).2 - (s j).1) from
      e.toEquiv.sum_comp (fun j => (s j).2 - (s j).1)]
    simpa [s] using slot_sum π x 0 1 id
  let Q : Pattern := ⟨n,w,two,fun j => sub_pos.mpr (slot_inside π x zero_lt_one (e j)).2.1,total⟩
  have left (j : Fin n) : Q.cut j = (s (e j)).1 := by
    let z := (s (e j)).1
    have h := slot_inside π x zero_lt_one (e j)
    have hz : 0 ≤ z := h.1
    have hz' : z ≤ 1 := h.2.1.le.trans h.2.2
    have eq := slot_sum π x 0 1 (fun t => min t z)
    rw [min_eq_right hz',min_eq_left hz,sub_zero] at eq
    change (∑ i : Fin n with i.val < j.val, w i) = z
    rw [Finset.sum_filter,← eq,← e.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw := slot_inside π x zero_lt_one (e i)
    by_cases hij : i.val < j.val
    · have lt : (s (e i)).1 < (s (e j)).1 := e.strictMono (show i < j from hij)
      have hi : s (e i) ∈ (draw π x).bins 0 1 := (slot_mem ..).mpr ⟨_,rfl⟩
      have hj : s (e j) ∈ (draw π x).bins 0 1 := (slot_mem ..).mpr ⟨_,rfl⟩
      have le : (s (e i)).2 ≤ z := ((draw π x).gap zero_lt_one hi
        (x := z) (Or.inr (Or.inr ⟨_,hj,Or.inl rfl⟩))).resolve_left lt.not_ge
      change (if i.val < j.val then w i else 0) = min (s (e i)).2 z - min (s (e i)).1 z
      rw [ite_eq_left hij,min_eq_left le,min_eq_left lt.le]
    · have le : z ≤ (s (e i)).1 := e.monotone (show j ≤ i from le_of_not_gt hij)
      change (if i.val < j.val then w i else 0) = min (s (e i)).2 z - min (s (e i)).1 z
      rw [ite_eq_right hij,min_eq_right (le.trans hw.2.1.le),min_eq_right le,sub_self]
  refine ⟨Q,e.symm.toEquiv,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  change s (e j) = cell Q 0 1 (e.symm (e j))
  rw [e.symm_apply_apply,cell,Pattern.knot,Pattern.knot,Q.cut_succ,left]
  change s (e j) = (_,0 + ((s (e j)).1 + w j)*(1-0))
  simp [w]

#print axioms pattern_exists
#print axioms Represents.unique

end OracleCount.Patterns.Template
