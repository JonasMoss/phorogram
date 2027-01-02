module
public import Patterns.TemplateWindow
import Mathlib.Tactic

/-! # The finite template criterion for profile equality

Proposition 11 of oracle/notes/split-patterns.md, §8. Occurrence gives
exact visibility. A missing tree is separated at every reachable window,
so the same graft comparison as in Theorem 10 gives uniform strict gain.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Template
open OracleCount.Patterns.Template.Tree Window Set

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern}
  {π : Pattern} {p : ι → Tree π.k} {x : Tree π.k} {P Q : ℝ → ℝ}

private theorem included (add : range T = insert π (range S)) : range S ⊆ range T :=
  add.symm ▸ subset_insert π (range S)

theorem sees_of_occurs (hp : ∀ i, Represents π (p i) (S i))
    (add : range T = insert π (range S)) (all : ∀ x, Occurs p x) : Sees S T := by
  have repr (j : κ) : ∃ t, Represents π t (T j) := by
    have h := mem_range_self (f := T) j
    rw [add] at h
    rcases h with e|⟨i,e⟩
    · rw [e]
      exact ⟨_,represents_base π⟩
    · rw [← e]
      exact ⟨_,hp i⟩
  choose d hd using repr
  intro u δ hδ
  obtain ⟨x,_,hx⟩ := expand hd u
  obtain ⟨y,hy,part⟩ := all x
  obtain ⟨t,ht⟩ := contract hp hy
  obtain ⟨l,r,hl,hr,he⟩ := place_part π part
  refine ⟨l,r,t,hl,hr,?_⟩
  rw [← marks_eq (ht l r),he,marks_eq (hx 0 1)]
  exact ⟨fun z hz => ⟨z,hz,by simpa⟩,fun z hz => ⟨z,hz,by simpa⟩⟩

/-- A different old tree may stop above the chosen window. In that
case it shows just the leaf, which is always an occurrence. -/
theorem missing_separated (hp : ∀ i, Represents π (p i) (S i)) (miss : ¬ Occurs p x) :
    ∃ σ > (0:ℝ), ∀ L a s, 0 ≤ a → a+s ≤ L → 0 < s → Reach S 0 L a (a+s) →
      ∀ t : PTree S, ¬ Match ((draw π x).marks 0 1)
        (clipMarks (t.marks ((0-a)/s) ((L-a)/s))) σ := by
  obtain ⟨σ,hs,uniq⟩ := isolated π x zero_lt_one
  refine ⟨σ,hs,?_⟩
  intro L a s ha hb hpos path t hit
  have addr : Reach (base π) ((0-a)/s) ((L-a)/s) 0 1 := by
    convert affine_path (expand_path hp path) (-a/s) (1/s) using 1 <;>
      field_simp <;> ring
  have hlr : (0-a)/s < (L-a)/s := (div_lt_div_iff_of_pos_right hpos).mpr (by linarith)
  obtain ⟨y,hy,he⟩ := expand hp t
  obtain ⟨z,hz,eq⟩ := extract addr hlr y
  rw [← marks_eq (he _ _),eq] at hit
  apply miss
  rw [uniq z σ le_rfl hit]
  rcases hz with rfl|part
  · exact ⟨leaf,.leaf,self_part _⟩
  · exact ⟨y,hy,part⟩

variable [Finite ι] [Nonempty ι] [Finite κ]

theorem missing_gain (hp : ∀ i, Represents π (p i) (S i))
    (add : range T = insert π (range S)) (miss : ¬ Occurs p x)
    (hP : Profile S P) (hQ : Profile T Q) :
    ∃ k > (0:ℝ), ∀ t, Q t ≤ P t - k := by
  obtain ⟨u,hu⟩ := draw_in (show π ∈ range T by rw [add]; exact mem_insert _ _) x
  obtain ⟨σ,hσ,sep⟩ := missing_separated hp miss
  rw [← marks_eq (hu 0 1)] at sep
  obtain ⟨η,hη,hf⟩ := exists_fine S
  obtain ⟨A,_,ε,he,δ,hd,g,hg,h⟩ := forces_at hσ sep hf hη
  obtain ⟨q,hq,trial⟩ := trials_of_forces hf.pos hη he hd h
  exact ⟨q*g/24,by positivity,profile_gain (included add) hP hQ hg hq trial⟩

variable [Nonempty κ]

/-- Proposition 11. The same positive saving works at every phase. -/
theorem criterion (hp : ∀ i, Represents π (p i) (S i))
    (add : range T = insert π (range S)) (hP : Profile S P) (hQ : Profile T Q) :
    (P = Q ↔ ∀ x, Occurs p x) ∧
    (¬ (∀ x, Occurs p x) → ∃ k > (0:ℝ), ∀ t, Q t ≤ P t - k) := by
  have gain : ¬ (∀ x, Occurs p x) → ∃ k > (0:ℝ), ∀ t, Q t ≤ P t - k := by
    intro h
    obtain ⟨x,hx⟩ := not_forall.mp h
    exact missing_gain hp add hx hP hQ
  refine ⟨⟨?_,fun h => profile_eq (included add) (sees_of_occurs hp add h) hP hQ⟩,gain⟩
  intro e
  by_contra h
  obtain ⟨k,hk,hg⟩ := gain h
  subst Q
  linarith [hg 0]

omit [Finite ι] in
/-- The executable decision returns true exactly for equality and
false exactly for uniform gain. The profiles exist for both menus. -/
theorem decision [Fintype ι] (hp : ∀ i, Represents π (p i) (S i))
    (add : range T = insert π (range S)) :
    ∃ P Q, Profile S P ∧ Profile T Q ∧
      (complete p = true ↔ P = Q) ∧
      (complete p = false ↔ ∃ k > (0:ℝ), ∀ t, Q t ≤ P t - k) := by
  obtain ⟨P,hP,_⟩ := exists_profile S
  obtain ⟨Q,hQ,_⟩ := exists_profile T
  obtain ⟨eq,gain⟩ := criterion hp add hP hQ
  have ok := complete_iff (fun i => (hp i).nontrivial)
  refine ⟨P,Q,hP,hQ,ok.trans eq.symm,?_⟩
  rw [← Bool.not_eq_true,ok,← eq]
  constructor
  · exact fun h => gain (fun all => h (eq.mpr all))
  · rintro ⟨k,hk,hg⟩ rfl
    linarith [hg 0]

#print axioms criterion
#print axioms decision

end OracleCount.Patterns.Template
