module
public import Patterns.TemplateCells
import Mathlib.Tactic

/-! # Windows at nodes of the base tree

See oracle/notes/split-patterns.md, §8. At such a window another tree on
the same root contributes either a whole subtree or just the endpoints.
Each fixed finite tree is isolated among trees on the same root.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Template
open OracleCount.Patterns.Template.Tree Window Set

variable {ι : Type} {S : ι → Pattern} {i : ι} {c : Fin (S i).k → PTree S}
  {π : Pattern} {x y : Tree π.k} {l r a b z δ : ℝ}

theorem in_root (t : PTree S) (hlr : l < r) (h : z ∈ t.marks l r) : z ∈ Icc l r := by
  rcases h with rfl|rfl|⟨e,he,rfl|rfl⟩
  · exact ⟨le_rfl,hlr.le⟩
  · exact ⟨hlr.le,le_rfl⟩
  · obtain ⟨ha,hb,hc⟩ := t.inside hlr he
    exact ⟨ha,hb.le.trans hc⟩
  · obtain ⟨ha,hb,hc⟩ := t.inside hlr he
    exact ⟨ha.trans hb.le,hc⟩

theorem child_mark (hlr : l < r) (j : Fin (S i).k)
    (hz : z ∈ Icc ((S i).knot l r j) ((S i).knot l r (j+1)))
    (h : z ∈ (PTree.node i c).marks l r) :
    z ∈ (c j).marks ((S i).knot l r j) ((S i).knot l r (j+1)) := by
  rcases hz.2.eq_or_lt with e|e
  · exact Or.inr (Or.inl e)
  obtain ⟨u,hu,h₁,h₂⟩ := (c j).cover (show z ∈ Ico _ _ from ⟨hz.1,e⟩)
  have h₃ := (PTree.node i c).gap hlr (PTree.mem_node j hu) h
  exact Or.inr (Or.inr ⟨u,hu,Or.inl (le_antisymm (h₃.resolve_right h₂.not_ge) h₁)⟩)

theorem clip_child (c : Fin (S i).k → PTree S) (j : Fin (S i).k) (hlr : l < r)
    (ha : (S i).knot l r j ≤ 0) (hb : 1 ≤ (S i).knot l r (j+1)) :
    clipMarks ((PTree.node i c).marks l r) =
      clipMarks ((c j).marks ((S i).knot l r j) ((S i).knot l r (j+1))) := by
  ext z
  simp only [clipMarks,mem_ofPred_eq]
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun hz => ?_))
  exact ⟨child_mark hlr j ⟨ha.trans hz.1,hz.2.trans hb⟩,fun h => PTree.marks_child j h⟩

theorem clip_self (t : PTree S) : clipMarks (t.marks 0 1) = t.marks 0 1 := by
  ext z
  constructor
  · rintro (h|h|⟨_,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact h
  · exact fun h => Or.inr (Or.inr ⟨t.marks_in h,h⟩)

theorem clip_leaf (π : Pattern) (ha : l ≤ 0) (hb : 1 ≤ r) :
    clipMarks ((draw π leaf).marks l r) = (draw π leaf).marks 0 1 := by
  ext z
  change z = 0 ∨ z = 1 ∨ z ∈ Icc (0:ℝ) 1 ∧ z ∈ (draw π leaf).marks l r ↔ _
  constructor
  · rintro (h|h|⟨hz,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    rcases (draw π leaf).gap (ha.trans_lt (zero_lt_one.trans_le hb))
        (e := (l,r)) (Finset.mem_singleton_self _) h with h'|h'
    · exact Or.inl (le_antisymm (h'.trans ha) hz.1)
    · exact Or.inr (Or.inl (le_antisymm hz.2 (hb.trans h')))
  · intro h
    exact ((draw π leaf).gap zero_lt_one (e := (0,1)) (Finset.mem_singleton_self _) h).elim
      (fun e => Or.inl (le_antisymm e ((draw π leaf).marks_in h).1))
      (fun e => Or.inr (Or.inl (le_antisymm ((draw π leaf).marks_in h).2 e)))

theorem extract (h : Reach (base π) l r 0 1) (hlr : l < r) (y : Tree π.k) :
    ∃ x, (x = leaf ∨ x ∈ y.parts) ∧
      clipMarks ((draw π y).marks l r) = (draw π x).marks 0 1 := by
  generalize e : (0:ℝ) = a at h
  generalize f : (1:ℝ) = b at h
  induction h generalizing y with
  | root =>
    subst_vars
    exact ⟨y,Or.inr (self_part _),clip_self _⟩
  | @down l r a b i j h ih =>
    subst a b
    cases i
    have hj := π.knot_lt hlr j
    obtain ⟨ha,_,hb⟩ := path_bounds h hj
    cases y with
    | leaf =>
      exact ⟨leaf,Or.inl rfl,clip_leaf π ((π.le_knot hlr.le _).trans ha)
        (hb.trans (π.knot_le hlr.le j.isLt))⟩
    | node c =>
      obtain ⟨x,hx,he⟩ := ih hj (c j) rfl rfl
      exact ⟨x,hx.imp_right (child_part j),
        (clip_child (S := base π) (i := ()) (fun k => draw π (c k)) j hlr ha hb).trans he⟩

private theorem parent (π : Pattern) (j : Fin π.k) (hlr : l < r) :
    ∃ a b, a < b ∧ π.knot a b j = l ∧ π.knot a b (j+1) = r := by
  let d := (r-l)/π.p j
  have hd : 0 < d := div_pos (sub_pos.mpr hlr) (π.pos j)
  let a := l-π.cut j*d
  have h : π.knot a (a+d) j = l := by rw [Pattern.knot,add_sub_cancel_left]; exact sub_add_cancel ..
  refine ⟨a,a+d,lt_add_of_pos_right _ hd,h,?_⟩
  have ht := π.knot_diff (l := a) (r := a+d) j
  rw [h,add_sub_cancel_left,mul_div_cancel₀ _ (π.pos j).ne'] at ht
  exact sub_left_injective ht

/-- A rooted occurrence gives an exact unit window, including when
the node is internal to one of the templates. -/
theorem place_part (π : Pattern) {x y : Tree π.k} (h : x ∈ y.parts) :
    ∃ l r, l ≤ (0:ℝ) ∧ 1 ≤ r ∧
      clipMarks ((draw π y).marks l r) = (draw π x).marks 0 1 := by
  have root (t : Tree π.k) := clip_self (draw π t)
  induction y with
  | leaf =>
    simp [Tree.parts] at h
    subst x
    exact ⟨0,1,le_rfl,le_rfl,root _⟩
  | node c ih =>
    simp only [Tree.parts,Finset.mem_insert,Finset.mem_biUnion] at h
    rcases h with rfl|⟨j,_,hj⟩
    · exact ⟨0,1,le_rfl,le_rfl,root _⟩
    obtain ⟨l,r,hl,hr,he⟩ := ih j hj
    obtain ⟨a,b,hab,ha,hb⟩ := parent π j (hl.trans_lt (zero_lt_one.trans_le hr))
    subst l r
    refine ⟨a,b,(π.le_knot hab.le _).trans hl,hr.trans (π.knot_le hab.le j.isLt),?_⟩
    exact (clip_child (S := base π) (i := ()) (fun k => draw π (c k)) j hab hl hr).trans he

/-- A witness outside the child can be replaced by the intervening endpoint. -/
private theorem restrict_hit (hlr : l < r) (j : Fin (S i).k)
    (hz : z ∈ Icc ((S i).knot l r j) ((S i).knot l r (j+1)))
    (hit : ∃ w ∈ (PTree.node i c).marks l r, |w-z| < δ) :
    ∃ w ∈ (c j).marks ((S i).knot l r j) ((S i).knot l r (j+1)), |w-z| < δ := by
  obtain ⟨w,hw,hd⟩ := hit
  rcases le_total w ((S i).knot l r j) with ha|ha
  · exact ⟨_,Or.inl rfl,abs_lt.mpr (by constructor <;> linarith [hz.1,(abs_lt.mp hd).1,
      (abs_lt.mp hd).2])⟩
  rcases le_total ((S i).knot l r (j+1)) w with hb|hb
  · exact ⟨_,Or.inr (Or.inl rfl),abs_lt.mpr (by constructor <;> linarith [hz.2,(abs_lt.mp hd).1,
      (abs_lt.mp hd).2])⟩
  exact ⟨w,child_mark hlr j ⟨ha,hb⟩ hw,hd⟩

theorem child_match {d : Fin (S i).k → PTree S} (hlr : l < r) (j : Fin (S i).k)
    (h : Match ((PTree.node i c).marks l r) ((PTree.node i d).marks l r) δ) :
    Match ((c j).marks ((S i).knot l r j) ((S i).knot l r (j+1)))
      ((d j).marks ((S i).knot l r j) ((S i).knot l r (j+1))) δ := by
  have hc := (S i).knot_lt hlr j
  exact ⟨fun z hz => restrict_hit hlr j (in_root _ hc hz) (h.hit z (PTree.marks_child j hz)),
    fun z hz => restrict_hit hlr j (in_root _ hc hz) (h.only z (PTree.marks_child j hz))⟩

private theorem split_gap (π : Pattern) (hlr : l < r) :
    ∃ ε > (0:ℝ), ∀ c : Fin π.k → Tree π.k, ∀ δ ≤ ε,
      ¬ Match ((draw π (node c)).marks l r) ((draw π leaf).marks l r) δ := by
  let j : Fin π.k := ⟨0,π.kpos⟩
  let z := π.knot l r 1
  have ha : l < z := by simpa only [j,π.knot_zero] using π.knot_lt hlr j
  have hb : z < r := (π.knot_lt hlr ⟨1,π.two⟩).trans_le (π.knot_le hlr.le π.two)
  refine ⟨min (z-l) (r-z),lt_min (sub_pos.mpr ha) (sub_pos.mpr hb),?_⟩
  intro c δ hd h
  have hz : z ∈ (draw π (node c)).marks l r :=
    PTree.marks_child (S := base π) (i := ()) (c := fun k => draw π (c k)) j (Or.inr (Or.inl rfl))
  obtain ⟨w,hw,hw'⟩ := h.hit z hz
  have he : w ≤ l ∨ r ≤ w :=
    (draw π leaf).gap hlr (e := (l,r)) (Finset.mem_singleton_self _) hw
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hw'
  rcases he with e|e <;> linarith [le_min_iff.mp hd]

/-- Isolation is uniform over *all* competitors, of unbounded depth. -/
theorem isolated (π : Pattern) (x : Tree π.k) (hlr : l < r) :
    ∃ ε > (0:ℝ), ∀ y : Tree π.k, ∀ δ ≤ ε,
      Match ((draw π x).marks l r) ((draw π y).marks l r) δ → x = y := by
  induction x generalizing l r with
  | leaf =>
    obtain ⟨ε,he,gap⟩ := split_gap π hlr
    refine ⟨ε,he,?_⟩
    rintro (_|d) δ hd h
    · rfl
    · exact (gap d δ hd ⟨h.only,h.hit⟩).elim
  | node c ih =>
    obtain ⟨ε,he,gap⟩ := split_gap π hlr
    choose σ hs uniq using fun j => ih j (π.knot_lt hlr j)
    obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ σ
      ⟨⟨0,π.kpos⟩,Finset.mem_univ _⟩
    refine ⟨min ε (σ i),lt_min he (hs i),?_⟩
    rintro (_|d) δ hd h
    · exact (gap c δ (le_min_iff.mp hd).1 h).elim
    apply congrArg node
    funext j
    exact uniq j _ δ ((le_min_iff.mp hd).2.trans (hmin j (Finset.mem_univ _)))
      (child_match (S := base π) (i := ()) (c := fun k => draw π (c k))
        (d := fun k => draw π (d k)) hlr j h)

#print axioms isolated
#print axioms place_part
#print axioms extract

end OracleCount.Patterns.Template
