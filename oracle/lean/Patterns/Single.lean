module
public import Patterns.TemplateOrder
public import Patterns.WindowAverage
import Mathlib.Tactic

/-! # One old split and an arbitrary new partition

See oracle/notes/split-patterns.md, §5. On a common root, sufficiently
close approximation of a fixed finite partition forces exact agreement.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Template
open OracleCount.Patterns.Template.Tree Window Set Grouping Filter
open Real (exp log exp_pos log_exp log_neg tendsto_exp_atTop)
open scoped Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern}
    {π Q : Pattern} {l r : ℝ}

theorem marks_fin (t : PTree S) : (t.marks 0 1).Finite := by
  let F := t.bins 0 1
  refine (((F.finite_toSet.image Prod.fst).union (F.finite_toSet.image Prod.snd)).insert
    1 |>.insert 0).subset ?_
  rintro z (rfl|rfl|⟨e,he,rfl|rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨e,he,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e,he,rfl⟩))

private theorem cut_margin (π : Pattern) (u : PTree T) :
    ∃ δ > (0:ℝ), ∀ a ∈ u.marks 0 1, ∀ b ∈ u.marks 0 1, ∀ j : ℕ, j ≤ π.k →
      ∀ z ∈ u.marks 0 1, |z-π.knot a b j| < δ → π.knot a b j = z := by
  classical
  let K := u.marks 0 1
  have : Finite K := (marks_fin u).to_subtype
  have : Nonempty K := ⟨⟨0,Or.inl rfl⟩⟩
  let D := K × K × Fin (π.k+1) × K
  let d := fun i : D => |i.2.2.2.val - π.knot i.1.val i.2.1.val i.2.2.1.val|
  let f := fun i => if d i = 0 then 1 else d i
  obtain ⟨i,hi⟩ := Finite.exists_min f
  have pos : 0 < f i := by
    unfold f
    split
    · exact one_pos
    · exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm ‹_›)
  refine ⟨_,pos,?_⟩
  intro a ha b hb j hj z hz h
  let t : D := (⟨a,ha⟩,⟨b,hb⟩,⟨j,Nat.lt_succ_of_le hj⟩,⟨z,hz⟩)
  have he : d t = 0 := by
    by_contra hn
    exact h.not_ge ((hi t).trans_eq (ite_eq_right hn))
  exact (sub_eq_zero.mp (abs_eq_zero.mp he)).symm

private theorem contained (π : Pattern) (u : PTree T) {δ : ℝ}
    (margin : ∀ a ∈ u.marks 0 1, ∀ b ∈ u.marks 0 1, ∀ j : ℕ, j ≤ π.k →
      ∀ z ∈ u.marks 0 1, |z-π.knot a b j| < δ → π.knot a b j = z)
    (t : PTree (base π)) (hl : l ∈ u.marks 0 1) (hr : r ∈ u.marks 0 1)
    (near : ∀ z ∈ t.marks l r, ∃ y ∈ u.marks 0 1, |y-z| < δ) :
    t.marks l r ⊆ u.marks 0 1 := by
  induction t generalizing l r with
  | leaf =>
    rintro z (rfl|rfl|⟨e,he,h⟩)
    · exact hl
    · exact hr
    · rw [PTree.bins,Finset.mem_singleton] at he
      subst e
      exact h.elim (fun h => h.symm ▸ hl) (fun h => h.symm ▸ hr)
  | node i c ih =>
    have child (j : Fin π.k) : (c j).marks (π.knot l r j) (π.knot l r (j+1)) ⊆ u.marks 0 1 := by
      have hit := fun z hz => near z (PTree.marks_child (c := c) j hz)
      obtain ⟨a,ha,da⟩ := hit _ (Or.inl rfl)
      obtain ⟨b,hb,db⟩ := hit _ (Or.inr (Or.inl rfl))
      exact ih j ((margin _ hl _ hr _ j.isLt.le a ha da).symm ▸ ha)
        ((margin _ hl _ hr _ j.isLt b hb db).symm ▸ hb) hit
    rintro z (rfl|rfl|⟨e,he,h⟩)
    · exact hl
    · exact hr
    rw [PTree.bins] at he
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
    exact child j (Or.inr (Or.inr ⟨e,hj,h⟩))

theorem bins_of_marks (u : PTree T) (t : PTree S)
    (h : u.marks 0 1 = t.marks 0 1) : u.bins 0 1 = t.bins 0 1 := by
  suffices sub : ∀ {α β : Type} {A : α → Pattern} {B : β → Pattern} (v : PTree A) (w : PTree B),
      v.marks 0 1 = w.marks 0 1 → v.bins 0 1 ⊆ w.bins 0 1 from
    Finset.Subset.antisymm (sub u t h) (sub t u h.symm)
  intro α β A B v w eq e he
  obtain ⟨ha,hb,hc⟩ := v.inside zero_lt_one he
  have left : e.1 ∈ w.marks 0 1 := eq ▸ (show e.1 ∈ v.marks 0 1 from Or.inr (Or.inr ⟨e,he,Or.inl rfl⟩))
  obtain ⟨b,hm,hl⟩ := w.follows left ⟨ha,hb.trans_le hc⟩
  have hr : b.2 ∈ v.marks 0 1 := by rw [eq]; exact Or.inr (Or.inr ⟨b,hm,Or.inr rfl⟩)
  have hu : e.2 ∈ w.marks 0 1 := by rw [← eq]; exact Or.inr (Or.inr ⟨e,he,Or.inr rfl⟩)
  have h₁ := (v.gap zero_lt_one he hr).resolve_left (by linarith [(w.inside zero_lt_one hm).2.1])
  have h₂ := (w.gap zero_lt_one hm hu).resolve_left (by linarith)
  exact (Prod.ext hl (le_antisymm h₂ h₁) : b = e) ▸ hm

theorem exact_root (π : Pattern) (u : PTree T) :
    ∃ δ > (0:ℝ), ∀ t : PTree (base π),
      Match (u.marks 0 1) (t.marks 0 1) δ → t.bins 0 1 = u.bins 0 1 := by
  obtain ⟨δ,hδ,margin⟩ := cut_margin π u
  obtain ⟨m,hm,sep⟩ := u.min_width
  refine ⟨_,lt_min hδ hm,?_⟩
  intro t h
  have sub := contained π u margin t (Or.inl rfl) (Or.inr (Or.inl rfl)) (by
    intro z hz
    obtain ⟨y,hy,hd⟩ := h.only z hz
    exact ⟨y,hy,(lt_min_iff.mp hd).1⟩)
  apply bins_of_marks
  refine Subset.antisymm sub ?_
  intro z hz
  obtain ⟨y,hy,hd⟩ := h.hit z hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_min_iff.mp hd).2
  rcases lt_trichotomy y z with e|rfl|e
  · linarith [u.separated sep (sub hy) hz e]
  · exact hy
  · linarith [u.separated sep hz (sub hy) e]

attribute [local instance] slotCount

private theorem fold_fill (π : Pattern) (q : Tree π.k) (f : q.Slot → Tree π.k)
    (d : Cost) (l r : ℝ) :
    (draw π (q.fill f)).fold d l r =
      ∑ j, (draw π (f j)).fold d (slot π q l r j).1 (slot π q l r j).2 := by
  induction q generalizing l r with
  | leaf =>
    change (draw π (f ())).fold d l r = ∑ j : Unit, (draw π (f j)).fold d l r
    simp
  | node c ih =>
    let (j : Fin π.k) : Fintype (c j).Slot := slotCount (c j)
    rw [Tree.fill,draw,PTree.fold]
    change _ = ∑ j : Σ i, (c i).Slot, (draw π (f j)).fold d
      (slot π (node c) l r j).1 (slot π (node c) l r j).2
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => ih j (fun k => f ⟨j,k⟩) _ _

theorem realize_cost (made : ∀ i, ∃ x, Represents π x (T i)) (t : PTree T) :
    ∃ u : Tree π.k, ∀ d l r, (draw π u).fold d l r = t.fold d l r := by
  induction t with
  | leaf => exact ⟨leaf,fun _ _ _ => rfl⟩
  | node i c ih =>
    choose x hx using ih
    obtain ⟨q,e,he⟩ := made i
    refine ⟨q.fill (fun j => x (e j)),?_⟩
    intro d l r
    rw [fold_fill,PTree.fold]
    simp only [hx,slot_eq he,cell]
    exact e.sum_comp (fun j => (c j).fold d ((T i).knot l r j) ((T i).knot l r (j+1)))

private theorem base_sub (incl : π ∈ range T) : range (base π) ⊆ range T := by
  rintro _ ⟨i,rfl⟩
  exact incl

theorem same_mean (incl : π ∈ range T) (made : ∀ i, ∃ x, Represents π x (T i)) (x : ℝ) :
    average T x = average (base π) x := by
  refine le_antisymm (average_nested (base_sub incl) x) ?_
  refine MeasureTheory.integral_mono (average_int _ _) (average_int _ _) fun W => ?_
  suffices h : optimum (base π) (exp x) (path motion W) ≤ optimum T (exp x) (path motion W) by
    simpa only [optimum_eq _ _ (exp_pos x),log_exp,canonical] using h
  apply le_ciInf
  intro t
  obtain ⟨u,hu⟩ := realize_cost made t
  exact (opt_le (exp_pos x) (draw π u)).trans_eq (hu _ _ _)

/-- The extra pattern alone supplies a margin. All further additions
can only lower the mean. -/
theorem single_gap (incl : π ∈ range T) (extra : Q ∈ range T)
    (miss : ¬ ∃ x, Represents π x Q) :
    ∃ c > (0:ℝ), ∀ x, 24 ≤ exp x → average T x ≤ average (base π) x - c := by
  let U := fun b : Bool => if b then Q else π
  have small : range (base π) ⊆ range U := base_sub ⟨false,rfl⟩
  have sub : range U ⊆ range T := by
    rintro _ ⟨b,rfl⟩
    cases b
    · exact incl
    · exact extra
  obtain ⟨u,hu⟩ := draw_in (T := U) (π := Q) ⟨true,rfl⟩ (once Q.k)
  obtain ⟨σ,hσ,rigid⟩ := exact_root π u
  obtain ⟨η,hη,hf⟩ := exists_fine (base π)
  have sep : ∀ L a s, 0 ≤ a → a+s ≤ L → 0 < s → Reach (base π) 0 L a (a+s) →
      ∀ t : PTree (base π), ¬ Match (u.marks 0 1)
        (clipMarks (t.marks ((0-a)/s) ((L-a)/s))) σ := by
    intro L a s ha hb hs addr t hit
    have path' : Reach (base π) ((0-a)/s) ((L-a)/s) 0 1 := by
      convert affine_path addr (-a/s) (1/s) using 1 <;> field_simp <;> ring
    have lr : (0-a)/s < (L-a)/s := (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
    obtain ⟨y,_,hy⟩ := expand (p := fun _ : Unit => once π.k) (fun _ => represents_base π) t
    obtain ⟨z,_,he⟩ := extract path' lr y
    erw [← marks_eq (hy ((0-a)/s) ((L-a)/s)),he] at hit
    exact miss ⟨z,represents_iff.mpr ((rigid _ hit).trans (hu 0 1))⟩
  obtain ⟨A,_,ε,he,δ,hd,g,hg,h⟩ := forces_at hσ sep hf hη
  obtain ⟨q,hq,trial⟩ := trials_of_forces hf.pos hη he hd h
  refine ⟨q*g/24,by positivity,fun x hx => (average_nested sub x).trans ?_⟩
  rw [average_eq,average_eq]
  exact le_sub_comm.mp (mean_gain small hg hq trial hx)

/-- Theorem 9, including arbitrary enlarged menus with a positive piece floor.
Here the profiles are the Brownian mean profiles of Proposition 6. -/
theorem single (incl : π ∈ range T) {η : ℝ} (hf : Fine T η) :
    ∃ P R, Profile (base π) P ∧ MeanProfile T R ∧
      (P = R ↔ ∀ i, ∃ x, Represents π x (T i)) ∧
      (¬ (∀ i, ∃ x, Represents π x (T i)) → ∃ c > (0:ℝ), ∀ t, R t ≤ P t - c) := by
  obtain ⟨i,hi⟩ := incl
  have : Nonempty κ := ⟨i⟩
  have incl' : π ∈ range T := ⟨i,hi⟩
  obtain ⟨P,hP,_⟩ := exists_profile (base π)
  obtain ⟨R,hR⟩ := mean_exists hf
  have hp := mean_of_profile hP
  let j : Fin π.k := ⟨0,π.kpos⟩
  let d := -log (π.p j)
  have hd : 0 < d := neg_pos.mpr (log_neg (π.pos j) (π.p_lt j))
  have pd : Function.Periodic P d := hp.periods _ (AddSubgroup.subset_closure ⟨(),j,rfl⟩)
  have rd : Function.Periodic R d := by
    apply hR.periods _ (AddSubgroup.subset_closure ⟨i,?_⟩)
    rw [hi]
    exact ⟨j,rfl⟩
  have gain : ¬ (∀ i, ∃ x, Represents π x (T i)) → ∃ c > (0:ℝ), ∀ t, R t ≤ P t - c := by
    intro h
    obtain ⟨k,hk⟩ := not_forall.mp h
    obtain ⟨c,hc,hg⟩ := single_gap incl' (mem_range_self k) hk
    exact ⟨c,hc,hp.compare hR hd pd rd
      ((tendsto_exp_atTop.eventually (eventually_ge_atTop 24)).mono hg)⟩
  refine ⟨P,R,hP,hR,⟨?_,?_⟩,gain⟩
  · intro e
    by_contra h
    obtain ⟨c,hc,hg⟩ := gain h
    subst R
    linarith [hg 0]
  · intro made
    funext t
    have h := same_mean incl' made
    have l := hp.compare hR hd pd rd (c := 0) (.of_forall fun x => by rw [h,sub_zero]) t
    have r := hR.compare hp hd rd pd (c := 0) (.of_forall fun x => by rw [h,sub_zero]) t
    linarith

#print axioms exact_root
#print axioms single_gap
#print axioms single

end OracleCount.Patterns.Template
