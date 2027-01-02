module
public import Patterns.Cells
import Mathlib.Tactic

/-! # Visibility in an interval

See oracle/notes/split-patterns.md, sections 7 and 7.1.
The old tree can have an arbitrarily large root. Only its marks inside
the window count. Both ends of the window are always added.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns

open Set Real
variable {ι κ : Type*} {S : ι → Pattern} {T : κ → Pattern}

/-- Clip to the closed unit window, adding its two endpoints. -/
def clipMarks (K : Set ℝ) : Set ℝ := {x | x = 0 ∨ x = 1 ∨ x ∈ Icc (0 : ℝ) 1 ∧ x ∈ K}

/-- The two directions of the Hausdorff approximation, with strict error. -/
structure Match (K F : Set ℝ) (δ : ℝ) : Prop where
  hit : ∀ x ∈ K, ∃ y ∈ F, |y-x| < δ
  only : ∀ y ∈ F, ∃ x ∈ K, |x-y| < δ

def Visible (S : ι → Pattern) (K : Set ℝ) : Prop :=
  ∀ δ > 0, ∃ (l r : ℝ) (t : PTree S), l ≤ 0 ∧ 1 ≤ r ∧ Match K (clipMarks (t.marks l r)) δ

def Sees (S : ι → Pattern) (T : κ → Pattern) : Prop :=
  ∀ t : PTree T, Visible S (t.marks 0 1)

/-- An interior leaf remains a single nearby leaf in any accurate approximation.
Many knots are allowed near either end. -/
theorem Match.cell {u : PTree T} {t : PTree S} {l r δ : ℝ}
    (hl : l ≤ 0) (hr : 1 ≤ r)
    (h : Match (u.marks 0 1) (clipMarks (t.marks l r)) δ)
    {e : ℝ × ℝ} (he : e ∈ u.bins 0 1)
    (h₁ : δ < e.1) (h₂ : e.2 + δ < 1) (h₃ : 2*δ < e.2-e.1) :
    ∃ b ∈ t.bins l r, |b.1-e.1| < δ ∧ |b.2-e.2| < δ := by
  obtain ⟨a,ha,da⟩ := h.hit e.1 (Or.inr (Or.inr ⟨e,he,Or.inl rfl⟩))
  obtain ⟨z,hz,dz⟩ := h.hit e.2 (Or.inr (Or.inr ⟨e,he,Or.inr rfl⟩))
  rw [abs_lt] at da dz
  have hδ : 0 < δ := by linarith
  have ha' : a ∈ t.marks l r := by
    rcases ha with h|h|h
    · linarith
    · linarith
    · exact h.2
  have hz' : z ∈ t.marks l r := by
    rcases hz with h|h|h
    · linarith
    · linarith
    · exact h.2
  obtain ⟨b,hb,bl,br⟩ := t.cover
    (show (e.1+e.2)/2 ∈ Ico l r from ⟨by linarith,by linarith⟩)
  have lr : l < r := by linarith
  have al : a ≤ b.1 := (t.gap lr hb ha').resolve_right (by linarith)
  have zr : b.2 ≤ z := (t.gap lr hb hz').resolve_left (by linarith)
  obtain ⟨x,hx,dx⟩ := h.only b.1 (Or.inr (Or.inr
    ⟨⟨by linarith,by linarith⟩,Or.inr (Or.inr ⟨b,hb,Or.inl rfl⟩)⟩))
  obtain ⟨y,hy,dy⟩ := h.only b.2 (Or.inr (Or.inr
    ⟨⟨by linarith,by linarith⟩,Or.inr (Or.inr ⟨b,hb,Or.inr rfl⟩)⟩))
  rw [abs_lt] at dx dy
  have left := (u.gap zero_lt_one he hx).resolve_right (by linarith)
  have right := (u.gap zero_lt_one he hy).resolve_left (by linarith)
  exact ⟨b,hb,abs_lt.mpr ⟨by linarith,by linarith⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩⟩

def delays (S : ι → Pattern) : AddSubgroup ℝ :=
  (AddSubgroup.closure (logSteps S)).topologicalClosure

def margin (e : ℝ × ℝ) : ℝ := min e.1 (min (1-e.2) ((e.2-e.1)/2))

theorem margin_pos {u : PTree T} {e : ℝ × ℝ}
    (he : e ∈ u.bins 0 1) (hl : 0 < e.1) (hr : e.2 < 1) : 0 < margin e :=
  lt_min hl (lt_min (sub_pos.mpr hr) (half_pos (sub_pos.mpr (u.inside zero_lt_one he).2.1)))

theorem Match.length {u : PTree T} {t : PTree S} {l r δ : ℝ}
    (hl : l ≤ 0) (hr : 1 ≤ r)
    (h : Match (u.marks 0 1) (clipMarks (t.marks l r)) δ)
    {e : ℝ × ℝ} (he : e ∈ u.bins 0 1) (hd : δ < margin e) :
    ∃ b ∈ t.bins l r, dist (b.2-b.1) (e.2-e.1) < 2*δ := by
  simp only [margin,lt_min_iff] at hd
  obtain ⟨b,hb,h₁,h₂⟩ := h.cell hl hr he hd.1 (by linarith) (by linarith)
  rw [abs_lt] at h₁ h₂
  exact ⟨b,hb,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩

/-- Ratios of interior lengths cancel the unknown size of the old root. -/
theorem Visible.log_ratio {u : PTree T} (h : Visible S (u.marks 0 1))
    {e f : ℝ × ℝ} (he : e ∈ u.bins 0 1) (hel : 0 < e.1) (her : e.2 < 1)
    (hf : f ∈ u.bins 0 1) (hfl : 0 < f.1) (hfr : f.2 < 1) :
    log (e.2-e.1) - log (f.2-f.1) ∈ delays S := by
  have ep := sub_pos.mpr (u.inside zero_lt_one he).2.1
  have fp := sub_pos.mpr (u.inside zero_lt_one hf).2.1
  have hc : ContinuousAt (fun z : ℝ × ℝ => log z.1 - log z.2) (e.2-e.1,f.2-f.1) :=
    (continuousAt_fst.log ep.ne').sub (continuousAt_snd.log fp.ne')
  change _ ∈ closure (↑(AddSubgroup.closure (logSteps S)) : Set ℝ)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨d,hd,hclose⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨δ,hδ,hsmall⟩ := exists_between (lt_min (half_pos hd)
    (lt_min (margin_pos he hel her) (margin_pos hf hfl hfr)))
  obtain ⟨l,r,t,hl,hr,hm⟩ := h δ hδ
  simp only [lt_min_iff] at hsmall
  obtain ⟨a,ha,h₁⟩ := hm.length hl hr he hsmall.2.1
  obtain ⟨b,hb,h₂⟩ := hm.length hl hr hf hsmall.2.2
  have lr : l < r := by linarith
  refine ⟨log (a.2-a.1) - log (b.2-b.1), ?_, ?_⟩
  · have hh := sub_mem (reach_log t lr ha) (reach_log t lr hb)
    rwa [sub_sub_sub_cancel_right] at hh
  · rw [dist_comm]
    apply hclose (x := (a.2-a.1,b.2-b.1))
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨h₁.trans (by linarith),h₂.trans (by linarith)⟩

/-- The two addresses (first, second) and (second, first) have the same
length and are both interior. Refine just the former once more. -/
theorem one_piece_test (i : κ) (j : Fin (T i).k) :
    ∃ (u : PTree T) (e f : ℝ × ℝ),
      e ∈ u.bins 0 1 ∧ 0 < e.1 ∧ e.2 < 1 ∧
      f ∈ u.bins 0 1 ∧ 0 < f.1 ∧ f.2 < 1 ∧
      e.2-e.1 = (T i).p j * (f.2-f.1) := by
  let Q := T i
  let a : Fin (T i).k := ⟨0,Q.kpos⟩
  let b : Fin (T i).k := ⟨1,Q.two⟩
  have ab : a ≠ b := by simp [a,b]
  let x := Q.knot 0 1 1
  let y := Q.knot 0 1 2
  have hx : 0 < x := by
    have h := Q.knot_lt zero_lt_one a
    simpa [a, Pattern.knot_zero] using h
  have hxy : x < y := Q.knot_lt zero_lt_one b
  have hy : y ≤ 1 := Q.knot_le zero_le_one Q.two
  let l := Q.knot 0 x 1
  let r := Q.knot 0 x 2
  have hl : 0 < l := by
    have h := Q.knot_lt hx a
    simpa [a, Pattern.knot_zero] using h
  have hlr : l < r := Q.knot_lt hx b
  have hr : r < 1 := (Q.knot_le hx.le Q.two).trans_lt (hxy.trans_le hy)
  let e := (Q.knot l r j, Q.knot l r (j+1))
  let f := (Q.knot x y 0, Q.knot x y 1)
  let once : PTree T := .node i fun _ => .leaf
  let twice : PTree T := .node i fun k => if k = b then once else .leaf
  let u : PTree T := .node i fun k => if k = a then twice else once
  refine ⟨u,e,f,?_,hl.trans_le (Q.le_knot hlr.le _),
    (Q.knot_le hlr.le j.isLt).trans_lt hr,?_,hx.trans_le (Q.le_knot hxy.le _),
    (Q.knot_lt hxy b).trans_le ((Q.knot_le hxy.le Q.two).trans hy),?_⟩
  · apply PTree.mem_node (i := i) (c := fun k => if k = a then twice else once) a
    simp only [ite_true]
    change e ∈ twice.bins (Q.knot 0 1 0) x
    rw [Q.knot_zero]
    apply PTree.mem_node (i := i) (c := fun k => if k = b then once else .leaf) b
    simp only [ite_true]
    exact PTree.mem_node (i := i) (c := fun _ => .leaf) j (Finset.mem_singleton_self _)
  · apply PTree.mem_node (i := i) (c := fun k => if k = a then twice else once) b
    simp only [ab.symm,ite_false]
    exact PTree.mem_node (i := i) (c := fun _ => .leaf) a (Finset.mem_singleton_self _)
  · have h₁ : x = Q.p a := by
      have h := Q.knot_diff (l := 0) (r := 1) a
      rw [show a.val = 0 from rfl,Q.knot_zero,sub_zero,sub_zero,mul_one] at h
      exact h
    have h₂ : y-x = Q.p b := by
      simpa only [sub_zero,mul_one] using Q.knot_diff (l := 0) (r := 1) b
    have h₃ : r-l = Q.p b * x := by
      simpa only [sub_zero] using Q.knot_diff (l := 0) (r := x) b
    have h₄ : f.2-f.1 = Q.p a * (y-x) := Q.knot_diff a
    have h₅ : e.2-e.1 = Q.p j * (r-l) := Q.knot_diff j
    rw [h₅,h₄,h₂,h₃,h₁,mul_comm (Q.p b)]

theorem Sees.delay (h : Sees S T) (i : κ) (j : Fin (T i).k) :
    -log ((T i).p j) ∈ delays S := by
  obtain ⟨u,e,f,he,hel,her,hf,hfl,hfr,hwidth⟩ := one_piece_test i j
  have hz := (h u).log_ratio he hel her hf hfl hfr
  have hpos := sub_pos.mpr (u.inside zero_lt_one hf).2.1
  rw [hwidth,log_mul ((T i).pos j).ne' hpos.ne',add_sub_cancel_right] at hz
  exact neg_mem hz

/-- All periods forced by the new menu already lie in the closed old group. -/
theorem Sees.delays_le (h : Sees S T) : delays T ≤ delays S := by
  refine AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).mpr ?_)
    (AddSubgroup.isClosed_topologicalClosure _)
  rintro _ ⟨i,j,rfl⟩
  exact h.delay i j

theorem Sees.periods (h : Sees S T) {P : ℝ → ℝ} (hc : Continuous P)
    (hp : ∀ d ∈ AddSubgroup.closure (logSteps S), Function.Periodic P d)
    {d : ℝ} (hd : d ∈ delays T) : Function.Periodic P d := by
  intro x
  have closed : IsClosed {y | P (x+y) = P x} :=
    isClosed_eq (hc.comp (continuous_const.add continuous_id)) continuous_const
  exact closure_minimal (fun y hy => hp y hy x) closed (h.delays_le hd)

#print axioms Sees.periods
end OracleCount.Patterns
