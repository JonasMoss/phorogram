module
public import Patterns.WindowCheap
import Mathlib.Tactic

/-! # Place the target on a branch of a near minimizer

See oracle/notes/split-patterns.md, section 7.2. A near minimizer
cannot stop at a long leaf containing the center. Follow that point
to the first node of width at most one. All siblings see exactly the
same path and offers can only improve.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

variable {k : ℝ}

theorem inactive (hx : center n - 1 ≤ r) : ¬ Active n l r := by
  rintro ⟨j,hj,_,h⟩
  have : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  unfold center at *
  linarith

theorem offer_same (hlr : l < r) (he : ∀ x ∈ Icc l r, v x = w x) :
    offer u n v l r = offer u n w l r := by
  have eq (x y) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
      bill 1 v x y = bill 1 w x y := by rw [bill,bill,he x hx,he y hy]
  have h (e) (h : e ∈ u.bins l r) : bill 1 v e.1 e.2 = bill 1 w e.1 e.2 := by
    obtain ⟨h₁,h₂,h₃⟩ := u.inside hlr h
    exact eq _ _ ⟨h₁,h₂.le.trans h₃⟩ ⟨h₁.trans h₂.le,h₃⟩
  have hf := le_antisymm (u.fold_order (f := bill 1 v) (g := bill 1 w)
    (fun e he => (h e he).le)) (u.fold_order (fun e he => (h e he).ge))
  simp only [offer,hf,eq l r ⟨le_rfl,hlr.le⟩ ⟨hlr.le,le_rfl⟩]

theorem same_outside (hlr : l < r) (he : ∀ x ∈ Icc l r, v x = w x) (t : PTree S) :
    stage S u n v l r ≤ t.fold (offer u n w) l r := by
  apply (stage_le t).trans
  apply t.fold_order
  intro e h
  obtain ⟨h₁,h₂,h₃⟩ := t.inside hlr h
  exact (offer_same h₂ (fun x hx => he x ⟨h₁.trans hx.1,hx.2.trans h₃⟩)).le

private theorem short_leaf (hcheap : Cheap S u n η k w) (hk : k ≤ 1/24)
    (hη : η ≤ 1) (hlr : l < r) (t : PTree S)
    (ht : t.fold (offer u n w) l r < stage S u n w l r + 1/24)
    {e : ℝ × ℝ} (he : e ∈ t.bins l r) (hc : center n ∈ Ico e.1 e.2) :
    e.2-e.1 ≤ 1 := by
  by_contra! h
  have hdiff := t.fold_raise (f := stage S u n w) (g := offer u n w)
    (fun _ _ => stage_le .leaf) he
  have size := hcheap _ _ (hη.trans h.le) (by linarith [hc.1]) (by linarith [hc.2])
  have hi : ¬ Active n e.1 e.2 := inactive (by linarith [hc.2])
  rw [offer,ite_eq_right hi,raw w (t.inside hlr he).2.1] at hdiff
  have hd : 1 ≤ (e.2-e.1)^3 := one_le_pow₀ h.le
  have hi' := stage_graft (u := u) (w := w) (n := n) (l := l) (r := r) t
  linarith only [ht,hi',hd,hdiff,size,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ (e.2-e.1)^3),
    div_nonneg (sq_nonneg (w e.2-w e.1)) (by linarith : 0 ≤ e.2-e.1)]

/-- Follow any finite sequence of child choices in this menu. -/
inductive Reach (S : ι → Pattern) : ℝ → ℝ → ℝ → ℝ → Prop
  | root (l r : ℝ) : Reach S l r l r
  | down {l r a b : ℝ} (i : ι) (j : Fin (S i).k)
      (h : Reach S ((S i).knot l r j) ((S i).knot l r (j+1)) a b) :
      Reach S l r a b

private theorem descend (hf : Fine S η) (t : PTree S)
    (hc : center n ∈ Ico l r) (hη : η ≤ r-l)
    (hs : ∀ e ∈ t.bins l r, center n ∈ Ico e.1 e.2 → e.2-e.1 ≤ 1) :
    ∃ a b : ℝ, l ≤ a ∧ b ≤ r ∧ a ≤ center n ∧ center n ≤ b ∧ η ≤ b-a ∧ b-a ≤ 1 ∧
      Reach S l r a b ∧ ∀ v, (∀ x, x ≤ a ∨ b ≤ x → v x = w x) →
        stage S u (n+1) v l r ≤ t.fold (offer u n w) l r + u.fold (bill 1 v) a b := by
  induction t generalizing l r with
  | leaf =>
    have hw : r-l ≤ 1 := hs (l,r) (by simp [PTree.bins]) hc
    have ha : Active (n+1) l r := ⟨n,by omega,by linarith [hc.2],by linarith [hc.1]⟩
    refine ⟨l,r,le_rfl,le_rfl,hc.1,hc.2.le,hη,hw,.root _ _,fun v _ => ?_⟩
    apply (stage_le .leaf).trans
    rw [PTree.fold,offer,ite_eq_left ha]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (fold_offer_nonneg .leaf))
  | node i d ih =>
    by_cases h : r-l ≤ 1
    · have ha : Active (n+1) l r := ⟨n,by omega,by linarith [hc.2],by linarith [hc.1]⟩
      refine ⟨l,r,le_rfl,le_rfl,hc.1,hc.2.le,hη,h,.root _ _,fun v _ => ?_⟩
      apply (stage_le .leaf).trans
      rw [PTree.fold,offer,ite_eq_left ha]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (fold_offer_nonneg _))
    have hlr := hc.1.trans_lt hc.2
    obtain ⟨j,hj⟩ := (S i).piece_at hc
    have hw : η ≤ (S i).knot l r (j+1) - (S i).knot l r j := by
      rw [Pattern.knot_diff]
      exact (hf.le _ _).trans (le_mul_of_one_le_right ((S i).pos _).le (le_of_not_ge h))
    obtain ⟨a,b,hl,hr,ha,hb,hm,hw',addr,hgood⟩ := ih j hj hw
      (fun e he => hs e (PTree.mem_node j he))
    refine ⟨a,b,((S i).le_knot hlr.le _).trans hl,
      hr.trans ((S i).knot_le hlr.le j.isLt),ha,hb,hm,hw',.down i j addr,?_⟩
    intro v hv
    refine (stage_cut i).trans ?_
    rw [PTree.fold,← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => (d k).fold (offer u n w)
        ((S i).knot l r k) ((S i).knot l r (k+1))) (Finset.mem_univ j),add_right_comm]
    refine add_le_add (hgood v hv) (Finset.sum_le_sum fun k hk => ?_)
    apply stage_decr.trans
    apply same_outside ((S i).knot_lt hlr k)
    intro x hx
    apply hv
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hlt|hlt
    · exact Or.inl (hx.2.trans (((S i).knot_mono hlr.le
        (show k.val+1 ≤ j.val from hlt)).trans hl))
    · exact Or.inr (hr.trans (((S i).knot_mono hlr.le
        (show j.val+1 ≤ k.val from hlt)).trans hx.1))

theorem place_at (hf : Fine S η) (hη : η ≤ 1)
    (hcheap : Cheap S u n η k w) (hk : k ≤ 1/24)
    (hL : 12*((n:ℝ)+1) ≤ L) (hg : 0 < g) :
    ∃ a s : ℝ, a ≤ center n ∧ center n ≤ a+s ∧ η ≤ s ∧ s ≤ 1 ∧
      Reach S 0 L a (a+s) ∧ ∀ v, (∀ x, x ≤ a ∨ a+s ≤ x → v x = w x) →
        stage S u (n+1) v 0 L ≤ stage S u n w 0 L + g + u.fold (bill 1 v) a (a+s) := by
  have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hc : center n ∈ Ico 0 L := by unfold center; constructor <;> linarith
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt (show stage S u n w 0 L <
    stage S u n w 0 L + min g (1/24) from lt_add_of_pos_right _ (lt_min hg (by norm_num)))
  obtain ⟨a,b,_,_,ha,hb,hm,hw,addr,hgood⟩ := descend (u := u) (w := w) hf t hc (by linarith)
    (fun _ he => short_leaf hcheap hk hη (hc.1.trans_lt hc.2) t
      (ht.trans_le (add_le_add le_rfl (min_le_right _ _))) he)
  refine ⟨a,b-a,ha,by linarith,hm,hw,?_⟩
  rw [add_sub_cancel]
  refine ⟨addr,?_⟩
  exact fun v hv => (hgood v hv).trans (add_le_add
    (ht.le.trans (add_le_add le_rfl (min_le_left _ _))) le_rfl)

theorem place (hf : Fine S η) (hη : η ≤ 1)
    (hcheap : Cheap S u n η k w) (hk : k ≤ 1/24)
    (hL : 12*((n:ℝ)+1) ≤ L) (hg : 0 < g) :
    ∃ a s : ℝ, a ≤ center n ∧ center n ≤ a+s ∧ η ≤ s ∧ s ≤ 1 ∧
      ∀ v, (∀ x, x ≤ a ∨ a+s ≤ x → v x = w x) →
        stage S u (n+1) v 0 L ≤ stage S u n w 0 L + g + u.fold (bill 1 v) a (a+s) := by
  obtain ⟨a,s,ha,hb,hs,hs',_,upper⟩ := place_at hf hη hcheap hk hL hg
  exact ⟨a,s,ha,hb,hs,hs',upper⟩

#print axioms place

end OracleCount.Patterns.Window
