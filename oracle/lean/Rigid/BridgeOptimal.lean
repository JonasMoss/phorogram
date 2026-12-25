module

public import Rigid.BridgeBins
import Mathlib.Tactic

/-!
# Best histograms are marked minimizers

The part of a best histogram between two knots with left counts is a marked minimizer on this
interval (`winMin_part`), with the same number of occupied bins. So a cut of `CountClt` is a knot of
all best histograms, with its left count (`mem_of_splits`).
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts FreeCuts.Notch
open OracleCount (Bins draw)
open OracleCount.AlmostSure (PartOn)
open OracleCount.CLT (WinMin Splits markCost markOcc markCost_false)

variable {n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {a b c d τ : ℝ} {p q z : Knot}
  {s u m v : List Knot}

open Classical in
/-- The knots of a list that use the right count, if it differs from the left count. -/
def marks (X : Fin n → ℝ) (s : List Knot) (t : ℝ) : Bool :=
  decide ((t, upto X t) ∈ s ∧ upto X t ≠ below X t)

/-- A partition has at most one knot at a place. -/
theorem count_unique (h : IsPartition X s) (hp : p ∈ s) (hq : q ∈ s) (e : p.1 = q.1) : p = q := by
  by_contra hne
  have : Std.Symm fun x y : Knot => x.1 ≠ y.1 := ⟨fun _ _ h => h.symm⟩
  exact ((pairwise h).imp fun h => h.1.ne : s.Pairwise fun x y => x.1 ≠ y.1).forall hp hq hne e

/-- Without ties the marks give the counts of all knots. -/
theorem marks_num (hX : Function.Injective X) (h : IsPartition X s) (hz : z ∈ s) :
    z.2 = markNum X (marks X s) z.1 := by
  obtain ⟨h1, h2⟩ := h.count z hz
  have h3 := upto_le_succ hX z.1
  by_cases hm : (z.1, upto X z.1) ∈ s ∧ upto X z.1 ≠ below X z.1
  · have e := count_unique h hz hm.1 rfl
    rw [markNum, marks, decide_eq_true hm, ite_eq_left rfl]
    exact congrArg Prod.snd e
  · rw [markNum, marks, decide_eq_false hm, ite_eq_right (by simp)]
    by_contra h4
    have h5 : z.2 = upto X z.1 := by omega
    exact hm ⟨by rw [← h5]; exact hz, by omega⟩

/-- A knot with the left count has no mark. -/
theorem marks_left (h : IsPartition X s) (ha : (a, below X a) ∈ s) : marks X s a = false := by
  refine decide_eq_false fun hm => hm.2 ?_
  exact congrArg Prod.snd (count_unique h hm.1 ha rfl)

theorem place_unit (h : IsPartition X s) (hz : z ∈ s) : z.1 ∈ Icc (0 : ℝ) 1 := by
  have h0 := pairwise h
  constructor
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [le_rfl, ((List.pairwise_cons.1 h0).1 z hz).1.le]
  · obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 h.last
    rcases List.mem_append.1 hz with hz | hz
    · exact ((List.pairwise_append.1 h0).2.2 z hz (1, n) (by simp)).1.le
    · rw [List.mem_singleton.1 hz]

/-- **The bridge between two knots.** The part of a best histogram between two knots with left
counts is a marked minimizer, with the same number of occupied bins. -/
theorem winMin_part (hg : Continuous g) (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x)
    (hX : Function.Injective X) (h : IsOptimal f X (u ++ p :: (m ++ q :: v)))
    (hp : p.2 = below X p.1) (hq : q.2 = below X q.1) :
    WinMin g n p.1 q.1 (draw n X) (marks X (u ++ p :: (m ++ q :: v))) (binsOf (p :: (m ++ [q]))) ∧
      (markOcc (draw n X) (marks X (u ++ p :: (m ++ q :: v))) (binsOf (p :: (m ++ [q])))).card =
        bins (p :: (m ++ [q])) := by
  set s := u ++ p :: (m ++ q :: v) with hs
  have hc := middle_chain h.1
  have hl : (p :: (m ++ [q])).getLast? = some q := by rw [← List.cons_append, List.getLast?_concat]
  have hin : ∀ z ∈ p :: (m ++ [q]), z ∈ s := fun z hz => by
    simp only [hs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto
  have hps : p ∈ s := hin p (by simp)
  have hqs : q ∈ s := hin q (by simp)
  have hP := partOn_binsOf _ _ hc hl
  obtain ⟨h1, h2⟩ := cost_binsOf (X := X) (σ := marks X s) hg _ _ hc hl
    fun z hz => marks_num hX h.1 (hin z hz)
  refine ⟨⟨hP.2, marks_left h.1 (by rw [← hp]; exact hps), marks_left h.1 (by rw [← hq]; exact hqs),
    fun Q hQ => ?_⟩, h2⟩
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_knots X q.1 _ p.1 Q le_rfl hP.1 hQ
  have ep : (p.1, below X p.1) = p := Prod.ext rfl hp.symm
  have eq : (q.1, below X q.1) = q := Prod.ext rfl hq.symm
  rw [ep] at t1 t2 t4
  rw [eq] at t2
  have hpq := (places h.1).1
  obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.1 t2
  cases w with
  | nil => simp at hw; rw [hw.1] at hpq; exact (lt_irrefl _ hpq).elim
  | cons y w =>
    rw [List.cons_append, List.cons.injEq] at hw
    obtain ⟨-, rfl⟩ := hw
    have h3 := replace h.1 t1 fun x hx => by
      rw [t3 x (by simp [hx])]; exact ⟨le_rfl, below_le_upto X _⟩
    have h4 := h.2 _ h3
    rw [hs, loss_middle, loss_middle] at h4
    have h5 := (cost_binsOf (X := X) (σ := fun _ => false) hg _ _ t1 t2 fun z hz => by
      rw [markNum, ite_eq_right (by simp)]
      rcases List.mem_cons.1 hz with rfl | hz
      exacts [hp, t3 z hz]).1
    rw [t4, markCost_false] at h5
    rw [h1, h5]
    have k1 : loss g n (p :: (m ++ [q])) = loss f n (p :: (m ++ [q])) :=
      loss_congr hgf _ hc fun z hz => place_unit h.1 (hin z hz)
    have k2 : loss g n (p :: (w ++ [q])) = loss f n (p :: (w ++ [q])) :=
      loss_congr hgf _ t1 fun z hz => place_unit h3 (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto)
    rw [k1, k2]
    gcongr
    linarith

/-- The same without the parts of the list. -/
theorem exists_winMin (hg : Continuous g) (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x)
    (hX : Function.Injective X) (h : IsOptimal f X s) (hab : a < b) (ha : (a, below X a) ∈ s)
    (hb : (b, below X b) ∈ s) : ∃ P, WinMin g n a b (draw n X) (marks X s) P ∧
      ∀ e ∈ P, (e.1, markNum X (marks X s) e.1) ∈ s := by
  obtain ⟨u, m, v, rfl⟩ := exists_split h.1 ha hb hab
  refine ⟨_, (winMin_part hg hgf hX h rfl rfl).1, fun e he => ?_⟩
  obtain ⟨z, hz, h1⟩ := (mem_binsOf he).1
  have hz' : z ∈ u ++ (a, below X a) :: (m ++ (b, below X b) :: v) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto
  rw [← h1, ← marks_num hX h.1 hz']; exact hz'

theorem below_zero (h : ∀ i, X i ∈ Ioo (0 : ℝ) 1) : below X 0 = 0 := by
  rw [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => (h i).1.not_gt

theorem below_one (h : ∀ i, X i ∈ Ioo (0 : ℝ) 1) : below X 1 = n := by
  rw [below, Finset.filter_true_of_mem fun i _ => (h i).2, Finset.card_univ, Fintype.card_fin]

theorem ends_mem (h : IsPartition X s) : ((0 : ℝ), 0) ∈ s ∧ ((1 : ℝ), n) ∈ s :=
  ⟨List.mem_of_head? h.first, List.mem_of_getLast? h.last⟩

/-- **The bridge.** A cut is a knot of all best histograms, with its left count. -/
theorem mem_of_splits (hg : Continuous g) (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x)
    (hX : Function.Injective X) (hX' : ∀ i, X i ∈ Ioo (0 : ℝ) 1) (h : IsOptimal f X s)
    (hc : 0 ≤ c) (hd : d ≤ 1) (hτ : Splits g n (draw n X) c d τ) : (τ, below X τ) ∈ s := by
  obtain ⟨h0, h1⟩ := ends_mem h.1
  obtain ⟨P, hP, hPs⟩ := exists_winMin (a := 0) (b := 1) hg hgf hX h zero_lt_one
    (by rw [below_zero hX']; exact h0) (by rw [below_one hX']; exact h1)
  obtain ⟨h2, e, he, rfl⟩ := hτ.2 0 1 le_rfl hc hd le_rfl _ P hP
  have := hPs e he
  rwa [markNum, h2, ite_eq_right (by simp)] at this

end Rigid
