module
public import Penalised.Local
import Mathlib.Tactic

/-! Extract almost unit grids at the maximal count. The excess length is
spread over enlarged bins to pay for every bad block, even if one very
long bin crosses many blocks. See oracle/notes/count-optimism.md, section 6. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Packed
open Penalised.Local

variable {a b x y s t γ : ℝ} {l : List Bin}

def level (r : ℝ) (e : Bin) :=
  min (e.2-e.1-1) 1 * (max (e.1-1) (min r (e.2+1)) - (e.1-1))

def charge (s t : ℝ) (l : List Bin) := total (level t) l - total (level s) l

private theorem increment (h : x+1 ≤ y) (hst : s ≤ t) :
    0 ≤ level t (x,y) - level s (x,y) ∧
    level t (x,y) - level s (x,y) ≤ 4*(y-x-1) := by
  have hn : 0 ≤ min (y-x-1) 1 := le_min (by linarith) zero_le_one
  simp only [level, ← mul_sub, sub_sub_sub_cancel_right]
  constructor
  · exact mul_nonneg hn (sub_nonneg.mpr (by gcongr))
  apply (mul_le_mul_of_nonneg_left (show max (x-1) (min t (y+1)) -
    max (x-1) (min s (y+1)) ≤ y-x+2 by
      have hu : max (x-1) (min t (y+1)) ≤ y+1 := max_le (by linarith) (min_le_right _ _)
      linarith [le_max_left (x-1) (min s (y+1))]) hn).trans
  rcases le_total (y-x-1) 1 with hu|hu
  · rw [min_eq_left hu]
    nlinarith
  · rw [min_eq_right hu]
    linarith

theorem budget (hl : Tiles a b l) (hst : s ≤ t) :
    0 ≤ charge s t l ∧ charge s t l ≤ 4*(b-a-l.length) := by
  induction hl with
  | nil => simp [charge,total]
  | @cons x y z l h _ ih =>
    have hh := increment h hst
    simp only [charge,total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ] at ih ⊢
    constructor <;> linarith

private theorem paid (h : x+1 ≤ y) (ht : s+1 ≤ t) (hx : x < t) (hy : s < y)
    (hl : Tiles y b l) (hc : charge s t ((x,y)::l) ≤ γ) (hg : γ < 1) :
    y-x-1 + charge s t l ≤ γ := by
  have hn := (budget hl (by linarith : s ≤ t)).1
  have he : min (y-x-1) 1 ≤ level t (x,y) - level s (x,y) := by
    simp only [level, ← mul_sub, sub_sub_sub_cancel_right]
    apply le_mul_of_one_le_right (le_min (by linarith) zero_le_one)
    grind
  have hb : min (y-x-1) 1 + charge s t l ≤ γ := by
    simp only [charge,total,List.map_cons,List.sum_cons] at hc ⊢
    linarith
  rw [min_eq_left (show y-x-1 ≤ 1 by
    by_contra! hbig
    rw [min_eq_right hbig.le] at hb
    linarith)] at hb
  exact hb

/-- M counts blocks, L is their common length. -/
theorem few_bad (hl : Tiles a b l) (M : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    let bad := (Finset.range M).filter fun i : ℕ => γ < charge (i*L) ((i+1)*L) l
    (bad.card : ℝ) * γ ≤ 4*(b-a-l.length) := by
  let c := fun i : ℕ => charge (i*L) ((i+1)*L) l
  have he : (∑ i ∈ Finset.range M, c i) = charge 0 (M*L) l := by
    induction M with
    | zero => simp [charge]
    | succ M ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      unfold c charge
      ring
  intro bad
  calc
    _ = ∑ _i ∈ bad, γ := by simp
    _ ≤ ∑ i ∈ bad, c i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ Finset.range M, c i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
        (budget hl (by gcongr; linarith : (i:ℝ)*L ≤ (i+1)*L)).1
    _ ≤ _ := he.trans_le (budget hl (by positivity)).2

private theorem first_cut (hl : Tiles a b l) (ha : a ≤ s) (hb : t ≤ b)
    (ht : s+1 ≤ t) (hg : γ < 1) (hc : charge s t l ≤ γ) :
    ∃ x u v, l = u ++ v ∧ Tiles a x u ∧ Tiles x b v ∧ s ≤ x ∧
      x ≤ s+1+γ ∧ charge s t v ≤ γ := by
  induction hl with
  | nil => linarith
  | @cons a d b l h hd ih =>
    have hn := (budget hd (by linarith : s ≤ t)).1
    rcases lt_or_eq_of_le ha with ha'|ha'
    · rcases le_or_gt d s with hds|hds
      · have htail : charge s t l ≤ γ := by
          have h0 := (increment h (by linarith : s ≤ t)).1
          simp only [charge,total,List.map_cons,List.sum_cons] at hc ⊢
          linarith
        obtain ⟨x,u,v,hu,hx,hv,hsx,hx',hv'⟩ := ih hds hb htail
        exact ⟨x,(a,d)::u,v,by simp [hu],.cons h hx,hv,hsx,hx',hv'⟩
      · have he := paid h ht (by linarith) hds hd hc hg
        exact ⟨d,[(a,d)],l,rfl,.cons h (.nil _),hd,hds.le,by linarith,by linarith⟩
    · have h0 := (budget (Tiles.cons h hd) (by linarith : s ≤ t)).1
      exact ⟨a,[],(a,d)::l,rfl,.nil _,.cons h hd,ha'.ge,by linarith,hc⟩

/-- Control both endpoints of the ith bin. -/
def tracks (x δ : ℝ) (v : List Bin) :=
  ∀ (i : ℕ) (e : Bin), v[i]? = some e →
    e.1 ∈ Icc (x+i) (x+i+δ) ∧ e.2 ∈ Icc (x+i+1) (x+i+1+δ)

private theorem take_grid (m : ℕ) (hl : Tiles x b l) (hx : s ≤ x) (hb : t ≤ b)
    (ht : s+1 ≤ t) (hg : γ < 1) (hc : charge s t l ≤ γ) (hfit : x+m+γ ≤ t) :
    ∃ y v w, l = v ++ w ∧ Tiles x y v ∧ Tiles y b w ∧ v.length = m ∧ y ≤ t ∧
      tracks x γ v := by
  have h0 := (budget hl (by linarith : s ≤ t)).1.trans hc
  induction m generalizing x γ l with
  | zero =>
    simp only [Nat.cast_zero] at hfit
    exact ⟨x,[],l,rfl,.nil _,hl,rfl,by linarith,by simp [tracks]⟩
  | succ m ih =>
    rw [Nat.cast_succ] at hfit
    cases hl with
    | nil => linarith [Nat.cast_nonneg (α := ℝ) m]
    | @cons x d b l hd hdb =>
      have hh := paid hd ht (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (by linarith) hdb hc hg
      have he : charge s t l ≤ γ-(d-x-1) := by linarith
      have hp := (budget hdb (by linarith : s ≤ t)).1.trans he
      obtain ⟨y,v,w,hl,hv,hw,hlen,hy,htk⟩ :=
        ih hdb (by linarith) (by linarith) he (by linarith) hp
      refine ⟨y,(x,d)::v,w,by simp [hl],.cons hd hv,hw,by simp [hlen],hy,?_⟩
      intro i e hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
        subst e
        simp only [mem_Icc,Nat.cast_zero]
        constructor <;> constructor <;> linarith
      | succ j =>
        rw [List.getElem?_cons_succ] at hi
        obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := htk j e hi
        rw [Nat.cast_succ]
        constructor <;> constructor <;> linarith

/-- In a block of length m+2 with charge at most γ < 1/2, there are m
consecutive complete bins whose knots are within 2γ of a shifted unit
grid. The shift is allowed to depend on the entire partition. -/
theorem extract (m : ℕ) (hl : Tiles a b l) (ha : a ≤ s) (hb : t ≤ b)
    (ht : s+m+2 ≤ t) (hg : γ < 1/2) (hc : charge s t l ≤ γ) :
    ∃ α x y u v w, α ∈ Icc (0:ℝ) 1 ∧ l = u ++ v ++ w ∧
      Tiles a x u ∧ Tiles x y v ∧ Tiles y b w ∧ s ≤ x ∧ y ≤ t ∧
      v.length = m ∧ tracks (s+α) (2*γ) v := by
  have ht' : s+1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨x,u,r,hl',hu,hr,hx,hx',hc'⟩ := first_cut hl ha hb ht' (by linarith) hc
  obtain ⟨y,v,w,hr',hv,hw,hn,hy,hv'⟩ :=
    take_grid m hr hx hb ht' (by linarith) hc' (by linarith)
  have h0 := (budget hl (by linarith : s ≤ t)).1.trans hc
  let α := min (x-s) 1
  refine ⟨α,x,y,u,v,w,⟨le_min (by linarith) zero_le_one,min_le_right _ _⟩,
    by simp [hl',hr'],hu,hv,hw,hx,hy,hn,?_⟩
  have h1 : s+α ≤ x := by unfold α; linarith [min_le_left (x-s) 1]
  have h2 : x ≤ s+α+γ := by
    unfold α
    rcases le_total (x-s) 1 with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  intro i e he
  obtain ⟨⟨ha1,ha2⟩,⟨hb1,hb2⟩⟩ := hv' i e he
  constructor <;> constructor <;> linarith

end OracleCount.HistogramAIC.Packed
