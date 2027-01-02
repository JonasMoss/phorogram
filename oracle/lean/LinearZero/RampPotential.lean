module

public import LinearZero.RampCone
public import FreeCuts.Exists
public import FreeCuts.WiggleOptimal

/-!
# A direct exact certificate at a rational tie

An affine lower support on each possible occupied bin gives a telescoping
potential. This does not require any discretization or network construction.
-/

noncomputable section
@[expose] public section
namespace LinearZero
open FreeCuts Rigid

/-- A potential valid on all single bins gives a lower bound on every partition. -/
theorem potential_bound {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} (d : Knot → ℝ)
    (hd : ∀ a b : Knot, a ∈ allowed X → b ∈ allowed X → 0 ≤ a.1 → a.1 < b.1 →
      b.1 ≤ 1 → a.2 ≤ b.2 → d b - d a ≤ binLoss f n a b)
    (s : List Knot) (hs : IsPartition X s) :
    d (1,n) - d (0,0) ≤ loss f n s := by
  have aux (a : Knot) (u : List Knot) (ht : IsTail X a u) (ha : 0 ≤ a.1) :
      d (1,n) - d a ≤ loss f n (a :: u) := by
    induction u generalizing a with
    | nil =>
      have eq : a = (1,n) := by simpa using ht.last
      simp [eq,loss]
    | cons b u ih =>
      obtain ⟨lt,inc⟩ := (List.isChain_cons_cons.mp ht.chain).1
      have e := hd a b (ht.count _ (by simp)) (ht.count _ (by simp)) ha lt ht.tail.le.1 inc
      rw [loss]
      linarith [ih b ht.tail (ha.trans lt.le)]
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp hs.first
  exact aux _ _ ⟨hs.chain,hs.last,hs.count⟩ le_rfl

theorem bin_support {n : ℕ} (hn : 0 < n) {a b : Knot}
    (h0 : 0 ≤ a.1) (lt : a.1 < b.1) (h1 : b.1 ≤ 1) (y : ℝ) :
    let p := (b.2:ℝ)/n - (a.2:ℝ)/n
    2*p*y - (b.1-a.1)*y^2 - 2*p*(a.1+b.1) ≤ binLoss ramp n a b := by
  intro p
  rw [Cone.bin_formula hn h0 lt h1]
  refine sub_le_sub ?_ le_rfl
  rw [le_div_iff₀ (sub_pos.mpr lt)]
  nlinarith [sq_nonneg (p-(b.1-a.1)*y)]

namespace RationalTie

def sample : Fin 2 → ℝ := ![1/5, 7/12]
def one : List Knot := [(0,0),(1/5,0),(1,2)]
def two : List Knot := [(0,0),(1/12,0),(7/12,1),(1,2)]

def potential (a : Knot) : ℝ :=
  if a.2 = 0 then 0 else if a.2 = 1 then 1 - 2*a.1 else -23/20

private theorem bounds (a : Knot) (ha : a ∈ allowed sample) :
    (a.2 = 0 → a.1 ≤ 1/5) ∧ (a.2 = 1 → a.1 ≤ 7/12) := by
  constructor
  · intro h
    by_contra! bad
    have h0 : upto sample (1/5) = 1 := by
      simp [upto,sample,Finset.filter,Fin.univ_succ]; norm_num
    have := (upto_le_below sample bad).trans ha.1
    omega
  · intro h
    by_contra! bad
    have h1 : upto sample (7/12) = 2 := by
      unfold upto
      rw [Finset.filter_true_of_mem (by simp [sample,Fin.forall_fin_two]; norm_num)]
      simp
    have := (upto_le_below sample bad).trans ha.1
    omega

theorem lower (s : List Knot) (hs : IsPartition sample s) : -23/20 ≤ loss ramp 2 s := by
  suffices potential (1,2) - potential (0,0) ≤ loss ramp 2 s by
    simpa [potential] using this
  apply potential_bound potential _ s hs
  intro a b ha hb h0 lt h1 inc
  have bn := hb.2.trans (upto_le sample b.1)
  have h := bin_support (n := 2) (by decide) h0 lt h1
  rcases inc.eq_or_lt with eq|le
  · rw [binLoss_empty eq]
    unfold potential
    rw [eq]
    split_ifs <;> linarith
  have vals : a.2 = 0 ∧ b.2 = 1 ∨ a.2 = 0 ∧ b.2 = 2 ∨ a.2 = 1 ∧ b.2 = 2 := by omega
  rcases vals with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · have e := h 1
    norm_num [p,q,potential] at e ⊢
    linarith
  · have e := h (5/4)
    norm_num [p,q,potential] at e ⊢
    linarith [(bounds a ha).1 p]
  · have e := h (6/5)
    norm_num [p,q,potential] at e ⊢
    linarith [(bounds a ha).2 p]


private theorem counts :
    (below sample 0 = 0 ∧ upto sample 0 = 0) ∧
    (below sample (1/5) = 0 ∧ upto sample (1/5) = 1) ∧
    (below sample (1/12) = 0 ∧ upto sample (1/12) = 0) ∧
    (below sample (7/12) = 1 ∧ upto sample (7/12) = 2) ∧
    (below sample 1 = 2 ∧ upto sample 1 = 2) := by
  have h : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  norm_num [below,upto,sample,h,Finset.filter_insert,Finset.filter_singleton]

theorem one_partition : IsPartition sample one := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,_,_,⟨e,f⟩⟩ := counts
  exact ⟨by norm_num [one],rfl,by simp [one],by simp [-one_div,one,a,b,c,e,f]⟩

theorem two_partition : IsPartition sample two := by
  obtain ⟨⟨a,b⟩,_,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩ := counts
  exact ⟨by norm_num [two],rfl,by simp [two],by simp [-one_div,two,a,b,c,e,f,g,h]⟩

theorem one_loss : loss ramp 2 one = -23/20 := by
  simp only [one,loss,binLoss_empty (show ((0,0) : Knot).2 = ((1/5,0) : Knot).2 by rfl)]
  rw [Cone.bin_formula (by decide) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem two_loss : loss ramp 2 two = -23/20 := by
  simp only [two,loss,binLoss_empty (show ((0,0) : Knot).2 = ((1/12,0) : Knot).2 by rfl)]
  rw [Cone.bin_formula (by decide) (by norm_num) (by norm_num) (by norm_num),
    Cone.bin_formula (by decide) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Both explicit witnesses, the full loss and the exact count interval. -/
theorem tie :
    IsOptimal ramp sample one ∧ IsOptimal ramp sample two ∧
    loss ramp 2 one + 4/3 = 11/60 ∧ loss ramp 2 two + 4/3 = 11/60 ∧
    mMin ramp sample = 1 ∧ mMax ramp sample = 2 := by
  have u : IsOptimal ramp sample one :=
    ⟨one_partition,fun s hs => one_loss.trans_le (lower s hs)⟩
  have v : IsOptimal ramp sample two :=
    ⟨two_partition,fun s hs => two_loss.trans_le (lower s hs)⟩
  obtain ⟨_,hm,em⟩ := u.exists_mMin
  obtain ⟨_,hM,eM⟩ := v.exists_mMax
  refine ⟨u,v,by rw [one_loss]; norm_num,by rw [two_loss]; norm_num,?_,?_⟩
  · exact le_antisymm (by simpa [one,bins] using u.mMin_le)
      (em ▸ hm.1.one_le_bins (by decide))
  · exact le_antisymm (eM ▸ hM.1.bins_le) (by simpa [two,bins] using v.le_mMax)

end RationalTie
end LinearZero
