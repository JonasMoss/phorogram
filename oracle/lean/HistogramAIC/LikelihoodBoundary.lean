module
public import HistogramAIC.LikelihoodMenu
public import HistogramAIC.LikelihoodCutBlock
public import HistogramAIC.LikelihoodJoinBlock
public import HistogramAIC.LikelihoodRestore
import Mathlib.Tactic

/-! Histogram instances of the boundary costs in the finite price comparison.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment

variable {n m j K : ℕ} [NeZero n] {X : Sample n} {C h H B : ℝ}
  {L R : Fin (m+1) → ℝ}

structure Good (X : Sample n) (L R : Fin (m+1) → ℝ) (j K : ℕ) (C h H : ℝ) : Prop where
  grid : Grid.Ok L R
  strict : ∀ i, L i < R i
  mass : ∀ i, 6*K < binCount X (L i) (R i)
  valid : Valid (mle n j X) X
  small : ∀ i, cap X K (left (mle n j X) X i) (right (mle n j X) X i)
  nonneg : 0 ≤ C
  scan : ∀ {a b}, Bin X a b → cap X (4*K) a b ∨ b-a ≤ 2*H → |gain X a b| ≤ C
  width : 1/(n:ℝ) ≤ h/4
  dense : ∀ a : ℝ, 0 ≤ a → a+h/4 ≤ 1 → ∃ i, X i ∈ Ioc a (a+h/4)
  short : (j:ℝ)*h < 1
  pos : 0 < H
  long : 2/H ≤ (j:ℝ)

theorem Good.split (g : Good X L R j K C h H) :
    ∃ (k : Fin (m+1) → ℕ) (v : Fin (m+1) → ℝ),
      (∀ i, Seg X (cap X (2*K)) (gain X) (L i) (R i) (k i) (v i)) ∧
      (∑ i, k i) + m = j+1 ∧ train j X ≤ (∑ i, v i) + 5*(m:ℝ)*C := by
  have p := fitted g.valid g.small
  rw [← g.grid.first,← g.grid.last] at p
  exact split_blocks p g.grid.adj g.strict g.mass g.nonneg
    (fun e a => g.scan e (.inl (by unfold cap at *; omega)))

theorem Good.join (g : Good X L R j K C h H)
    {k : Fin (m+1) → ℕ} {v : Fin (m+1) → ℝ}
    (paths : ∀ i, Seg X (cap X (2*K)) (gain X) (L i) (R i) (k i) (v i))
    (lo : j+1 ≤ ∑ i, k i) (hi : (∑ i, k i : ℕ) ≤ ((j+1:ℕ):ℝ)+B) :
    (∑ i, v i) ≤ train j X + (3*(m:ℝ)*C + 3*C*(B+m)) := by
  have hh : 0 < h := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    linarith [g.width,show 0 < 1/(n:ℝ) by positivity]
  have hc : ∀ {a b}, Trade.Edge X a b → b-a ≤ 2*H →
      |Trade.val X a b - (-offset X b - -offset X a)| ≤ C := by
    intro a b e hlen
    have t := g.scan ⟨e.width,e.occ⟩ (.inr hlen)
    rw [gain,ite_eq_left ⟨e.lo,e.hi⟩] at t
    convert t using 2
    ring
  obtain ⟨u,t,p,hu,ht⟩ := join_blocks g.grid.adj
    (fun i => by have := g.mass i; omega) paths
    (C:=C) (fun e a => g.scan e (.inl (by unfold cap at *; omega)))
  rw [g.grid.first,g.grid.last] at p
  have he := Trade.restore g.valid.1 hh g.short g.pos g.long
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) g.nonneg)
    (fun e a => Trade.split_dense hh g.width g.dense e a)
    (fun e f a => Trade.merge_centered (Z:=fun x => -offset X x) hc e f a)
    (p.raw le_rfl le_rfl (.inl rfl) (.inl rfl))
  have hu' : (u:ℝ)+m = (↑(∑ i, k i : ℕ) : ℝ) := by exact_mod_cast hu
  have hl : ((j+1:ℕ):ℝ) ≤ (↑(∑ i, k i : ℕ) : ℝ) := by exact_mod_cast lo
  have hcost : |(u:ℝ)-((j+1:ℕ):ℝ)| ≤ B+m := by
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [train_eq g.valid]
  nlinarith [mul_le_mul_of_nonneg_left hcost g.nonneg, mul_nonneg (Nat.cast_nonneg m) g.nonneg]

/-- What remains of the fixed-path test after the two boundary edits. -/
def Motion (D : BlocksAt n) (X : Sample n) (j : ℕ) (e F k' : ℝ) :=
  let t := D.step
  let p := D.price j
  ∃ f d : ℝ → ℝ, f 0 = 2*F ∧ f t-2*p*k' ≤ D.plus X p ∧
    f (-t)-2*p*k' ≤ D.minus X p ∧
    (∀ s ∈ Icc (-t) t, HasDerivAt f (d s) s) ∧
    (∀ s ∈ Icc (-t) t, |d s-gap j X| ≤ e)

theorem Good.price_paths (g : Good X L R j K C h H)
    {D : BlocksAt n} {P δ e : ℝ}
    {k : Fin (m+1) → ℕ} {v : Fin (m+1) → ℝ} {loss : ℝ}
    (hp : ∀ i, Seg X (cap X (2*K)) (gain X) (L i) (R i) (k i) (v i))
    (hk : (∑ i, k i) + m = j+1) (hv : train j X ≤ (∑ i, v i) + loss)
    (br : (menu X (2*K) L R).Bracket D.mesh (↑(j+1:ℕ)) B δ)
    (base : ∀ q ∈ D.mesh, D.base X q = (menu X (2*K) L R).W q ∧ 0 ≤ q ∧ q ≤ P)
    (budget : 3*(m:ℝ)*C + 3*C*(B+m) + loss + P*m + δ*((↑(m+1:ℕ))*B) ≤ D.step*e)
    (price : P*m ≤ D.step*e) :
      (∃ p ∈ D.mesh, (menu X (2*K) L R).W p ≤
        (∑ i, v i)-p*(↑(∑ i, k i : ℕ))+D.step*e) ∧
      (Motion D X j e (∑ i, v i) (↑(∑ i, k i : ℕ)) → D.Local X j e) := by
  let A := menu X (2*K) L R
  let J := 3*(m:ℝ)*C + 3*C*(B+m)
  have join : ∀ x : Menu.Path (m+1), (∀ i, ∃ q ∈ D.mesh, x i = A.best q i) →
      ↑(j+1:ℕ) ≤ Menu.total x → Menu.total x ≤ ↑(j+1:ℕ)+B →
      (∑ i, (x i).2) ≤ train j X+J := by
    intro x hx lo hi
    have hs (i) : ∃ u : ℕ, (x i).1 = (u:ℝ) ∧
        Seg X (cap X (2*K)) (gain X) (L i) (R i) u (x i).2 := by
      obtain ⟨q,_,hq⟩ := hx i
      rw [hq]
      exact (hp i).winner q
    choose u hu paths using hs
    have ht : Menu.total x = (↑(∑ i, u i : ℕ) : ℝ) := by
      rw [Menu.total,Nat.cast_sum]
      exact Finset.sum_congr rfl (fun i _ => hu i)
    rw [ht] at lo hi
    exact g.join paths (by exact_mod_cast lo) hi
  have hc : (↑(∑ i, k i : ℕ) : ℝ)+m = ↑(j+1:ℕ) := by exact_mod_cast hk
  constructor
  · have hj : ∀ p ∈ D.mesh, ∀ x : Menu.Path (m+1),
        (∀ i, ∃ q ∈ D.mesh, x i = A.best q i) → ↑(j+1:ℕ) ≤ Menu.total x →
        Menu.total x ≤ ↑(j+1:ℕ)+B → Menu.value p x ≤ train j X-p*↑(j+1:ℕ)+J := by
      intro p hq x hx lo hi
      have ht := mul_le_mul_of_nonneg_left lo (base p hq).2.1
      unfold Menu.total at ht
      simp only [Menu.value,Menu.net,Finset.sum_sub_distrib,← Finset.mul_sum]
      linarith [join x hx lo hi]
    have hs : ∀ p ∈ D.mesh, train j X-p*↑(j+1:ℕ) ≤
        (∑ i, v i)-p*↑(∑ i, k i : ℕ)+(loss+P*m) := by
      intro p hq
      rw [← hc]
      have h0 := (base p hq).2
      linarith [mul_nonneg h0.1 (Nat.cast_nonneg m),
        mul_nonneg (h0.1.trans h0.2) (Nat.cast_nonneg m)]
    obtain ⟨p,hq,hw⟩ := br.compare hj hs
    refine ⟨p,hq,hw.trans (add_le_add le_rfl ?_)⟩
    unfold J
    linarith
  · rintro ⟨f,d,hf⟩
    refine ⟨m+1,A,B,δ,P,J,loss,m,∑ i, v i,↑(∑ i, k i : ℕ),f,d,
      br,base,join,hv,?_,budget,price,hf⟩
    rw [← hc]
    exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) m]⟩

/-- Choose one split before asking for motion estimates. Both comparisons use
the very same split. No regularity of other near-optimal paths is assumed. -/
theorem Good.pricing (g : Good X L R j K C h H)
    {D : BlocksAt n} {P δ e : ℝ}
    (br : (menu X (2*K) L R).Bracket D.mesh (↑(j+1:ℕ)) B δ)
    (base : ∀ q ∈ D.mesh, D.base X q = (menu X (2*K) L R).W q ∧ 0 ≤ q ∧ q ≤ P)
    (budget : 3*(m:ℝ)*C + 3*C*(B+m) + 5*m*C + P*m + δ*((↑(m+1:ℕ))*B) ≤ D.step*e)
    (price : P*m ≤ D.step*e) :
    ∃ (k : Fin (m+1) → ℕ) (v : Fin (m+1) → ℝ),
      (∀ i, Seg X (cap X (2*K)) (gain X) (L i) (R i) (k i) (v i)) ∧
      (∑ i, k i) + m = j+1 ∧ train j X ≤ (∑ i, v i) + 5*(m:ℝ)*C ∧
      (∃ p ∈ D.mesh, (menu X (2*K) L R).W p ≤
        (∑ i, v i)-p*(↑(∑ i, k i : ℕ))+D.step*e) ∧
      (Motion D X j e (∑ i, v i) (↑(∑ i, k i : ℕ)) → D.Local X j e) := by
  obtain ⟨k,v,hp,hk,hv⟩ := g.split
  exact ⟨k,v,hp,hk,hv,g.price_paths hp hk hv br base budget price⟩

omit [NeZero n] in
theorem below_max {k : Fin (m+1) → ℕ} {v : Fin (m+1) → ℝ}
    (paths : ∀ i, Seg X (cap X K) (gain X) (L i) (R i) (k i) (v i)) (p : ℝ) :
    (∑ i, v i)-p*↑(∑ i, k i : ℕ) ≤ (menu X K L R).W p := by
  rw [Nat.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : ((k i : ℝ),v i) ∈ choices X K (gain X) (L i) (R i) :=
    mem_choices.mpr ⟨k i,rfl,paths i⟩
  apply ((menu X K L R).wins p i).2 ((k i : ℝ),v i)
  have hn : (choices X K (gain X) (L i) (R i)).Nonempty := ⟨_,h⟩
  simpa only [menu,ite_eq_left hn] using h

def start (i : Fin (m+1)) : ℝ := i.val / ((m:ℝ)+1)
def stop (i : Fin (m+1)) : ℝ := ((i.val:ℝ)+1) / ((m:ℝ)+1)

theorem equal_blocks (m : ℕ) : Grid.Ok (start (m:=m)) stop ∧
    ∀ i : Fin (m+1), start i < stop i := by
  have h (i : Fin (m+1)) : start i < stop i :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  refine ⟨⟨by simp [start],?_,?_,?_,fun i => (h i).le,?_⟩,h⟩
  · simp [stop,div_self (by positivity : (m:ℝ)+1 ≠ 0)]
  · intro i
    simp [start,stop]
  · intro i
    unfold start
    positivity
  · intro i
    apply (div_le_one (by positivity : 0 < (m:ℝ)+1)).mpr
    exact_mod_cast (show i.val+1 ≤ m+1 by omega)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment
