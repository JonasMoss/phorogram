module

public import LinearZero.RampCertificates

/-!
# From individual run models to the global count tests

`Layout` states the local obligations of the graph constructor. They
refer to one edge or one table record at a time, with no reference to
a global optimum, a price, or any precomputed algebraic edge weight.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph
open FreeCuts Rigid

variable {n : ℕ} {X : Fin n → ℝ} {V E I J : Type}
  [Fintype E] [Fintype I] [Fintype J] (G : Graph V E I J)

structure Segment (X : Fin n → ℝ) (s : List Knot) : Prop where
  chain : s.IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2
  knots : ∀ a ∈ s, a ∈ allowed X ∧ a.1 ∈ Set.Icc (0:ℝ) 1

private theorem segment_join {a : Knot} {u v : List Knot} :
    Segment X (u ++ a :: v) ↔ Segment X (u ++ [a]) ∧ Segment X (a :: v) := by
  constructor
  · intro h
    obtain ⟨p,q,r⟩ := List.isChain_append.mp h.chain
    refine ⟨⟨List.isChain_append.mpr ⟨p,by simp,by simpa using r⟩,?_⟩,⟨q,?_⟩⟩
    · intro b hb
      exact h.knots b (by simp at hb ⊢; tauto)
    · intro b hb
      exact h.knots b (List.mem_append_right _ hb)
  · rintro ⟨p,q⟩
    have c := (List.isChain_append.mp p.chain).2.2
    refine ⟨List.isChain_append.mpr ⟨(List.isChain_append.mp p.chain).1,q.chain,
      by simpa using c⟩,?_⟩
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact p.knots b (List.mem_append_left _ h)
    · exact q.knots b h

private theorem empty_prefix {a : Knot} {u : List Knot} (h : Segment X (u ++ [a]))
    (ha : a.2 = 0) : bins (u ++ [a]) = 0 ∧ loss ramp n (u ++ [a]) = 0 := by
  induction u using List.reverseRecOn generalizing a with
  | nil => simp [bins,loss]
  | append_singleton u b ih =>
    rw [List.append_assoc,List.singleton_append] at h ⊢
    obtain ⟨left,right⟩ := segment_join.mp h
    have le := (List.isChain_cons_cons.mp right.chain).1.2
    obtain ⟨eb,el⟩ := ih left (by omega)
    rw [bins_append,loss_append,eb,el]
    simp [bins,loss,binLoss_empty (show b.2 = a.2 by omega),ha]

/-- Unused coordinates may be padded. For a first edge starting after
zero, include the leading empty interval in the decoded segment. -/
structure Layout (X : Fin n → ℝ) where
  ready : G.Ready
  mark : V → Knot
  node : Knot → V
  src : mark G.src = (0,0)
  dst : mark G.dst = (1,n)
  zero : ∀ a, a.2 = 0 → node a = G.src
  last : node (1,n) = G.dst
  unpack : ∀ e x, (G.model e).Fits x →
    ∃ u : List Knot, u.head? = some (mark (G.left e)) ∧
      Segment X (u ++ [mark (G.right e)]) ∧ bins (u ++ [mark (G.right e)]) = G.count e ∧
      loss ramp n (u ++ [mark (G.right e)]) ≤ (G.model e).cost x
  pack : ∀ (a b : Knot) (m : List Knot),
    (a.2 = 0 ∨ a ∈ Scan.ends X) →
    (b, (m ++ [a]).map Prod.snd) ∈ Scan.records X →
    (b :: (m ++ [a])).IsChain (fun y x => x.2 < y.2) →
    Segment X (a :: (m.reverse ++ [b])) →
    ∃ e x, G.left e = node a ∧ G.right e = node b ∧ (G.model e).Fits x ∧
      G.count e = bins (a :: (m.reverse ++ [b])) ∧
      (G.model e).cost x ≤ loss ramp n (a :: (m.reverse ++ [b]))

variable {w : E → ℝ}

private theorem unroll (L : G.Layout X) (hw : G.Costs w)
    (h₀ : (0,0) ∈ allowed X) {v : V} {r : E → ℝ} (hr : G.Route v r) :
    ∃ u : List Knot, (u ++ [L.mark v]).head? = some (0,0) ∧
      Segment X (u ++ [L.mark v]) ∧ (bins (u ++ [L.mark v]) : ℝ) = G.number r ∧
      loss ramp n (u ++ [L.mark v]) ≤ dot r w := by
  induction hr with
  | start =>
    refine ⟨[],by simp [L.src],?_,by simp [bins,number,dot],by simp [loss,dot]⟩
    rw [L.src]
    exact ⟨by simp,by simpa using h₀⟩
  | @step r e _ ih =>
    obtain ⟨u,head,hseg,hc,hl⟩ := ih
    obtain ⟨x,hx,hcost,_⟩ := hw e
    obtain ⟨t,ht,hs,hb,he⟩ := L.unpack e x hx
    obtain ⟨m,rfl⟩ := List.head?_eq_some_iff.mp ht
    refine ⟨u ++ L.mark (G.left e) :: m,?_,?_,?_,?_⟩
    · cases u <;> simpa using head
    · simp only [List.append_assoc,List.cons_append]
      exact segment_join.mpr ⟨hseg,hs⟩
    · simp only [List.append_assoc,List.cons_append]
      rw [List.cons_append] at hb
      rw [bins_append,Nat.cast_add,hc,hb]
      unfold number; rw [dot_bump]
    · simp only [List.append_assoc,List.cons_append]
      rw [loss_append,dot_bump]
      exact add_le_add hl (he.trans_eq hcost)


private theorem roll (L : G.Layout X) (hw : G.Costs w)
    {s : List Knot} (h : Scan.Path (Scan.records X) s) (hs : Segment X s.reverse)
    (b : Knot) (hb : s.head? = some b) :
    ∃ r, G.Route (L.node b) r ∧ G.number r = bins s.reverse ∧ dot r w ≤ loss ramp n s.reverse := by
  induction h generalizing b with
  | @start a u h =>
    simp only [List.head?_cons,Option.some.injEq] at hb
    subst b
    rw [List.reverse_cons] at hs ⊢
    obtain ⟨e,c⟩ := empty_prefix hs h
    rw [L.zero a h,e,c]
    exact ⟨0,Route.start,by simp [number,dot],by simp [dot]⟩
  | @link a y m u entry inc rest ih =>
    simp only [List.head?_cons,Option.some.injEq] at hb
    subst b
    simp only [List.reverse_cons,List.reverse_append,List.append_assoc,List.singleton_append] at hs ⊢
    obtain ⟨left,right⟩ := segment_join.mp hs
    obtain ⟨r,hr,hc,hl⟩ := ih (by simpa using left) a rfl
    have boundary : a.2 = 0 ∨ a ∈ Scan.ends X := by
      cases rest with
      | start hz => exact Or.inl hz
      | link prev _ _ =>
        obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp prev
        have ea : z.1 = a := congrArg Prod.fst eq
        exact Or.inr (ea ▸ (Finset.mem_product.mp hz).1)
    obtain ⟨e,x,es,ed,hx,count,le⟩ := L.pack a y m boundary entry inc right
    obtain ⟨_,_,_,hm⟩ := hw e
    rw [← es] at hr
    rw [← ed,List.cons_append,bins_append,loss_append]
    rw [List.reverse_cons] at hc hl
    refine ⟨bump e r,Route.step e hr,?_,?_⟩
    · unfold number at hc ⊢
      rw [dot_bump,hc,count,Nat.cast_add]
    · rw [dot_bump]
      exact add_le_add hl ((hm _ hx).trans le)

/-- Local encoding and decoding of each run suffice to transfer the
global count tests to the cone system. -/
theorem assemble (hn : 0 < n) (hX : Function.Injective X)
    (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (L : G.Layout X) :
    ∃ w, G.Represents X w := by
  obtain ⟨w,hw⟩ := G.costs_exist L.ready
  refine ⟨w,L.ready,hw,?_,?_⟩
  · intro r hr
    have h₀ : (0,0) ∈ allowed X := by
      refine ⟨?_, Nat.zero_le _⟩
      change below X 0 ≤ 0
      simp only [below,Nat.le_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      exact fun i _ => not_lt.mpr (inside i).1
    obtain ⟨u,head,hseg,hc,hl⟩ := G.unroll L hw h₀ hr
    rw [L.dst] at head hseg hc hl
    exact ⟨_,⟨hseg.chain,head,by simp,fun a ha => (hseg.knots a ha).1⟩,hc,hl⟩
  · intro s hs
    have seg : Segment X s := ⟨hs.1.chain,fun a ha => ⟨hs.1.count a ha,hs.1.mem_Icc a ha⟩⟩
    simpa only [List.reverse_reverse,L.last] using
      G.roll L hw (Scan.optimal_path hn hX hs) (by simpa using seg) (1,n)
        (by rw [List.head?_reverse]; exact hs.1.last)

/-- In particular, count uniqueness is equivalent to feasibility of one
system, with no free parameter chosen by the user. -/
theorem layout_one_iff (hn : 0 < n) (hX : Function.Injective X)
    (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (L : G.Layout X) :
    G.OneCount ↔ mMin ramp X = mMax ramp X := by
  obtain ⟨_,rep⟩ := G.assemble hn hX inside L
  exact G.one_iff hn inside rep

end LinearZero.Cone.Graph
