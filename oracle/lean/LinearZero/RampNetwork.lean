module

public import LinearZero.RampBoxSpec

/-!
# Finite network for the ramp table

A vertex is a marked positive count, or the common source for count zero.
Edge keys store two vertices and the forward interior counts.
-/

noncomputable section
@[expose] public section
open scoped Classical
namespace LinearZero.Cone.Graph.Table
open FreeCuts Rigid

variable {n : ℕ} {X : Fin n → ℝ} {a b : Knot}

def vertices (X : Fin n → ℝ) : Finset Knot :=
  insert (0,0) ((Scan.ends X).filter fun a => 0 < a.2)

abbrev Vertex (X : Fin n → ℝ) := ↥(vertices X)

def src (X : Fin n → ℝ) : Vertex X := ⟨(0,0), by simp [vertices]⟩

def node (X : Fin n → ℝ) (a : Knot) : Vertex X :=
  if h : a ∈ vertices X then ⟨a,h⟩ else src X

theorem node_mark (ha : a ∈ vertices X) : (node X a).val = a := by
  simp [node,ha]

theorem node_zero (X : Fin n → ℝ) (ha : a.2 = 0) : node X a = src X := by
  unfold node
  split
  · next h =>
      have e : a = (0,0) := by simpa [vertices,ha] using h
      exact Subtype.ext e
  · rfl

theorem last_mem (hn : 0 < n) (X : Fin n → ℝ) : (1,n) ∈ vertices X := by
  simp [vertices,Scan.ends,hn]

theorem origin (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) : (0,0) ∈ allowed X := by
  refine ⟨?_,Nat.zero_le _⟩
  simp only [below,Nat.le_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact fun i _ => not_lt.mpr (inside i).1.le

theorem vertex_ok (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (ha : a ∈ vertices X) (ne : a ≠ (0,0)) :
    0 < a.2 ∧ 0 < a.1 ∧ a.1 ≤ 1 ∧ a ∈ allowed X := by
  obtain ⟨h,hp⟩ := Finset.mem_filter.mp ((Finset.mem_insert.mp ha).resolve_left ne)
  refine ⟨hp,?_⟩
  simp only [Scan.ends,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at h
  rcases h with rfl | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · have e : upto X 1 = n := by
      simp [upto,Finset.filter_true_of_mem (s := Finset.univ)
        (p := fun i => X i ≤ 1) (fun i _ => (inside i).2.le)]
    exact ⟨zero_lt_one,le_rfl, (below_le_upto _ _).trans_eq e,e.ge⟩
  · exact ⟨(inside i).1,(inside i).2.le,le_rfl,below_le_upto _ _⟩
  · exact ⟨(inside i).1,(inside i).2.le,below_le_upto _ _,le_rfl⟩

abbrev Key := Knot × Knot × List ℕ

def keys (X : Fin n → ℝ) : Finset Key :=
  ((vertices X ×ˢ Scan.records X).image fun z => (z.1, z.2.1, z.2.2.reverse.tail)) ∪
    ((vertices X).image fun b => ((0,0),b,[]))

theorem vertex_bound (X : Fin n → ℝ) : Fintype.card (Vertex X) ≤ 2*n+2 := by
  rw [Fintype.card_coe]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_filter_le _ _ |>.trans (Scan.ends_card X)) _)

theorem key_bound (X : Fin n → ℝ) :
    (keys X).card ≤ (2*n+2)*((2*n+1)*((864*n^2+1)*(n+1))) + (2*n+2) := by
  have h : (vertices X).card ≤ 2*n+2 := by simpa using vertex_bound X
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans h)
  rw [Finset.card_product]
  exact Nat.mul_le_mul h (Scan.records_card X)

theorem occupied_count {t : Knot} {m : List Knot}
    (inc : (t :: (m ++ [b])).IsChain (fun p q => p.2 < q.2)) :
    bins (t :: (m ++ [b])) = m.length + 1 := by
  induction m generalizing t with
  | nil =>
    have h := (List.isChain_cons_cons.mp inc).1
    simp [bins,h]
  | cons y m ih =>
    obtain ⟨h,i⟩ := List.isChain_cons_cons.mp inc
    simp only [List.cons_append,bins,ite_eq_left h,List.length_cons]
    rw [ih i]
    omega


def edges (X : Fin n → ℝ) : Finset Key :=
  (keys X).filter fun z => z.1 ∈ vertices X ∧ z.2.1 ∈ vertices X ∧
    z.1.2 < z.2.1.2 ∧ Run.Valid X z.1 z.2.1 z.2.2

abbrev Edge (X : Fin n → ℝ) := ↥(edges X)

theorem edge_bound (X : Fin n → ℝ) :
    Fintype.card (Edge X) ≤ (2*n+2)*((2*n+1)*((864*n^2+1)*(n+1))) + (2*n+2) := by
  rw [Fintype.card_coe]
  exact (Finset.card_filter_le _ _).trans (key_bound X)

theorem edge_ok (e : Edge X) : e.val.1 ∈ vertices X ∧ e.val.2.1 ∈ vertices X ∧
    e.val.1.2 < e.val.2.1.2 ∧ Run.Valid X e.val.1 e.val.2.1 e.val.2.2 :=
  (Finset.mem_filter.mp e.property).2

theorem direct (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (hb : b ∈ vertices X) (ne : b ≠ (0,0)) : ((0,0),b,[]) ∈ edges X := by
  obtain ⟨hp,h0,h1,ha⟩ := vertex_ok inside hb ne
  refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inr
    (Finset.mem_image.mpr ⟨b,hb,rfl⟩)), (src X).property,hb,hp, (0,0),[],by simp,rfl,
    by simp [hp],by simp [h0],?_⟩
  intro a h
  simp only [List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨origin inside,le_rfl,zero_le_one⟩
  · exact ⟨ha,h0.le,h1⟩

theorem from_record {m : List Knot} (boundary : a.2 = 0 ∨ a ∈ Scan.ends X)
    (entry : (b,(m ++ [a]).map Prod.snd) ∈ Scan.records X)
    (inc : (b :: (m ++ [a])).IsChain (fun y x => x.2 < y.2))
    (seg : Segment X (a :: (m.reverse ++ [b]))) :
    let A : Knot := if a.2 = 0 then (0,0) else a
    (A,b,m.reverse.map Prod.snd) ∈ edges X ∧ node X A = node X a ∧
    Run.Realizes X A b (m.reverse.map Prod.snd) a m.reverse := by
  intro A
  have ha : A ∈ vertices X := by
    by_cases h : a.2 = 0
    · simp [A,h,vertices]
    · simp [A,h,vertices,boundary.resolve_left h,Nat.pos_of_ne_zero h]
  have lt : a.2 < b.2 := by
    let : Trans (fun y x : Knot => x.2 < y.2) (fun y x : Knot => x.2 < y.2)
        (fun y x : Knot => x.2 < y.2) := ⟨fun i j => j.trans i⟩
    exact (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp inc)).1 _ (by simp)
  have hb : b ∈ vertices X := by
    obtain ⟨z,hz,h⟩ := Finset.mem_image.mp entry
    have e : z.1 = b := congrArg Prod.fst h
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨e ▸ (Finset.mem_product.mp hz).1, by omega⟩)
  have r : Run.Realizes X A b (m.reverse.map Prod.snd) a m.reverse := by
    refine ⟨rfl,rfl,?_,seg⟩
    simpa using (List.isChain_reverse.mpr inc :
      (b :: (m ++ [a])).reverse.IsChain (fun x y => x.2 < y.2))
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
    ⟨(A,b,(m ++ [a]).map Prod.snd),Finset.mem_product.mpr ⟨ha,entry⟩,?_⟩)),ha,hb,
    ?_,⟨a,m.reverse,r⟩⟩,?_,r⟩
  · simp
  · unfold A
    split <;> simp only <;> omega
  · by_cases h : a.2 = 0
    · simp [A,h,node_zero X (a := (0,0)) rfl,node_zero X h]
    · simp [A,h]

/-- Include the empty interval from zero if the movable start is positive. -/
theorem prepend (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) {cs : List ℕ} {t : Knot}
    {m : List Knot} (h : Run.Realizes X a b cs t m) :
    ∃ u : List Knot, u.head? = some a ∧ Segment X (u ++ [b]) ∧ bins (u ++ [b]) = cs.length+1 ∧
      loss ramp n (u ++ [b]) = loss ramp n (t :: (m ++ [b])) := by
  obtain ⟨rfl,rfl,inc,seg⟩ := h
  have hc := occupied_count inc
  split
  · next hz =>
    have ht := (seg.knots t (by simp)).2.1
    rcases ht.eq_or_lt with h0|h0
    · exact ⟨t :: m,by simp only [List.head?_cons,Option.some.injEq]; exact Prod.ext h0.symm hz,seg,by simpa using hc,rfl⟩
    refine ⟨(0,0) :: t :: m,rfl,⟨List.isChain_cons_cons.mpr ⟨⟨h0,le_of_eq hz.symm⟩,
      seg.chain⟩,?_⟩,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨origin inside,le_rfl,zero_le_one⟩
      · exact seg.knots p hp
    · simp [bins,hz,hc]
    · simp [loss,binLoss_empty (p := (0,0)) hz.symm]
  · exact ⟨t :: m,rfl,seg,by simpa using hc,rfl⟩


abbrev Builder (n : ℕ) := Knot → Knot → List ℕ → Model (Fin (n+1)) (Fin (n+1))

/-- The graph uses one fixed dimension for all the local models. -/
def network (X : Fin n → ℝ) (M : Builder n) :
    Graph (Vertex X) (Edge X) (Fin (n+1)) (Fin (n+1)) where
  src := src X
  dst := node X (1,n)
  left e := ⟨_,(edge_ok e).1⟩
  right e := ⟨_,(edge_ok e).2.1⟩
  rank v := v.val.2
  inc e := (edge_ok e).2.2.1
  model e := M e.val.1 e.val.2.1 e.val.2.2
  count e := e.val.2.2.length + 1

theorem reachable (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (M : Builder n) (v : Vertex X) : ∃ r, (network X M).Route v r := by
  by_cases h : v.val = (0,0)
  · have ev : v = (network X M).src := Subtype.ext h
    exact ev.symm ▸ ⟨_,Route.start⟩
  · let e : Edge X := ⟨_,direct inside v.property h⟩
    exact ⟨_,Route.step (G := network X M) e Route.start⟩

theorem pack_record (M : Builder n)
    (encode : ∀ {a b cs t m}, Run.Realizes X a b cs t m →
      ∃ x, (M a b cs).Fits x ∧ (M a b cs).cost x ≤ loss ramp n (t :: (m ++ [b])))
    (a b : Knot) (m : List Knot) (boundary : a.2 = 0 ∨ a ∈ Scan.ends X)
    (entry : (b,(m ++ [a]).map Prod.snd) ∈ Scan.records X)
    (inc : (b :: (m ++ [a])).IsChain (fun y x => x.2 < y.2))
    (seg : Segment X (a :: (m.reverse ++ [b]))) :
    let G := network X M
    ∃ e x, G.left e = node X a ∧ G.right e = node X b ∧ (G.model e).Fits x ∧
      G.count e = bins (a :: (m.reverse ++ [b])) ∧
      (G.model e).cost x ≤ loss ramp n (a :: (m.reverse ++ [b])) := by
  obtain ⟨mem,he,real⟩ := from_record boundary entry inc seg
  let e : Edge X := ⟨_,mem⟩
  obtain ⟨x,hx,hl⟩ := encode real
  refine ⟨e,x,?_,?_,hx,?_,hl⟩
  · rw [← he]
    exact Subtype.ext (node_mark (edge_ok e).1).symm
  · exact Subtype.ext (node_mark (edge_ok e).2.1).symm
  · change (m.reverse.map Prod.snd).length + 1 = _
    rw [List.length_map,occupied_count real.2.2.1]

end LinearZero.Cone.Graph.Table

