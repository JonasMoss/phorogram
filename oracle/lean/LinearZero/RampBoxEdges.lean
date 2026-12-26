module

public import LinearZero.RampBoxData
public import LinearZero.RampReduction

/-!
# Verified generation of the cone network data

The rational front end computes vertices, edges and model coefficients
using only finite operations. It does not solve the cone systems.
-/

@[expose] public section
namespace LinearZero.Scan.Q

variable {n : ℕ}

abbrev Key := Mark × Mark × List ℕ

def vertices (X : Fin n → ℚ) : Finset Mark :=
  insert (0,0) ((ends X).filter fun a => 0 < a.2)

def keys (X : Fin n → ℚ) : Finset Key :=
  ((vertices X ×ˢ records X).image fun z => (z.1,z.2.1,z.2.2.reverse.tail)) ∪
    ((vertices X).image fun b => ((0,0),b,[]))

/-- Check the midpoint placement, including the two fixed marks. -/
def valid (X : Fin n → ℚ) (a b : Mark) (cs : List ℕ) : Prop :=
  let t := mid X a b a.2
  let s := t :: (cs.map (mid X a b) ++ [b])
  (if t.2 = 0 then (0,0) else t) = a ∧
  s.IsChain (fun p q => p.2 < q.2) ∧
  s.IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) ∧
  ∀ p ∈ s, (below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) ∧ 0 ≤ p.1 ∧ p.1 ≤ 1

instance (X : Fin n → ℚ) (a b : Mark) (cs : List ℕ) : Decidable (valid X a b cs) := by
  unfold valid
  dsimp only
  infer_instance

def edges (X : Fin n → ℚ) : Finset Key :=
  (keys X).filter fun z => z.1 ∈ vertices X ∧ z.2.1 ∈ vertices X ∧
    z.1.2 < z.2.1.2 ∧ valid X z.1 z.2.1 z.2.2

noncomputable section
open FreeCuts Rigid Cone.Graph

variable (X : Fin n → ℚ)

def key (z : Key) : Table.Key := (knot z.1,knot z.2.1,z.2.2)

theorem knot_injective : Function.Injective knot := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  simp [knot]

@[simp] theorem knot_zero : knot (0,0) = (0,0) := by simp [knot]

theorem vertices_real : Table.vertices (real X) = (vertices X).image knot := by
  classical
  rw [Table.vertices,vertices,ends_real,Finset.filter_image,Finset.image_insert,knot_zero]
  rfl

@[simp] theorem vertex_real (a : Mark) :
    knot a ∈ Table.vertices (real X) ↔ a ∈ vertices X := by
  simp [vertices_real,Finset.mem_image,knot_injective.eq_iff]

theorem keys_real : Table.keys (real X) = (keys X).image key := by
  classical
  rw [Table.keys,keys,vertices_real,records_real,Finset.image_union]
  congr 1
  · ext z
    simp only [Finset.mem_image,Finset.mem_product]
    constructor
    · rintro ⟨⟨v,b,t⟩,⟨⟨a,ha,hv⟩,⟨⟨u,c⟩,hu,hb⟩⟩,rfl⟩
      dsimp only at hv hb
      obtain rfl := hv
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
      exact ⟨_,⟨(a,u,c),⟨ha,hu⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨⟨v,b,t⟩,⟨hv,hb⟩,rfl⟩,rfl⟩
      exact ⟨(knot v,knot b,t),⟨⟨v,hv,rfl⟩,⟨(b,t),hb,rfl⟩⟩,rfl⟩
  · simp only [Finset.image_image,Function.comp_def,key,knot_zero]

private theorem segment_map {s : List Mark} :
    Segment (real X) (s.map knot) ↔
    s.IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) ∧
    ∀ p ∈ s, (below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 := by
  rw [show Segment (real X) (s.map knot) ↔
    (s.map knot).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) ∧
    ∀ p ∈ s.map knot, p ∈ allowed (real X) ∧ p.1 ∈ Set.Icc (0:ℝ) 1 from
    ⟨fun h => ⟨h.chain,h.knots⟩,fun h => ⟨h.1,h.2⟩⟩]
  simp only [List.isChain_map,List.forall_mem_map,knot,allowed,Set.mem_ofPred_eq,
    Set.mem_Icc,below_real,upto_real,Rat.cast_lt]
  norm_cast

theorem valid_real (a b : Mark) (cs : List ℕ) :
    Run.Valid (real X) (knot a) (knot b) cs ↔ valid X a b cs := by
  let f := mid X a b
  let t := f a.2
  have e : Run.mid (real X) (knot a) (knot b) = knot ∘ f := funext fun k => (mid_real X a b k).symm
  have h : (cs.map (knot ∘ f)).map Prod.snd = cs := by
    rw [List.map_map]
    exact List.map_id _
  have he : (if (knot t).2 = 0 then ((0,0) : Knot) else knot t) =
      knot (if t.2 = 0 then (0,0) else t) := by
    rw [apply_ite knot,knot_zero]
    rfl
  have hs : knot (f (knot a).2) :: (cs.map (knot ∘ f) ++ [knot b]) =
      (t :: (cs.map f ++ [b])).map knot := by simp [t,knot]
  rw [Run.valid_iff_mid,Run.Realizes,e]
  dsimp only [Function.comp_apply]
  change ((if (knot t).2 = 0 then (0,0) else knot t) = knot a ∧
    (cs.map (knot ∘ f)).map Prod.snd = cs ∧ _ ∧ _) ↔ _
  rw [he,knot_injective.eq_iff,h,eq_self,true_and,hs,List.isChain_map,segment_map]
  rfl

theorem edges_real : Table.edges (real X) = (edges X).image key := by
  classical
  rw [Table.edges,edges,keys_real,Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro z _
  simp only [key,vertex_real,valid_real]
  rfl

def toEdge (z : ↥(edges X)) : Table.Edge (real X) :=
  ⟨key z.val,by rw [edges_real]; exact Finset.mem_image_of_mem _ z.property⟩

theorem toEdge_bijective : Function.Bijective (toEdge X) := by
  constructor
  · rintro ⟨⟨a,b,s⟩,_⟩ ⟨⟨c,d,t⟩,_⟩ h
    have he := congrArg Subtype.val h
    simp only [toEdge,key,Prod.mk.injEq,knot_injective.eq_iff] at he
    exact Subtype.ext (by simp [he.1,he.2.1,he.2.2])
  · rintro ⟨e,he⟩
    rw [edges_real] at he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    exact ⟨⟨z,hz⟩,rfl⟩

/-- The executable edge keys and the five rational coefficient arrays
give the data of the very graph used in `Table.reduction`. -/
theorem generated (z : ↥(edges X)) :
    let G := Table.oracle (real X)
    let e := toEdge X z
    (G.left e).val = knot z.val.1 ∧ (G.right e).val = knot z.val.2.1 ∧
    G.count e = z.val.2.2.length + 1 ∧
    G.model e = (model X z.val.1 z.val.2.1 z.val.2.2).real :=
  ⟨rfl,rfl,rfl,(model_real X _ _ _).symm⟩

end
end LinearZero.Scan.Q
