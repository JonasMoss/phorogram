module

public import LinearZero.RampFlow
public import LinearZero.RampPrice

/-!
# Exact extreme counts from conic constraints

`Represents` spells out the interface between histogram partitions and
a directed network. Given this interface, even a *fractional* flow at the
optimal cost has a count in the true interval. In particular feasibility
tests do not need integer flow variables.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {V E I J : Type}
  [Fintype E] [Fintype I] [Fintype J] (G : Graph V E I J)

/-- Interface for a network with minimized edge costs `w`.
Every route must furnish a fit. Only optimal fits must have routes. -/
structure Represents (X : Fin n → ℝ) (w : E → ℝ) : Prop where
  ready : G.Ready
  costs : G.Costs w
  sound : ∀ r, G.Route G.dst r → ∃ t, IsPartition X t ∧
    (bins t : ℝ) = G.number r ∧ loss ramp n t ≤ dot r w
  complete : ∀ s, IsOptimal ramp X s → ∃ r, G.Route G.dst r ∧
    G.number r = bins s ∧ dot r w ≤ loss ramp n s

/-- Upper and lower certificates at the same unpriced value. -/
def BestFlow (z : ℝ) (f : E → ℝ) := G.Lower 0 z ∧ G.Upper z f

/-- Two supporting prices certify an outer interval. Multiplication is
only by fixed thresholds. -/
def Outer (l h : ℕ) := ∃ (z p : ℝ) (f : E → ℝ), G.Upper z f ∧ 0 < p ∧
    G.Lower p (z + p*l) ∧ G.Lower (-p) (z - p*h)

/-- A real offset `d` avoids guessing an integer common count. -/
def OneCount := ∃ (z p d : ℝ) (f : E → ℝ), G.Upper z f ∧ 0 < p ∧
    G.Lower p (z + d) ∧ G.Lower (-p) (z - d)

def TwoCounts := ∃ (z : ℝ) (f g : E → ℝ), G.Lower 0 z ∧ G.Upper z f ∧ G.Upper z g ∧
    G.number f + 1 ≤ G.number g

variable {w : E → ℝ} {s : List Knot}

theorem lower_optimum (rep : G.Represents X w) (hs : IsOptimal ramp X s) :
    G.Lower 0 (loss ramp n s) := by
  apply (G.lower_iff rep.ready rep.costs _ _).mpr
  intro r hr
  obtain ⟨t,ht,_,le⟩ := rep.sound _ hr
  simpa using (hs.2 t ht).trans le

theorem upper_optimum (rep : G.Represents X w) (hs : IsOptimal ramp X s) :
    ∃ f, G.Upper (loss ramp n s) f ∧ G.number f = bins s := by
  obtain ⟨r,hr,eq,le⟩ := rep.complete _ hs
  exact ⟨r,(G.upper_iff rep.ready rep.costs _ _).mpr ⟨G.flow hr,le⟩,eq⟩

theorem compare {p z y : ℝ} {f : E → ℝ}
    (rep : G.Represents X w) (l : G.Lower p z) (u : G.Upper y f) :
    z ≤ y + p * G.number f := by
  obtain ⟨hf,le⟩ := (G.upper_iff rep.ready rep.costs _ _).mp u
  exact (G.weak_price rep.costs l hf).trans (by gcongr)

theorem bound_value {z : ℝ} {f : E → ℝ} (rep : G.Represents X w)
    (hs : IsOptimal ramp X s) (hu : G.Upper z f) : loss ramp n s ≤ z := by
  simpa using G.compare rep (G.lower_optimum rep hs) hu

theorem prices (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (rep : G.Represents X w) (hs : IsOptimal ramp X s) :
    ∃ p : ℝ, 0 < p ∧ G.Lower p (loss ramp n s + p*mMin ramp X) ∧
      G.Lower (-p) (loss ramp n s - p*mMax ramp X) := by
  obtain ⟨p,hp,H⟩ := hs.small_price ramp_density hn inside
  refine ⟨p,hp,?_,?_⟩ <;> apply (G.lower_iff rep.ready rep.costs _ _).mpr <;>
    intro r hr <;> obtain ⟨t,ht,eq,le⟩ := rep.sound _ hr <;> rw [← eq]
  · linarith [(H p hp le_rfl t ht).1]
  · linarith [(H p hp le_rfl t ht).2]

/-- Even a mixture of cheapest routes stays between the true extremes. -/
theorem best_bounds (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (rep : G.Represents X w) {z : ℝ} {f : E → ℝ} (h : G.BestFlow z f) :
    (mMin ramp X : ℝ) ≤ G.number f ∧ G.number f ≤ mMax ramp X := by
  obtain ⟨t,ht⟩ := exists_optimal ramp_density hn inside
  obtain ⟨g,u,_⟩ := G.upper_optimum rep ht
  obtain ⟨p,hp,l,r⟩ := G.prices hn inside rep ht
  have hz : z ≤ loss ramp n t := by simpa using G.compare rep h.1 u
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith [G.compare rep l h.2,G.compare rep r h.2]

theorem outer_iff (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (rep : G.Represents X w) (l h : ℕ) :
    G.Outer l h ↔ l ≤ mMin ramp X ∧ mMax ramp X ≤ h := by
  obtain ⟨t,ht⟩ := exists_optimal ramp_density hn inside
  constructor
  · rintro ⟨z,p,f,u,hp,lo,hi⟩
    have hz := G.bound_value rep ht u
    obtain ⟨v,hv,ev⟩ := ht.exists_mMin
    obtain ⟨q,hq,eq⟩ := ht.exists_mMax
    obtain ⟨_,uv,en⟩ := G.upper_optimum rep hv
    obtain ⟨_,uq,em⟩ := G.upper_optimum rep hq
    have a := G.compare rep lo uv
    have b := G.compare rep hi uq
    rw [en,ev] at a
    rw [em,eq] at b
    have h1 : (l:ℝ) ≤ mMin ramp X :=
      le_of_mul_le_mul_left (by linarith [hv.2 _ ht.1]) hp
    have h2 : (mMax ramp X:ℝ) ≤ h :=
      le_of_mul_le_mul_left (by linarith [hq.2 _ ht.1]) hp
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨p,hp,a,b⟩ := G.prices hn inside rep ht
    obtain ⟨f,u,_⟩ := G.upper_optimum rep ht
    have l' : (l:ℝ) ≤ mMin ramp X := by exact_mod_cast lo
    have h' : (mMax ramp X:ℝ) ≤ h := by exact_mod_cast hi
    obtain ⟨d,hd,hc⟩ := a
    obtain ⟨g,hg,he⟩ := b
    exact ⟨_,p,f,u,hp,⟨d,by linarith [mul_le_mul_of_nonneg_left l' hp.le],hc⟩,
      ⟨g,by linarith [mul_le_mul_of_nonneg_left h' hp.le],he⟩⟩


theorem min_le_iff (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (rep : G.Represents X w) (k : ℕ) :
    mMin ramp X ≤ k ↔ ∃ z f, G.BestFlow z f ∧ G.number f ≤ (k : ℝ) := by
  constructor
  · intro hk
    obtain ⟨_,ht⟩ := exists_optimal ramp_density hn inside
    obtain ⟨s,hs,eq⟩ := ht.exists_mMin
    obtain ⟨f,u,hf⟩ := G.upper_optimum rep hs
    refine ⟨_,f,⟨G.lower_optimum rep hs,u⟩,?_⟩
    rw [hf,eq]
    exact_mod_cast hk
  · rintro ⟨z,f,h,le⟩
    exact_mod_cast (G.best_bounds hn inside rep h).1.trans le

theorem le_max_iff (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (rep : G.Represents X w) (k : ℕ) :
    k ≤ mMax ramp X ↔ ∃ z f, G.BestFlow z f ∧ (k : ℝ) ≤ G.number f := by
  constructor
  · intro hk
    obtain ⟨_,ht⟩ := exists_optimal ramp_density hn inside
    obtain ⟨s,hs,eq⟩ := ht.exists_mMax
    obtain ⟨f,u,hf⟩ := G.upper_optimum rep hs
    refine ⟨_,f,⟨G.lower_optimum rep hs,u⟩,?_⟩
    rw [hf,eq]
    exact_mod_cast hk
  · rintro ⟨z,f,h,le⟩
    exact_mod_cast le.trans (G.best_bounds hn inside rep h).2

theorem one_iff (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (rep : G.Represents X w) :
    G.OneCount ↔ mMin ramp X = mMax ramp X := by
  obtain ⟨t,ht⟩ := exists_optimal ramp_density hn inside
  constructor
  · rintro ⟨z,p,d,f,u,hp,lo,hi⟩
    obtain ⟨v,hv,ev⟩ := ht.exists_mMin
    obtain ⟨q,hq,eq⟩ := ht.exists_mMax
    obtain ⟨_,uv,en⟩ := G.upper_optimum rep hv
    obtain ⟨_,uq,em⟩ := G.upper_optimum rep hq
    have a := G.compare rep lo uv
    have b := G.compare rep hi uq
    rw [en,ev] at a
    rw [em,eq] at b
    have h : (mMax ramp X : ℝ) ≤ mMin ramp X := le_of_mul_le_mul_left
      (by linarith [G.bound_value rep ht u, hv.2 _ ht.1, hq.2 _ ht.1]) hp
    exact le_antisymm (ht.mMin_le.trans ht.le_mMax) (by exact_mod_cast h)
  · intro eq
    obtain ⟨p,hp,a,b⟩ := G.prices hn inside rep ht
    obtain ⟨f,u,_⟩ := G.upper_optimum rep ht
    rw [eq] at a
    exact ⟨_,p,_,f,u,hp,a,b⟩

theorem two_iff (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (rep : G.Represents X w) :
    G.TwoCounts ↔ mMin ramp X < mMax ramp X := by
  constructor
  · rintro ⟨z,f,g,d,u,v,h⟩
    have lo := (G.best_bounds hn inside rep (f := f) ⟨d,u⟩).1
    have hi := (G.best_bounds hn inside rep (f := g) ⟨d,v⟩).2
    have : (mMin ramp X : ℝ) < mMax ramp X := by linarith
    exact_mod_cast this
  · intro h
    obtain ⟨t,ht⟩ := exists_optimal ramp_density hn inside
    obtain ⟨v,hv,ev⟩ := ht.exists_mMin
    obtain ⟨q,hq,eq⟩ := ht.exists_mMax
    obtain ⟨f,uv,en⟩ := G.upper_optimum rep hv
    obtain ⟨g,uq,em⟩ := G.upper_optimum rep hq
    rw [le_antisymm (hq.2 _ hv.1) (hv.2 _ hq.1)] at uq
    refine ⟨_,f,g,G.lower_optimum rep hv,uv,uq,?_⟩
    rw [en,ev,em,eq]
    exact_mod_cast Nat.succ_le_of_lt h

end LinearZero.Cone.Graph
