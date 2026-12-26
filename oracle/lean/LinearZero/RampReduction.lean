module

public import LinearZero.RampNetwork
public import LinearZero.RampBox

/-!
# Conic count tests for the sample itself

The network is determined by the observations. There is no supplied
layout, optimal histogram, certificate price or list of algebraic costs.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph.Table
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ}

def oracle (X : Fin n → ℝ) := network X (Run.model X)

def layout (hn : 0 < n) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) :
    (oracle X).Layout X where
  ready :=
    { reach := reachable inside _
      positive := fun e => Run.positive hn (edge_ok e).2.2.2
      fits := fun e => Run.fits hn (edge_ok e).2.2.2 }
  mark := Subtype.val
  node := node X
  src := rfl
  dst := node_mark (last_mem hn X)
  zero := fun _ => node_zero X
  last := rfl
  unpack := by
    intro e x hx
    obtain ⟨t,m,hm,hl⟩ := Run.unpack hn (edge_ok e).2.2.2 hx
    obtain ⟨u,head,seg,hc,he⟩ := prepend inside hm
    exact ⟨u,head,seg,hc,he.trans_le hl⟩
  pack := pack_record _ (fun h => Run.pack hn h)

variable (hn : 0 < n) (distinct : Function.Injective X)
  (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)

include hn distinct inside

theorem represents : ∃ w, (oracle X).Represents X w :=
  (oracle X).assemble hn distinct (fun i => Set.Ioo_subset_Icc_self (inside i)) (layout hn inside)


/-- The opposite thresholds set the unused bound to zero or n. -/
theorem reduction (k : ℕ) :
    let G := oracle X
    (mMin ramp X ≤ k ↔ ∃ z f, G.BestFlow z f ∧ G.number f ≤ (k:ℝ)) ∧
    (k ≤ mMax ramp X ↔ ∃ z f, G.BestFlow z f ∧ (k:ℝ) ≤ G.number f) ∧
    (G.OneCount ↔ mMin ramp X = mMax ramp X) ∧
    (G.TwoCounts ↔ mMin ramp X < mMax ramp X) ∧
    (G.Outer k n ↔ k ≤ mMin ramp X) ∧
    (G.Outer 0 k ↔ mMax ramp X ≤ k) := by
  intro G
  have h : ∀ i, X i ∈ Set.Icc (0:ℝ) 1 := fun i => Set.Ioo_subset_Icc_self (inside i)
  obtain ⟨_,rep⟩ := represents hn distinct inside
  obtain ⟨_,ho⟩ := exists_optimal ramp_density hn h
  obtain ⟨_,hm,eq⟩ := ho.exists_mMax
  have bound : mMax ramp X ≤ n := eq ▸ hm.1.bins_le
  exact ⟨G.min_le_iff hn h rep k,G.le_max_iff hn h rep k,G.one_iff hn h rep,
    G.two_iff hn h rep, by simp [G.outer_iff hn h rep,bound],by simp [G.outer_iff hn h rep]⟩

theorem value_le_iff (z : ℝ) :
    (∃ s, IsPartition X s ∧ loss ramp n s ≤ z) ↔ ∃ f, (oracle X).Upper z f := by
  have h : ∀ i, X i ∈ Set.Icc (0:ℝ) 1 := fun i => Set.Ioo_subset_Icc_self (inside i)
  obtain ⟨w,rep⟩ := represents hn distinct inside
  obtain ⟨s,ho⟩ := exists_optimal ramp_density hn h
  constructor
  · rintro ⟨t,ht,le⟩
    obtain ⟨f,hf,_⟩ := (oracle X).upper_optimum rep ho
    obtain ⟨flow,cost⟩ := ((oracle X).upper_iff rep.ready rep.costs _ _).mp hf
    exact ⟨f,((oracle X).upper_iff rep.ready rep.costs _ _).mpr
      ⟨flow,cost.trans ((ho.2 t ht).trans le)⟩⟩
  · rintro ⟨_,hu⟩
    exact ⟨s,ho.1,(oracle X).bound_value rep ho hu⟩

end LinearZero.Cone.Graph.Table
