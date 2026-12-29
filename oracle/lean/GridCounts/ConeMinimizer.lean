module
public import GridCounts.ConeLine
import Mathlib.Tactic

/-! # Attainment on every finite lattice interval

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Every candidate cost
is the sum over a subset of a finite set of edges, even when the bin
price is negative and the number of bins is free.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r : ℝ}

theorem finite_best_path (F : ℝ → ℝ → ℝ) (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (hs : (S ∩ Icc l r).Finite) :
    ∃ (x : ℕ → ℝ) (n : ℕ), x 0 = l ∧ x n = r ∧ BestPath S F x n := by
  classical
  let C := {v | ∃ (x : ℕ → ℝ) (n : ℕ), x 0 = l ∧ x n = r ∧ (∀ i ≤ n, x i ∈ S) ∧
    (∀ i < n, x i < x (i+1)) ∧ pathCost F x 0 n = v}
  let edges := (hs.prod hs).toFinset
  let cost := fun s : Finset (ℝ × ℝ) => ∑ e ∈ s, F e.1 e.2
  have hc : C.Finite := by
    refine (edges.powerset.finite_toSet.image cost).subset ?_
    rintro _ ⟨x,n,h0,hn,hm,hi,rfl⟩
    have hmono : StrictMonoOn x (Iic n) :=
      strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ hi' => hi i hi'
    have hv (i) (h : i ≤ n) : x i ∈ S ∩ Icc l r := by
      rw [← h0,← hn]
      exact ⟨hm _ h, hmono.monotoneOn (Nat.zero_le n) h (Nat.zero_le i),
        hmono.monotoneOn h (le_refl n) h⟩
    let e := fun i => (x i,x (i+1))
    refine ⟨(Finset.Ico 0 n).image e, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      obtain ⟨i,hk,rfl⟩ := Finset.mem_image.mp hp
      have hi' := (Finset.mem_Ico.mp hk).2
      exact (hs.prod hs).mem_toFinset.mpr ⟨hv i hi'.le,hv (i+1) hi'⟩
    · have inj : InjOn e ↑(Finset.Ico 0 n) := by
        intro i hi j hj he
        exact hmono.injOn (Finset.mem_Ico.mp hi).2.le (Finset.mem_Ico.mp hj).2.le
          (congrArg Prod.fst he)
      unfold cost
      rw [Finset.sum_image inj]
      rfl
  have hn : hc.toFinset.Nonempty := by
    let x := fun i : ℕ => if i = 0 then l else r
    refine ⟨pathCost F x 0 1,hc.mem_toFinset.mpr ⟨x,1,rfl,rfl,?_,?_,rfl⟩⟩
    · intro i _
      unfold x
      split <;> assumption
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact hlr
  obtain ⟨v,hv,hmin⟩ := hc.toFinset.exists_min_image id hn
  obtain ⟨x,n,h0,hn,hm,hi,rfl⟩ := hc.mem_toFinset.mp hv
  refine ⟨x,n,h0,hn,hm,hi,?_⟩
  intro y m hy hz hym hyi
  exact hmin _ (hc.mem_toFinset.mpr ⟨y,m,hy.trans h0,hz.trans hn,hym,hyi,rfl⟩)

theorem lattice_best_path (F : ℝ → ℝ → ℝ) {a u : ℝ} (hu : 0 < u)
    (hl : l ∈ latticeSites a u) (hr : r ∈ latticeSites a u) (hlr : l < r) :
    ∃ (x : ℕ → ℝ) (n : ℕ), x 0 = l ∧ x n = r ∧ BestPath (latticeSites a u) F x n :=
  finite_best_path F hl hr hlr (by simpa using latticeSites_finite a l (r-l) hu)

end OracleCount.GridCone
