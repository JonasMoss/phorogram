module

public import Count.PhysicalCross
public import Count.BufferEnergy
public import Count.FlatBlock
public import Count.LowerScale

/-! A successful block contributes many distinct occupied bins to every
near-minimizer. Only the central windows need to be disjoint. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {allowed : ℝ → Prop} {B : Bins}
  {ε T H L p d γ ρ η β κ : ℝ}

/-- A property of the sample alone, independent of the allowed knots and fit. -/
def GoodBlock {n : ℕ} (X : Fin n → ℝ) (T H L d γ η β p : ℝ) : Prop :=
  FlatBlock X T (blockCenter X T p) H L p d γ ∧
  GoodCrossings η β (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (sampleTimes n X))

theorem NearFit.block_crossings_of_fine (h : NearFit X allowed B ε) (hall : ∀ x, OnGrid G x → allowed x)
    (a : BufferParams η H L d ρ γ) (grid : 0 < G) (time : 0 < T) (cube : (n:ℝ) = T^3)
    (fine : 2*T/(G:ℝ) ≤ ρ/2) (tol : (n:ℝ)*ε ≤ d^3) (intensity : 1 ≤ (n:ℝ)*(d/T))
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective (sampleTimes n X).2)
    (b : GoodBlock X T H L d γ η β p) :
    ∃ S : Finset ℝ, β*T*√d ≤ (S.card:ℝ) ∧ ∀ x ∈ S, T*cdf x ∈ Ioc p (p+d) ∧
      ∃ e ∈ B, x ∈ Icc e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x ∧
        (n:ℝ)*sampleLoss X e.1 e.2 ≤ 3/4 := by
  obtain ⟨l,r,hl,hlr,hr,hk,hk',hl₀,hl₁,hr₁,hz,hcost⟩ :=
    h.buffer_loss a b.1 hall grid time cube fine tol
  obtain ⟨hu,ha⟩ := h.valid.buffer_energy hl hlr hr hk hk' time cube hx hcost hz
    hl₀ hl₁ hr₁ a.hd a.hd1 a.eta a.anchor a.energy a.swing
  obtain ⟨S,hs,hS⟩ := physical_crossings time cube a.hd intensity hx hi h.valid b.2 hu ha
  refine ⟨S,hs,fun x hmem => ?_⟩
  obtain ⟨ht,e,he,hxe,hc⟩ := hS x hmem
  exact ⟨ht,e,he,Ico_subset_Icc_self hxe,hc,
    (h.valid.buffer_bin_cost hl hlr hr hk hk' time hcost hl₁ hr₁ a.hd he hxe ht).trans a.cheap⟩

theorem NearFit.block_crossings (h : NearFit X allowed B ε) (hall : ∀ x, OnGrid G x → allowed x)
    (a : BufferParams η H L d ρ γ) (w : LowerScale n G T ε d ρ β κ)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective (sampleTimes n X).2)
    (b : GoodBlock X T H L d γ η β p) :
    ∃ S : Finset ℝ, β*T*√d ≤ (S.card:ℝ) ∧ ∀ x ∈ S, T*cdf x ∈ Ioc p (p+d) ∧
      ∃ e ∈ B, x ∈ Icc e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x ∧
        (n:ℝ)*sampleLoss X e.1 e.2 ≤ 3/4 :=
  h.block_crossings_of_fine hall a w.grid w.time w.cube w.fine w.tol w.intensity hx hi b

/-- Apply separation once to the union. The crossing locations may depend on
the fitted histogram and the selected blocks may depend on the data. -/
theorem NearFit.blocks_le_occupied (h : NearFit X allowed B ε) (hall : ∀ x, OnGrid G x → allowed x)
    (a : BufferParams η H L d ρ γ) (w : LowerScale n G T ε d ρ β κ)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective (sampleTimes n X).2)
    {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (hd : (s : Set ι).PairwiseDisjoint fun i => Ioc (t i) (t i+d))
    (hb : ∀ i ∈ s, GoodBlock X T H L d γ η β (t i)) :
    (s.card:ℝ) * (β*T*√d) ≤ occupied X B := by
  choose! S hcard hS using fun i hi' => h.block_crossings hall a w hx hi (hb i hi')
  have hdis : (s : Set ι).PairwiseDisjoint S := by
    intro i hi' j hj hij
    exact Finset.disjoint_left.mpr fun _ hxi hxj =>
      Set.disjoint_left.mp (hd hi' hj hij) (hS i hi' _ hxi).1 (hS j hj _ hxj).1
  have hcnt := h.crossings_le_occupied hall w.size w.grid w.beta w.split w.gain w.margin
    w.mesh w.error (s.biUnion S) (by
      intro x hmem
      obtain ⟨i,his,hxi⟩ := Finset.mem_biUnion.mp hmem
      exact (hS i his x hxi).2)
  rw [Finset.card_biUnion hdis] at hcnt
  calc
    _ = ∑ _i ∈ s, β*T*√d := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, ((S i).card:ℝ) := Finset.sum_le_sum hcard
    _ ≤ _ := by exact_mod_cast hcnt

end OracleCount
