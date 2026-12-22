module

public import Count.GridSup

/-! Strict sublevels of the unrestricted infimum on one fixed sample. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {k : ℕ} {τ σ v : ℝ}

abbrev FreePartition (B : Bins) := PartitionOn (fun _ => True) B

theorem PartitionOn.free {allowed : ℝ → Prop} (h : PartitionOn allowed B) : FreePartition B :=
  ⟨h.proper,fun _ _ => ⟨trivial,trivial⟩,h.sep,h.covers⟩

def freeLoss (X : Fin n → ℝ) : ℝ := ⨅ C : {C : Bins // FreePartition C}, totalLoss X C.val

private theorem free_bdd (X : Fin n → ℝ) :
    BddBelow (range (fun C : {C : Bins // FreePartition C} => totalLoss X C.val)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨C,rfl⟩
  change 0 ≤ totalLoss X C.val
  rw [C.property.totalLoss_eq]
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)

theorem freeLoss_le {allowed : ℝ → Prop} (X : Fin n → ℝ) (h : PartitionOn allowed B) :
    freeLoss X ≤ totalLoss X B := ciInf_le (free_bdd X) ⟨B,h.free⟩

theorem freeLoss_lt_iff : freeLoss X < v ↔
    ∃ B, FreePartition B ∧ totalLoss X B < v := by
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_,(unit_partition (G := 1) (by decide)).free⟩⟩
  rw [freeLoss,ciInf_lt_iff (free_bdd X)]
  exact ⟨fun ⟨C,h⟩ => ⟨_,C.property,h⟩, fun ⟨C,hC,h⟩ => ⟨⟨C,hC⟩,h⟩⟩

theorem nearFit_free_iff :
    NearFit X (fun _ => True) B τ ↔ FreePartition B ∧ totalLoss X B ≤ freeLoss X + τ := by
  constructor
  · intro h
    refine ⟨h.valid,le_of_not_gt fun he => ?_⟩
    obtain ⟨C,hC,hl⟩ := freeLoss_lt_iff.mp (lt_sub_iff_add_lt.mpr he)
    linarith only [hl,h.bound C hC]
  · rintro ⟨h,hl⟩
    exact ⟨h,fun C hC => hl.trans (add_le_add (freeLoss_le X hC) le_rfl)⟩

def nearCounts (X : Fin n → ℝ) (τ : ℝ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun k => ∃ B, FreePartition B ∧
    totalLoss X B < freeLoss X + τ ∧ occupied X B = k

/-- Counts achievable arbitrarily close to the infimum on this sample. -/
def limitCounts (X : Fin n → ℝ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun k => ∀ τ : ℝ, 0 < τ → k ∈ nearCounts X τ

theorem mem_nearCounts : k ∈ nearCounts X τ ↔
    ∃ B, FreePartition B ∧ totalLoss X B < freeLoss X + τ ∧ occupied X B = k := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨B,hB,_,rfl⟩ := h
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB.occupied_le X))

theorem nearCounts_mono (h : τ ≤ σ) : nearCounts X τ ⊆ nearCounts X σ := by
  intro k hk
  obtain ⟨B,hB,hl,rfl⟩ := mem_nearCounts.mp hk
  exact mem_nearCounts.mpr ⟨B,hB,hl.trans_le (by linarith),rfl⟩

theorem nearCounts_nonempty (X : Fin n → ℝ) (hτ : 0 < τ) : (nearCounts X τ).Nonempty := by
  obtain ⟨B,hB,hl⟩ := freeLoss_lt_iff.mp (lt_add_of_pos_right (freeLoss X) hτ)
  exact ⟨_,mem_nearCounts.mpr ⟨B,hB,hl,rfl⟩⟩

theorem mem_limitCounts : k ∈ limitCounts X ↔ ∀ τ : ℝ, 0 < τ → k ∈ nearCounts X τ := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (h 1 zero_lt_one)).1,h⟩⟩

/-- Even the entire finite set of possible counts stabilizes. -/
theorem nearCounts_stable (X : Fin n → ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, nearCounts X τ = limitCounts X := by
  have hf : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.range (n+1),
      k ∈ nearCounts X τ → k ∈ limitCounts X := by
    apply (eventually_all_finset _).mpr
    intro k _
    by_cases hk : k ∈ limitCounts X
    · exact Eventually.of_forall fun _ _ => hk
    rw [mem_limitCounts] at hk
    push Not at hk
    obtain ⟨σ,hσ,hs⟩ := hk
    filter_upwards [Ioo_mem_nhdsGT hσ] with τ hτ
    exact fun ht => (hs (nearCounts_mono hτ.2.le ht)).elim
  filter_upwards [hf,self_mem_nhdsWithin] with τ ht hτ
  ext k
  exact ⟨fun h => ht k (Finset.mem_filter.mp h).1 h,fun h => mem_limitCounts.mp h τ hτ⟩

theorem limitCounts_nonempty (X : Fin n → ℝ) : (limitCounts X).Nonempty := by
  obtain ⟨τ,he,hτ⟩ := ((nearCounts_stable X).and self_mem_nhdsWithin).exists
  rw [← he]
  exact nearCounts_nonempty X hτ

end OracleCount
