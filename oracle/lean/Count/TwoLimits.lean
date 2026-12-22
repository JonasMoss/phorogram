module

public import Count.Nonattain
public import Count.TwoEvent
public import Count.FreeRange

/-! A positive-probability example where the limiting count is unique
although the loss has no unrestricted minimizer. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {X : Fin 2 → ℝ}

theorem two_limitCounts (hx : 700/1000 < X 0) (hxy : X 0 < X 1) (hy : X 1 < 705/1000) :
    limitCounts X = {2} := by
  obtain ⟨B,hB,_,hbetter⟩ := two_better hx hxy hy
  have hgap := sub_pos.mpr ((freeLoss_le X hB).trans_lt hbetter)
  have htwo (k) (hk : k ∈ limitCounts X) : k = 2 := by
    obtain ⟨C,hC,hl,rfl⟩ := mem_nearCounts.mp (mem_limitCounts.mp hk _ hgap)
    by_contra hne
    linarith only [hl,two_unit_le hx hxy hy hC hne]
  obtain ⟨k,hk⟩ := limitCounts_nonempty X
  ext j
  rw [Finset.mem_singleton]
  exact ⟨htwo j,fun hj => (hj.trans (htwo k hk).symm).symm ▸ hk⟩

theorem two_limits (hx : 700/1000 < X 0) (hxy : X 0 < X 1) (hy : X 1 < 705/1000) :
    freeMinCount X = 2 ∧ freeMaxCount X = 2 ∧
      ∀ᶠ G : ℕ in atTop, ∀ B, GridMinimizer X G B → occupied X B = 2 := by
  have h := two_limitCounts hx hxy hy
  obtain ⟨⟨i,hi,he⟩,⟨j,hj,hf⟩⟩ := free_counts_mem X
  simp only [h,Finset.mem_singleton] at hi hj
  refine ⟨by simpa [hi] using he,by simpa [hj] using hf,?_⟩
  simpa only [h,Finset.mem_singleton] using grid_eventually_in_limits X

theorem nonattainment_positive :
    ∃ E : Set (Fin 2 → ℝ), MeasurableSet E ∧ 0 < (iidLaw linearLaw 2).real E ∧
      ∀ X ∈ E, (¬ ∃ B, FreePartition B ∧ totalLoss X B = freeLoss X) ∧
        freeMinCount X = 2 ∧ freeMaxCount X = 2 := by
  refine ⟨_,two_sample_measurable,two_sample_positive,?_⟩
  rintro X ⟨hx,hxy,hy⟩
  obtain ⟨hl,hr,_⟩ := two_limits hx hxy hy
  refine ⟨?_,hl,hr⟩
  rintro ⟨B,hB,he⟩
  exact two_nonattain hx hxy hy ⟨B,nearFit_free_iff.mpr ⟨hB,by rw [he,add_zero]⟩⟩

/-- Swapping the observation labels leaves both loss and occupied count
unchanged. This puts the example in order-statistic form. -/
theorem two_order_stats (hlo : 700/1000 < min (X 0) (X 1))
    (hne : X 0 ≠ X 1) (hhi : max (X 0) (X 1) < 705/1000) :
    (¬ ∃ B, FreePartition B ∧ totalLoss X B = freeLoss X) ∧ limitCounts X = {2} := by
  let Y : Fin 2 → ℝ := ![min (X 0) (X 1),max (X 0) (X 1)]
  have hm (l r : ℝ) : sampleMass X l r = sampleMass Y l r := by
    simp only [sampleMass,Fin.sum_univ_two]
    rw [show Y 0 = min (X 0) (X 1) by rfl,show Y 1 = max (X 0) (X 1) by rfl]
    rcases lt_or_gt_of_ne hne with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
    · rw [min_eq_right h.le,max_eq_left h.le,add_comm]
  have hl (B) : totalLoss X B = totalLoss Y B := by simp only [totalLoss,sampleLoss,hm]
  have hf : freeLoss X = freeLoss Y := by simp only [freeLoss,hl]
  have hc (B) : occupied X B = occupied Y B := by simp only [occupied,hm]
  have hy : Y 0 < Y 1 := by
    change min (X 0) (X 1) < max (X 0) (X 1)
    rcases lt_or_gt_of_ne hne with h|h <;> simp [h.le,h]
  have hy₀ : 700/1000 < Y 0 := hlo
  have hy₁ : Y 1 < 705/1000 := hhi
  constructor
  · rintro ⟨B,hB,he⟩
    rw [hl,hf] at he
    exact two_nonattain hy₀ hy hy₁ ⟨B,nearFit_free_iff.mpr ⟨hB,by rw [he,add_zero]⟩⟩
  · rw [← two_limitCounts hy₀ hy hy₁]
    ext k
    simp only [mem_limitCounts,mem_nearCounts,hf,hl,hc]

end OracleCount
