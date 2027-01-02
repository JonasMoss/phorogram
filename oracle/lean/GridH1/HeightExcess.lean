module

public import GridH1.Excess

/-! Localize the excess by height cell by cell. A single global loss
pays for all cells discarded, independently of the number of bins. -/
open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {n G m : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {A B a r K v : ℝ} {t : ℕ → ℕ}

def heightSites (X : Fin n → ℝ) (P : Bins) (f g : ℝ → ℝ) (A B a : ℝ)
    (G L U Q : ℕ) (r v : ℝ) : Finset ℕ :=
  (slopeSites X P g A B a G L U Q r).filter fun j => G*cellErr f X P G j < v^2

def heightExcess (X : Fin n → ℝ) (P : Bins) (f g : ℝ → ℝ) (A B a : ℝ)
    (G m : ℕ) (t : ℕ → ℕ) (Q : ℕ) (r K v : ℝ) : ℝ :=
  ∑ i ∈ fullIndices X G m t, max 0
    (((heightSites X P f g A B a G (t i) (t (i+1)) Q r v).card:ℝ) - K*criticalSize n G)

theorem height_witness {L U Q j : ℕ} (hp : PartitionOn (OnGrid G) P)
    (hf : Continuous f) (hG : 0 < G) (hv : 0 < v)
    (he : ((L:ℝ)/G,(U:ℝ)/G) ∈ P) (hj : j ∈ heightSites X P f g A B a G L U Q r v) :
    ∃ x ∈ Icc ((j:ℝ)/G) (((j+1:ℕ):ℝ)/G),
      |f x - sampleHeight X ((L:ℝ)/G) ((U:ℝ)/G)| < v := by
  obtain ⟨hs,hloss⟩ := Finset.mem_filter.mp hj
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have hle := grid_le G (Nat.le_succ j)
  let y := sampleHeight X ((L:ℝ)/G) ((U:ℝ)/G)
  have eq : cellErr f X P G j = ∫ x in ((j:ℝ)/G)..(((j+1:ℕ):ℝ)/G), (f x - y)^2 := by
    unfold cellErr
    rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle,
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
    have hy : histogram X P z = y := hp.histogram_eq X he
      ⟨(grid_le G hl).trans hz.1,hz.2.trans_le (grid_le G hu)⟩
    rw [hy]; ring
  by_contra! h
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hle (f := fun _ => v^2)
    (g := fun x => (f x-y)^2) intervalIntegrable_const
    (((hf.sub continuous_const).pow 2).intervalIntegrable _ _) (by
      intro x hx
      have hh : v ≤ |f x-y| := h x hx
      exact (pow_le_pow_left₀ hv.le hh 2).trans_eq (sq_abs _))
  rw [← eq,intervalIntegral.integral_const,smul_eq_mul] at h1
  push_cast at h1
  have hg : (0:ℝ) < G := by positivity
  rw [add_div,add_sub_cancel_left,one_div,inv_mul_le_iff₀ hg] at h1
  exact (not_lt.mpr h1) hloss

private theorem height_bin {L U Q : ℕ} (hv : 0 < v) :
    max 0 (((slopeSites X P g A B a G L U Q r).card:ℝ) - K*criticalSize n G) ≤
    max 0 (((heightSites X P f g A B a G L U Q r v).card:ℝ) - K*criticalSize n G) +
      (G/v^2:ℝ)*(∑ j ∈ Finset.Ico L U, cellErr f X P G j) := by
  let S := slopeSites X P g A B a G L U Q r
  let ok := fun j : ℕ => G*cellErr f X P G j < v^2
  let F := S.filter fun j => ¬ok j
  have h : (F.card:ℝ) ≤ (G/v^2:ℝ)*(∑ j ∈ Finset.Ico L U, cellErr f X P G j) := by
    calc (F.card:ℝ) = ∑ _j ∈ F, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ F, G/v^2*cellErr f X P G j := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
        exact le_of_not_gt (Finset.mem_filter.mp hj).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun i _ _ => cellErr_nonneg _ _ _ _ _)) (by positivity)
        exact fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hj).1).1).1
  refine le_trans ?_ (add_le_add le_rfl h)
  have eq : ((heightSites X P f g A B a G L U Q r v).card:ℝ) + F.card = S.card :=
    by exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) ok
  apply max_le
  · exact add_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  · refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
    unfold S at eq
    linarith

theorem slopeExcess_le_height {Q : ℕ} (s : GridSeq P G m t) (hp : PartitionOn (OnGrid G) P)
    (hf : Continuous f) (hG : 0 < G) (hv : 0 < v) :
    slopeExcess X P g A B a G m t Q r K ≤
      heightExcess X P f g A B a G m t Q r K v + G/v^2*lossOf f X P := by
  let J := fullIndices X G m t
  let E (j : ℕ) := ∑ e ∈ Finset.Ico (t j) (t (j+1)), cellErr f X P G e
  have total : ∑ j ∈ J, E j ≤ lossOf f X P := full_error s hp hf hG
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left total (by positivity)))
  unfold slopeExcess heightExcess
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => height_bin hv

end OracleCount.GridH1
