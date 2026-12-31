module
public import GridCounts.ConeDensityTrial
public import GridCounts.ConeLoss
import Mathlib.Tactic

/-! # Centering the observed histogram mass

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 2. Subtract
the empirical prefix at the trial origin when testing the path. The
observed mass in the loss keeps its original prefix. Taking differences
of two grid values eliminates the random offset exactly.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Empirical cumulative mass on the support, with the same half-open
interval convention as the trial counts. -/
def observedMass (N : ℕ) (b : Batch) (x : ℝ) := (countIn (Ioc 0 x) b : ℝ) / N

theorem observedMass_sub {a d : ℝ} (ha : 0 ≤ a) (had : a ≤ d) (N : ℕ) (b : Batch) :
    observedMass N b d - observedMass N b a = (countIn (Ioc a d) b : ℝ) / N := by
  have h : countIn (Ioc 0 d) b = countIn (Ioc 0 a) b + countIn (Ioc a d) b := by
    rw [← Ioc_union_Ioc_eq_Ioc ha had]
    unfold countIn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : b.2 i ∈ Ioc 0 a
    · have hn : b.2 i ∉ Ioc a d := fun h' => h'.1.not_ge h.2
      simp [h,hn]
    · simp [h]
  rw [observedMass,observedMass,h,Nat.cast_add,← sub_div,add_sub_cancel_left]

/-- For the local coordinate x₀ + h z, scale observed mass by N c and
density by N c h. The identity holds for every batch. -/
theorem observedMass_centred {N : ℕ} {f : ℝ → ℝ} {S : Set ℝ} {x₀ h : ℝ}
    (hN : 0 < N) (hf : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hh : 0 < h)
    (hs : ∀ z ∈ S, x₀+h*z ∈ Icc 0 1) (c : ℝ) (b : Batch) :
    CentredOn S (fun z => N*c*observedMass N b (x₀+h*z))
      (fun z => N*c*h*f (x₀+h*z))
      (relativeCounts (densLaw f) N c (fun z => x₀+h*z) b) := by
  have hi (z) (hz : z ∈ S) : IntervalIntegrable f volume 0 (x₀+h*z) :=
    (hf.mono (Icc_subset_Icc le_rfl (hs z hz).2)).intervalIntegrable_of_Icc (hs z hz).1
  intro a ha d hd _
  simp only [relativeCounts,sub_sub_sub_cancel_right,centeredCount,observedMass]
  rw [densLaw_interval hf hl le_rfl (hs d hd).1 (hs d hd).2,
    densLaw_interval hf hl le_rfl (hs a ha).1 (hs a ha).2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul f hh.ne' x₀,
    smul_eq_mul,← intervalIntegral.integral_interval_sub_left (hi d hd) (hi a ha)]
  field_simp
  ring

end OracleCount.GridCone
