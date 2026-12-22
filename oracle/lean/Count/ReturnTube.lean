module

public import Count.TubeProb
public import Count.TubePath

/-! Select one deterministic return target carrying a fixed fraction of the
central event, then use an independent tube in the next window. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

private lemma near_target {Z : ℝ → ℝ} {a b y z δ : ℝ}
    (h : LinearTube Z a b y (δ/2)) (hz : |z-y| ≤ δ/2) :
    LinearTube Z a b z δ := by
  intro s hs
  have he : Z (a+b*s) - Z a - s*z = (Z (a+b*s) - Z a - s*y) - s*(z-y) := by ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg hs.1]
  have hmul := (mul_le_of_le_one_left (abs_nonneg (z-y)) hs.2).trans hz
  linarith only [h s hs, hmul]

/-- A uniformly positive probability of returning to the start of the
central increment, conditional only through its bounded endpoint. -/
theorem return_tube {d δ M h : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hM : 0 < M) (hh : 0 < h) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 →
      0 ≤ p → p+2*d ≤ T → ∀ E : Set Batch, MeasurableSet[regionField (zone T p (p+d))] E →
      h ≤ (batchLaw n).real E →
      (∀ w ∈ E, |batchZ n T w (p+d) - batchZ n T w p| ≤ M) →
      ∃ F : Set Batch, MeasurableSet[regionField (zone T p (p+2*d))] F ∧
        q ≤ (batchLaw n).real F ∧ ∀ w ∈ F, w ∈ E ∧
          LinearTube (batchZ n T w) (p+d) d (batchZ n T w p - batchZ n T w (p+d)) δ := by
  obtain ⟨q, N, hq, htube⟩ := linear_tube hd (half_pos hδ) hM
  obtain ⟨S, hs, hf, hcov⟩ :=
    (isCompact_Icc (a := -M) (b := M)).finite_cover_balls (half_pos hδ)
  let C := hf.toFinset
  have hc : C.Nonempty := by
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hcov (show (0:ℝ) ∈ Icc (-M) M by
      exact ⟨neg_nonpos.mpr hM.le, hM.le⟩))
    exact ⟨y, hf.mem_toFinset.mpr hy⟩
  have hc0 : 0 < (C.card:ℝ) := by exact_mod_cast hc.card_pos
  refine ⟨h / C.card * q, N, by positivity, ?_⟩
  intro n T p hT hN hn hp hpT E he hm hb
  have hT0 := zero_lt_one.trans_le hT
  let A := zone T p (p+d)
  let B := zone T (p+d) (p+d+d)
  let R := zone T p (p+2*d)
  let Y (w : Batch) := batchZ n T w p - batchZ n T w (p+d)
  let D (y : ℝ) := E ∩ {w | |Y w - y| ≤ δ/2}
  have hA : MeasurableSet A := measurableSet_Ioc
  have hB : MeasurableSet B := measurableSet_Ioc
  have hR : MeasurableSet R := measurableSet_Ioc
  have hD (y : ℝ) : MeasurableSet[regionField A] (D y) := by
    let F := {k : ℕ | |-(((k:ℝ) - T^2*d)/T) - y| ≤ δ/2}
    have eq : {w | |Y w - y| ≤ δ/2} = countIn A ⁻¹' F := by
      ext w
      simp only [Y, mem_ofPred_eq, mem_preimage, F]
      rw [← neg_sub (batchZ n T w (p+d)), batchZ_inc hT0 hn (by linarith only [hd]),
        add_sub_cancel_left]
    unfold D
    rw [eq]
    exact he.inter (region_count hA hA Subset.rfl (Set.to_countable F).measurableSet)
  have hsub : E ⊆ ⋃ y ∈ C, D y := by
    intro w hw
    have hmem : Y w ∈ Icc (-M) M := by
      unfold Y
      rw [mem_Icc, ← abs_le, abs_sub_comm]
      exact hb w hw
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.mp (hcov hmem)
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    exact mem_iUnion₂.mpr ⟨y, hf.mem_toFinset.mpr hy, hw, hy'.le⟩
  have hsum : (∑ _ ∈ C, h / (C.card:ℝ)) ≤ ∑ y ∈ C, (batchLaw n).real (D y) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc0.ne']
    exact hm.trans ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le C D))
  obtain ⟨y, hy, hmD⟩ := Finset.exists_le_of_sum_le hc hsum
  have hym : |y| ≤ M := abs_le.mpr (hs (hf.mem_toFinset.mp hy))
  obtain ⟨H, hH, hqH, hgood⟩ := htube n T (p+d) y hT hN hn (add_nonneg hp hd.le)
    (by linarith only [hpT]) hym
  have hAR : A ⊆ R := Ioc_subset_Ioc le_rfl
    (div_le_div_of_nonneg_right (by linarith only [hd]) hT0.le)
  have hBR : B ⊆ R := Ioc_subset_Ioc
    (div_le_div_of_nonneg_right (by linarith only [hd]) hT0.le)
    (div_le_div_of_nonneg_right (by linarith) hT0.le)
  have hdis : Disjoint A B := Ioc_disjoint_Ioc_of_le le_rfl
  refine ⟨D y ∩ H, ?_, ?_, ?_⟩
  · exact (region_mono hA hR hAR _ (hD y)).inter (region_mono hB hR hBR _ hH)
  · rw [batchLaw, region_pair n hA hB hdis (hD y) hH]
    exact mul_le_mul hmD hqH hq.le measureReal_nonneg
  · rintro w ⟨⟨hw, hyw⟩, hh'⟩
    exact ⟨hw, near_target (hgood w hh') hyw⟩

end OracleCount
