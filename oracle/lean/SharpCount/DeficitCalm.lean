module

public import SharpCount.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Tactic

/-! # A small cover of the intervals with a large mean

The weak type bound for the maximal function, for intervals of length at least η. Because of this
lower bound finitely many intervals are enough, as Lemma 6 requires. -/

open MeasureTheory Set Metric
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

/-- The intervals of length at least η on which F has a mean above κ lie in a finite union of
intervals of total length at most 4/κ times the integral of F. -/
theorem exists_cover {F : ℝ → ℝ} (h0 : ∀ x, 0 ≤ F x) (hF : IntervalIntegrable F volume 0 1)
    {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) : ∃ s : Finset (ℝ × ℝ),
    volume.real (⋃ p ∈ s, Icc p.1 p.2) ≤ 4/κ * ∫ x in (0:ℝ)..1, F x ∧
    ∀ l r, 0 ≤ l → r ≤ 1 → η ≤ r-l → κ*(r-l) < ∫ x in l..r, F x →
      Icc l r ⊆ ⋃ p ∈ s, Icc p.1 p.2 := by
  classical
  let t : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ≤ 1 ∧ η ≤ p.2-p.1 ∧
    κ*(p.2-p.1) < ∫ x in p.1..p.2, F x}
  let c (p : ℝ × ℝ) := (p.1+p.2)/2
  let r (p : ℝ × ℝ) := (p.2-p.1)/2
  have hball (p : ℝ × ℝ) : closedBall (c p) (r p) = Icc p.1 p.2 := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> simp only [c, r] <;> ring
  obtain ⟨u, hut, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    t c r (1/2) (fun p hp => by have := hp.1; have := hp.2.1; simp only [r]; linarith)
    4 (by norm_num)
  simp only [hball] at hud hcov
  have hF' : IntegrableOn F (Icc 0 1) :=
    (integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hF)
  have eF {a b : ℝ} (h : a ≤ b) : ∫ x in a..b, F x = ∫ x in Icc a b, F x := by
    rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]
  -- a finite part of the family has bounded total length
  have key (w : Finset (ℝ × ℝ)) (hw : (w : Set (ℝ × ℝ)) ⊆ u) :
      κ*∑ p ∈ w, (p.2-p.1) ≤ ∫ x in (0:ℝ)..1, F x := by
    have hle (p) (hp : p ∈ w) : p.1 ≤ p.2 := by
      have := (hut (hw hp)).2.2.1; linarith
    have hsub (p) (hp : p ∈ w) : Icc p.1 p.2 ⊆ Icc 0 1 :=
      Icc_subset_Icc (hut (hw hp)).1 (hut (hw hp)).2.1
    calc κ*∑ p ∈ w, (p.2-p.1) ≤ ∑ p ∈ w, ∫ x in Icc p.1 p.2, F x := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← eF (hle p hp)]; exact (hut (hw hp)).2.2.2.le
      _ = ∫ x in ⋃ p ∈ w, Icc p.1 p.2, F x := by
          rw [integral_biUnion_finset w (fun _ _ => measurableSet_Icc) (hud.subset hw)
            fun p hp => hF'.mono_set (hsub p hp)]
      _ ≤ ∫ x in Icc 0 1, F x :=
          setIntegral_mono_set hF' (ae_of_all _ h0)
            (ae_of_all _ fun _ hx => iUnion₂_subset hsub hx)
      _ = _ := (eF zero_le_one).symm
  have hfin : u.Finite := by
    by_contra hinf
    obtain ⟨k, hk⟩ := exists_nat_gt ((∫ x in (0:ℝ)..1, F x)/(κ*η))
    obtain ⟨w, hw, hwc⟩ := Set.Infinite.exists_subset_card_eq hinf k
    have h1 := Finset.card_nsmul_le_sum w (fun p : ℝ × ℝ => p.2-p.1) η
      fun p hp => (hut (hw hp)).2.2.1
    have h2 := key w hw
    rw [nsmul_eq_mul, hwc] at h1
    rw [div_lt_iff₀ (by positivity)] at hk
    have h3 := mul_le_mul_of_nonneg_left h1 hκ.le
    linarith
  let b (p : ℝ × ℝ) : ℝ × ℝ := (c p - 4*r p, c p + 4*r p)
  have hb (p : ℝ × ℝ) : closedBall (c p) (4*r p) = Icc (b p).1 (b p).2 :=
    Real.closedBall_eq_Icc
  refine ⟨hfin.toFinset.image b, ?_, fun l r' hl hr hlr hm => ?_⟩
  · rw [Finset.set_biUnion_finset_image]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h1 := key hfin.toFinset (by simp)
    have h2 : ∑ p ∈ hfin.toFinset, volume.real (Icc (b p).1 (b p).2) =
        4*∑ p ∈ hfin.toFinset, (p.2-p.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := (hut (hfin.mem_toFinset.mp hp)).2.2.1
      rw [Real.volume_real_Icc_of_le (by simp only [b, r]; linarith)]
      simp only [b, r]; ring
    rw [h2, div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  · obtain ⟨q, hq, hs⟩ := hcov (l,r') ⟨hl, hr, hlr, hm⟩
    refine hs.trans ?_
    rw [hb, Finset.set_biUnion_finset_image]
    exact subset_biUnion_of_mem (u := fun p => Icc (b p).1 (b p).2) (hfin.mem_toFinset.mpr hq)

end OracleCount.SharpCount
