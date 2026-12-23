module

public import GridCounts.Strip
public import H1Counts.Blocks

/-! Observations with small drift outside an exceptional set of times. The
crossing theorem with a small exceptional set is applied to all small vertical
shifts of the fitted curve. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {T p d η β : ℝ}

/-- Many observations outside D where the drift lies in a strip of height J+1. -/
theorem shifted_crossings_off {D : Set ℝ} (hT : 0 < T) (hn : (n:ℝ) = T^3) (hd : 0 < d)
    (hm : 1 ≤ (n:ℝ)*(d/T)) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective (sampleTimes n X).2) (hβ : 0 < β)
    (hg : GoodOff η β (1/√((n:ℝ)*(d/T))) D
      (windowJumps (p/T) (d/T) (sampleTimes n X)))
    (hu : HasEnergyOn (centerCurve X B T p d) 0 1 ((η/2)^2))
    (ha : ∀ t ∈ Icc (0:ℝ) 1, |centerCurve X B T p d t| ≤ η/2)
    (J : ℕ) (hJ : (J:ℝ)*(1/√((n:ℝ)*(d/T))) ≤ η/2) :
    J*(β*T*√d) ≤ ((Finset.univ.filter fun i : Fin n =>
      T*cdf (X i) ∈ Ioc p (p+d) ∧
        (cdf (X i)-p/T)/(d/T) ∉ D ∧ |drift X B (X i)| ≤ J+1).card:ℝ) := by
  let K := √((n:ℝ)*(d/T))
  let ε := 1/K
  let τ := windowJumps (p/T) (d/T) (sampleTimes n X)
  let u := centerCurve X B T p d
  let A (j : ℕ) := (crossings ε β τ (fun x => u x + j*ε)).filter (· ∉ D)
  have hK : 0 < K := sqrt_pos.mpr (zero_lt_one.trans_le hm)
  have hε : 0 < ε := by unfold ε; positivity
  have hcard (j : ℕ) (hj : j ∈ Finset.range J) : β*T*√d ≤ ((A j).card:ℝ) := by
    have hjJ : (j:ℝ)*ε ≤ η/2 := by
      have : (j:ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact (mul_le_mul_of_nonneg_right this hε.le).trans hJ
    have hj0 : 0 ≤ (j:ℝ)*ε := by positivity
    have h := hg.2 (fun x => u x + j*ε)
      ((hu.add_const _).mono le_rfl le_rfl (by nlinarith)) (by
        intro t ht
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hj0]
        linarith [ha t ht])
    change β/(1/K) ≤ ((A j).card:ℝ) at h
    unfold K at h
    rw [div_div_eq_mul_div,div_one,block_sqrt hT hn,← mul_assoc] at h
    exact h
  have hcross {j : ℕ} {t : ℝ} (ht : t ∈ A j) : t ∈ τ ∧ t ∉ D ∧
      preState ε τ t - u t < j*ε ∧ j*ε < preState ε τ t - u t + ε := by
    obtain ⟨ht,hD⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht',h1,h2⟩ := Finset.mem_filter.mp ht
    rw [postState_eq,ite_eq_left ht'] at h2
    have : 0 < β*ε := by positivity
    exact ⟨ht',hD,by linarith,by linarith⟩
  have hdis : ((Finset.range J : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun t hti htj => ?_
    obtain ⟨_,_,h1,h2⟩ := hcross hti
    obtain ⟨_,_,h3,h4⟩ := hcross htj
    rcases Nat.lt_or_gt_of_ne hij with h|h
    · have h5 : ((i+1:ℕ):ℝ) ≤ j := by exact_mod_cast h
      push_cast at h5
      have := mul_le_mul_of_nonneg_right h5 hε.le
      linarith
    · have h5 : ((j+1:ℕ):ℝ) ≤ i := by exact_mod_cast h
      push_cast at h5
      have := mul_le_mul_of_nonneg_right h5 hε.le
      linarith
  let R := (Finset.range J).biUnion A
  have hR : J*(β*T*√d) ≤ (R.card:ℝ) := by
    unfold R
    rw [Finset.card_biUnion hdis]
    push_cast
    calc _ = ∑ _ ∈ Finset.range J, β*T*√d := by simp
      _ ≤ _ := Finset.sum_le_sum hcard
  refine hR.trans ?_
  have hsub : R ⊆ (Finset.univ.filter fun i : Fin n =>
      T*cdf (X i) ∈ Ioc p (p+d) ∧
        (cdf (X i)-p/T)/(d/T) ∉ D ∧ |drift X B (X i)| ≤ J+1).image
        (fun i => (cdf (X i)-p/T)/(d/T)) := by
    intro t ht
    obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hmem,hD,h1,h2⟩ := hcross hj'
    unfold τ windowJumps at hmem
    rw [ite_eq_left hi] at hmem
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hmem
    have hw : cdf (X i) ∈ Ioc (p/T) (p/T+d/T) := (Finset.mem_filter.mp hi').2
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hD,?_⟩,rfl⟩
    · rw [← add_div] at hw
      exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ hT).mp hw.1,
        by rw [mul_comm]; exact (le_div_iff₀ hT).mp hw.2⟩
    · have eq : preState ε τ ((cdf (X i)-p/T)/(d/T)) - u ((cdf (X i)-p/T)/(d/T)) =
          drift X B (X i)/K :=
        centered_preState hT hn hd hm hx hi (Ioo_subset_Icc_self (hx i)) hw B
      change preState ε τ ((cdf (X i)-p/T)/(d/T)) - u ((cdf (X i)-p/T)/(d/T)) < _ at h1
      change _ < preState ε τ ((cdf (X i)-p/T)/(d/T)) - u ((cdf (X i)-p/T)/(d/T)) + ε at h2
      rw [eq] at h1 h2
      have e1 : (j:ℝ)*ε = j/K := by unfold ε; ring
      have e2 : drift X B (X i)/K+ε = (drift X B (X i)+1)/K := by unfold ε; ring
      rw [e1] at h1 h2
      rw [e2] at h2
      have h3 := (div_lt_div_iff_of_pos_right hK).mp h1
      have h4 := (div_lt_div_iff_of_pos_right hK).mp h2
      have h5 : (j:ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
      have h6 : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have h7 : (0:ℝ) ≤ J := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

end OracleCount.GridFine
