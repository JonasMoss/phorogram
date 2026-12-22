module

public import Count.WindowKnot
public import Count.LocalCrossing
public import Count.BufferBase
public import Count.Knots

/-! Transfer both margins of a jump crossing to the original sample.
At the window's left edge the centering count includes ties, while
at each crossing the empirical process uses strictly earlier points. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount

def blockCenter {n : ℕ} (X : Fin n → ℝ) (T p : ℝ) : ℝ :=
  ((∑ i, if cdf (X i) ≤ p/T then (1:ℝ) else 0) - (n:ℝ)*(p/T))/T

def centerCurve {n : ℕ} (X : Fin n → ℝ) (B : Bins) (T p d : ℝ) : ℝ → ℝ :=
  fun s => (fitCurve X B T (p+d*s) - blockCenter X T p)/√d

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {T p d η β x : ℝ}

theorem block_sqrt (hT : 0 < T) (hn : (n:ℝ) = T^3) (d : ℝ) :
    √((n:ℝ)*(d/T)) = T*√d := by
  rw [hn,show T^3 * (d/T) = T^2*d by field_simp, sqrt_mul (sq_nonneg T), sqrt_sq hT.le]

private theorem physical_jump (hi : Function.Injective (sampleTimes n X).2) (i : Fin n) :
    rightCDF X (X i) = leftCDF X (X i) + 1/n := by
  have heq (j : Fin n) : (if X j ≤ X i then (1:ℝ) else 0) =
      (if X j < X i then 1 else 0) + (if j = i then 1 else 0) := by
    rcases lt_trichotomy (X j) (X i) with h | h | h
    · have hj : j ≠ i := fun e => h.ne (congrArg X e)
      simp [h,h.le,hj]
    · have hj : j = i := hi (show cdf (X j) = cdf (X i) by rw [h])
      simp [hj]
    · have hj : j ≠ i := fun e => h.ne (congrArg X e.symm)
      simp [h.not_ge,h.not_gt,hj]
  simp_rw [rightCDF,leftCDF,heq,Finset.sum_add_distrib]
  simp [add_div]

/-- The common vertical centering cancels in the crossing inequalities. -/
theorem centered_preState (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hd : 0 < d) (hm : 1 ≤ (n:ℝ)*(d/T))
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective (sampleTimes n X).2)
    (hx' : x ∈ Icc (0:ℝ) 1) (hw : cdf x ∈ Ioc (p/T) (p/T+d/T)) (B : Bins) :
    preState (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (sampleTimes n X))
        ((cdf x-p/T)/(d/T)) - centerCurve X B T p d ((cdf x-p/T)/(d/T)) =
      (n:ℝ)*(leftCDF X x - ∫ z in (0:ℝ)..x, histogram X B z) / √((n:ℝ)*(d/T)) := by
  have hleft : leftCDF X x = before (sampleTimes n X) (cdf x) / n := by
    change leftCDF X x = (∑ i, if cdf (X i) < cdf x then (1:ℝ) else 0) / n
    simp_rw [fun i => strictMonoOn_cdf.lt_iff_lt (Ioo_subset_Icc_self (hx i)) hx']
    rfl
  have hpre := window_preState hi (div_pos hd hT) hm hw
  change preState (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (sampleTimes n X))
    ((cdf x-p/T)/(d/T)) = (before (sampleTimes n X) (cdf x) - (n:ℝ)*cdf x -
    ((∑ i, if cdf (X i) ≤ p/T then (1:ℝ) else 0) - (n:ℝ)*(p/T))) / √((n:ℝ)*(d/T)) at hpre
  rw [hpre,centerCurve,show p+d*((cdf x-p/T)/(d/T)) = T*cdf x by field_simp; ring,
    fitCurve_eq X B hT hx',hleft,blockCenter,block_sqrt hT hn,hn]
  field_simp
  ring

theorem physical_crossings (hT : 0 < T) (hn : (n:ℝ) = T^3) (hd : 0 < d)
    (hm : 1 ≤ (n:ℝ)*(d/T)) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective (sampleTimes n X).2) (hB : PartitionOn allowed B)
    (hg : GoodCrossings η β (1/√((n:ℝ)*(d/T)))
      (windowJumps (p/T) (d/T) (sampleTimes n X)))
    (hu : HasEnergyOn (centerCurve X B T p d) 0 1 (η^2))
    (ha : ∀ t ∈ Icc (0:ℝ) 1, |centerCurve X B T p d t| ≤ η) :
    ∃ S : Finset ℝ, β*T*√d ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, T*cdf x ∈ Ioc p (p+d) ∧
        ∃ e ∈ B, x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x := by
  let D := √((n:ℝ)*(d/T))
  let τ := windowJumps (p/T) (d/T) (sampleTimes n X)
  let u := centerCurve X B T p d
  let A := crossings (1/D) β τ u
  have hD : 0 < D := sqrt_pos.mpr (zero_lt_one.trans_le hm)
  have hn₀ : 0 < (n:ℝ) := hn.symm ▸ pow_pos hT 3
  have lift (t : ℝ) (ht : t ∈ A) :
      ∃ x, (cdf x - p/T)/(d/T) = t ∧ T*cdf x ∈ Ioc p (p+d) ∧
        ∃ e ∈ B, x ∈ Ico e.1 e.2 ∧ RobustCrossing X e.1 e.2 (β/n) x := by
    obtain ⟨ht',hpre,hpost⟩ := Finset.mem_filter.mp ht
    rw [postState_eq, ite_eq_left ht'] at hpost
    have hmem := ht'
    unfold τ windowJumps at hmem
    rw [ite_eq_left hi] at hmem
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hmem
    have hw : cdf (X i) ∈ Ioc (p/T) (p/T+d/T) := (Finset.mem_filter.mp hi').2
    refine ⟨X i,rfl,?_,?_⟩
    · rw [← add_div] at hw
      exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ hT).mp hw.1,
        by rw [mul_comm]; exact (le_div_iff₀ hT).mp hw.2⟩
    obtain ⟨e,he,hie⟩ := hB.covers _ (Ioo_subset_Ico_self (hx i))
    refine ⟨e,he,hie,?_⟩
    rw [hB.crossing_iff (fun j => (hx j).1.le) he (Ico_subset_Icc_self hie),
      physical_jump hi i]
    let F := ∫ z in (0:ℝ)..X i, histogram X B z
    let s := (cdf (X i)-p/T)/(d/T)
    have eq : preState (1/D) τ s - u s = (n:ℝ)*(leftCDF X (X i) - F)/D :=
      centered_preState hT hn hd hm hx hi (Ioo_subset_Icc_self (hx i)) hw B
    change preState (1/D) τ s - u s < -β*(1/D) at hpre
    change β*(1/D) < preState (1/D) τ s + 1/D - u s at hpost
    rw [eq] at hpre
    rw [add_sub_right_comm,eq] at hpost
    change leftCDF X (X i) + β/n ≤ F ∧ F + β/n ≤ leftCDF X (X i) + 1/n
    field_simp at hpre hpost ⊢
    constructor <;> linarith only [hpre,hpost]
  choose! f hf using lift
  have hinj : InjOn f (↑A : Set ℝ) := by
    intro t ht s hs h
    rw [← (hf t ht).1,h,(hf s hs).1]
  refine ⟨A.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    have h := hg.2 _ hu ha
    change β/(1/D) ≤ (A.card:ℝ) at h
    unfold D at h
    rw [div_div_eq_mul_div,div_one,block_sqrt hT hn,← mul_assoc] at h
    exact h
  · intro x hx'
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx'
    exact (hf t ht).2

end OracleCount
