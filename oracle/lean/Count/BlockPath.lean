module

public import Count.PhysicalCross

/-! The centered empirical path in probability time includes a jump at
its evaluation point. Its difference from the left-limit process is at
most one jump. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {T c x p d η β : ℝ}

theorem empZ_close (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hi : Function.Injective (sampleTimes n X).2) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hx' : x ∈ Icc (0:ℝ) 1) :
    |empZ X T c x - (blockCenter X T (T*cdf x) - c)| ≤ 1/T := by
  let S := Finset.univ.filter fun i => X i = x
  have hc : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi' j hj' => ?_
    have e : X i = X j := (Finset.mem_filter.mp hi').2.trans (Finset.mem_filter.mp hj').2.symm
    exact hi (congrArg cdf e)
  have he (i : Fin n) : (if cdf (X i) ≤ cdf x then (1:ℝ) else 0) =
      (if X i < x then 1 else 0) + (if X i = x then 1 else 0) := by
    simp only [strictMonoOn_cdf.le_iff_le (Ioo_subset_Icc_self (hx i)) hx']
    split_ifs <;> grind
  have h : empZ X T c x - (blockCenter X T (T*cdf x) - c) = -((S.card:ℝ)/T) := by
    rw [empZ, leftCDF, blockCenter, mul_div_cancel_left₀ _ hT.ne']
    simp_rw [he, Finset.sum_add_distrib]
    rw [Finset.sum_boole (fun i => X i = x), hn]
    unfold S
    field_simp
    ring
  rw [h,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (S.card:ℝ)/T)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hT.le

/-- The entire post-jump path in a window agrees with the increment of
the right-continuous global process, including at both endpoints. -/
theorem window_postState (hT : 0 < T) (hn : (n:ℝ) = T^3) (hd : 0 < d)
    (hi : Function.Injective (sampleTimes n X).2) {t : ℝ} (ht : t ∈ Icc p (p+d)) :
    postState (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (sampleTimes n X)) ((t-p)/d) =
      (blockCenter X T t - blockCenter X T p)/√d := by
  let w := sampleTimes n X
  let b := d/T
  have hb : 0 < b := div_pos hd hT
  have hinj : Function.Injective (fun i => (w.2 i - p/T) / b) := by
    intro i j hij
    exact hi (sub_left_injective ((div_left_inj₀ hb.ne').mp hij))
  have hcount : (∑ s ∈ windowJumps (p/T) b w, if s ≤ (t-p)/d then (1:ℝ) else 0) =
      (∑ i, if cdf (X i) ≤ t/T then (1:ℝ) else 0) -
      (∑ i, if cdf (X i) ≤ p/T then (1:ℝ) else 0) := by
    have ht' : t/T ∈ Icc (p/T) (p/T+b) := by
      unfold b
      rw [← add_div]
      exact ⟨div_le_div_of_nonneg_right ht.1 hT.le,div_le_div_of_nonneg_right ht.2 hT.le⟩
    have hw : Function.Injective w.2 := hi
    rw [windowJumps,ite_eq_left hw,Finset.sum_image hinj.injOn,Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (t-p)/d = (t/T-p/T)/b by unfold b; field_simp]
    simp only [div_le_div_iff_of_pos_right hb,sub_le_sub_iff_right,mem_Ioc]
    change (if p/T < cdf (X i) ∧ cdf (X i) ≤ p/T+b then
      if cdf (X i) ≤ t/T then (1:ℝ) else 0 else 0) = _
    obtain ⟨hl,hr⟩ := ht'
    split_ifs <;> grind
  rw [postState,hcount,blockCenter,blockCenter,block_sqrt hT hn,hn]
  field_simp
  ring_nf
  rw [sq_sqrt hd.le]

theorem blockCenter_bound (hT : 0 < T) (hn : (n:ℝ) = T^3) (hd : 0 < d) (hd1 : d ≤ 1)
    (hi : Function.Injective (sampleTimes n X).2)
    (hg : GoodCrossings η β (1/√((n:ℝ)*(d/T)))
      (windowJumps (p/T) (d/T) (sampleTimes n X))) :
    ∀ t ∈ Icc p (p+d), |blockCenter X T t - blockCenter X T p| ≤ 129 := by
  intro t ht
  have hs : (t-p)/d ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_one hd).mpr (by linarith [ht.2])⟩
  have h := hg.1 _ hs
  rw [window_postState hT hn hd hi ht, abs_div, abs_of_pos (sqrt_pos.mpr hd),
    div_le_iff₀ (sqrt_pos.mpr hd)] at h
  exact h.trans (mul_le_of_le_one_right (by norm_num) (sqrt_le_one.mpr hd1))

end OracleCount
