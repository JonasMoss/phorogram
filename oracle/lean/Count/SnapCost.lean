module

public import Count.WindowKnot

/-! A single comparator bin controlled by the pre-jump process in a
probability window. The endpoints of the bin may depend on the sample. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount

private lemma snap_endpoint {w : Batch} {a b K : ℝ}
    (hi : Function.Injective w.2) (ha : ∀ i, w.2 i ≠ a)
    (hb : 0 < b) (hn : 1 ≤ (w.1:ℝ)*b)
    (hK : ∀ t ∈ Icc (0:ℝ) 1, (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w) t)^2 ≤ K)
    {x : ℝ} (hx : x ∈ Icc a (a+b)) :
    (before w x - (w.1:ℝ)*x - (before w a - (w.1:ℝ)*a)) ^ 2 ≤ K * ((w.1:ℝ)*b) := by
  have hn0 := zero_lt_one.trans_le hn
  rcases hx.1.eq_or_lt with rfl | h
  · rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg ((sq_nonneg _).trans (hK 0 (left_mem_Icc.mpr zero_le_one))) hn0.le
  have ht : (x-a)/b ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h.le) hb.le, (div_le_one hb).mpr (by linarith [hx.2])⟩
  have hc : (∑ i, if w.2 i ≤ a then (1:ℝ) else 0) = before w a := by
    unfold before
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [le_iff_lt_or_eq, ha i]
  have hk := hK _ ht
  rw [window_preState hi hb hn ⟨h, hx.2⟩, hc, div_pow, sq_sqrt hn0.le] at hk
  exact (div_le_iff₀ hn0).mp hk

private lemma snap_leftCDF {n : ℕ} {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    leftCDF X t = before (sampleTimes n X) (cdf t) / n := by
  change leftCDF X t = (∑ i, if cdf (X i) < cdf t then (1:ℝ) else 0) / n
  simp_rw [fun i => strictMonoOn_cdf.lt_iff_lt (Ioo_subset_Icc_self (hx i)) ht]
  rfl

/-- Scaled comparator cost on an interval of physical length between
1/4 and 2, whose probability endpoints lie in the chosen window. -/
theorem snap_cost {n : ℕ} {X : Fin n → ℝ} {T a l r K : ℝ}
    (hT : 16 ≤ T) (hn : (n:ℝ) = T^3)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective (sampleTimes n X).2)
    (ha : ∀ i, cdf (X i) ≠ a) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hw : 1/4 ≤ T*(r-l)) (hw' : T*(r-l) ≤ 2)
    (hla : a ≤ cdf l) (hra : cdf r ≤ a+4/T)
    (hK : ∀ t ∈ Icc (0:ℝ) 1,
      (preState (1/√((n:ℝ)*(4/T))) (windowJumps a (4/T) (sampleTimes n X)) t)^2 ≤ K) :
    (n:ℝ)*sampleLoss X l r ≤ 1 + 64*K := by
  have ht : 0 < T := by linarith
  have hl' : l ∈ Icc (0:ℝ) 1 := ⟨hl, hlr.le.trans hr⟩
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hl.trans hlr.le, hr⟩
  have hc := (strictMonoOn_cdf hl' hr' hlr).le
  have hnb : (n:ℝ) * (4/T) = 4 * T^2 := by rw [hn]; field_simp
  have hnb' : 1 ≤ (n:ℝ) * (4/T) := by rw [hnb]; nlinarith
  have hK0 := (sq_nonneg _).trans (hK 0 (left_mem_Icc.mpr zero_le_one))
  let C (x : ℝ) := before (sampleTimes n X) x - (n:ℝ)*x
  have hC (x : ℝ) (h : x ∈ Icc a (a+4/T)) : (C x - C a)^2 ≤ K * (4*T^2) := by
    rw [← hnb]
    exact snap_endpoint hi ha (by positivity : 0 < 4/T) hnb' hK h
  have hs : ((C (cdf r) - C (cdf l)) / T)^2 ≤ 16*K := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    linarith only [hC (cdf l) ⟨hla, hc.trans hra⟩, hC (cdf r) ⟨hla.trans hc, hra⟩,
      sq_nonneg (C (cdf l) + C (cdf r) - 2*C a)]
  have hΔ : (C (cdf r) - C (cdf l)) / T =
      T^2 * (sampleMass X l r - (cdf r - cdf l)) := by
    rw [sampleMass_eq X hlr.le, snap_leftCDF hx hr', snap_leftCDF hx hl']
    unfold C
    rw [hn]
    field_simp
    ring
  rw [sampleLoss, scaled_binLoss hlr ht hn hΔ]
  apply add_le_add
  · rw [hn, ← mul_pow]
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ T*(r-l)) hw' 3]
  · apply (div_le_iff₀ (by linarith : 0 < T*(r-l))).mpr
    exact hs.trans (by linarith only [mul_le_mul_of_nonneg_left hw hK0])

end OracleCount
