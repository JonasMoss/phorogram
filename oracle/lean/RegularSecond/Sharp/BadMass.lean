module

public import RegularSecond.Sharp.Phase

/-! # The exceptional points have small mass -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace Layout
variable (L : Layout)

theorem measurableSet_bad (K g : ℕ) (h a : ℝ) : MeasurableSet (L.bad K g h a) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc.inter
    ((measurableSet_edge _ _ _).union (measurableSet_edge _ _ _))

theorem f_le_on {j : ℕ} {y : ℝ} (hy : y ∈ L.S j) : L.f y ≤ 2 * (L.p j / L.w j) := by
  rw [L.f_eq hy, bump, mul_comm]
  exact mul_le_mul_of_nonneg_right (psi_le _) (div_pos (L.p_pos j) (L.w_pos j)).le

theorem bad_mass {K g : ℕ} (hK : 0 < K) (hKg : (K:ℝ) * (1/2) ^ g ≤ 1) {h : ℝ} (hh : 0 < h)
    (h1 : h ≤ 1) (a : ℝ) : ∫ y in L.bad K g h a, L.f y ≤ 48 * K ^ 2 * (1/2) ^ g := by
  set R : ℝ := K * (1/2) ^ g with hR
  have hR0 : 0 ≤ R := by positivity
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  set B : ℕ → Set ℝ := fun j =>
    L.S j ∩ (edge h a (L.eta K g j) ∪ edge h (a - h / 2) (L.eta K g j)) with hB
  have mB (j : ℕ) : MeasurableSet (B j) := measurableSet_Icc.inter
    ((measurableSet_edge _ _ _).union (measurableSet_edge _ _ _))
  have dB : Pairwise (Function.onFun Disjoint B) := fun i j hij =>
    Set.disjoint_left.mpr fun x hi hj => L.not_mem hij hi.1 hj.1
  have hs := hasSum_integral_iUnion mB dB (L.integrable_f.integrableOn (s := ⋃ j, B j))
  let c : ℕ → ℝ := fun j => 16 * R * L.p j + if j ∈ Finset.range (2 * K) then 16 * R else 0
  have hc : HasSum c (16 * R * 1 + ∑ _j ∈ Finset.range (2 * K), 16 * R) := by
    refine (L.mass.mul_left (16 * R)).add ?_
    have h9 : HasSum (fun j => if j ∈ Finset.range (2 * K) then 16 * R else 0)
        (∑ j ∈ Finset.range (2 * K), if j ∈ Finset.range (2 * K) then 16 * R else 0) :=
      hasSum_sum_of_ne_finset_zero fun j hj => by simp only [hj, ite_false]
    have h10 : ∑ j ∈ Finset.range (2 * K), (if j ∈ Finset.range (2 * K) then 16 * R else 0) =
        ∑ _j ∈ Finset.range (2 * K), 16 * R :=
      Finset.sum_congr rfl fun j hj => by simp only [hj, ite_true]
    rwa [h10] at h9
  have hle (j : ℕ) : ∫ y in B j, L.f y ≤ c j := by
    have hw := L.w_pos j
    have hw1 := L.w_le j
    have hp := L.p_pos j
    have hη0 : 0 ≤ L.eta K g j := by unfold eta; split <;> positivity
    have hη2 : L.eta K g j ≤ 2 := by
      rw [eta, ← hR]
      have : L.w j + (if j < 2 * K then (1:ℝ) else 0) ≤ 2 := by split <;> linarith
      have h0 : 0 ≤ L.w j + (if j < 2 * K then (1:ℝ) else 0) := by split <;> linarith
      nlinarith
    have v1 := volume_edge_le hh a hη0 hη2 (by linarith : L.x j ≤ L.x j + L.w j)
    have v2 := volume_edge_le hh (a - h / 2) hη0 hη2 (by linarith : L.x j ≤ L.x j + L.w j)
    have v3 : volume.real (B j) ≤ 2 * (L.eta K g j * (L.w j + 3 * h)) := by
      simp only [hB, inter_union_distrib_left]
      refine (measureReal_union_le _ _).trans ?_
      rw [add_sub_cancel_left] at v1 v2
      simp only [S]; linarith
    have hfin : volume (B j) < ⊤ := (measure_mono inter_subset_left).trans_lt
      (by simpa only [S] using measure_Icc_lt_top)
    have v4 : ∫ y in B j, L.f y ≤ 2 * (L.p j / L.w j) * volume.real (B j) := by
      have := setIntegral_mono_on L.integrable_f.integrableOn
        (integrableOn_const (C := 2 * (L.p j / L.w j)) hfin.ne) (mB j)
        fun y hy => L.f_le_on hy.1
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    refine v4.trans ((mul_le_mul_of_nonneg_left v3 (by positivity)).trans ?_)
    have e1 : 2 * (L.p j / L.w j) * (2 * (L.eta K g j * (L.w j + 3 * h))) =
        4 * R * (L.w j + 3 * h) * L.p j +
          4 * R * (L.w j + 3 * h) * (L.p j / L.w j) * (if j < 2 * K then 1 else 0) := by
      rw [eta, ← hR]; field_simp; ring
    have e2 : 4 * R * (L.w j + 3 * h) ≤ 16 * R := by nlinarith
    rw [e1]
    simp only [c, Finset.mem_range]
    refine add_le_add (mul_le_mul_of_nonneg_right e2 hp.le) ?_
    split
    · rw [mul_one]
      have := mul_le_mul e2 (L.p_div_le j) (by positivity) (by positivity)
      linarith
    · simp
  have h3 := hasSum_le hle hs hc
  refine h3.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have : 48 * (K:ℝ) ^ 2 * (1/2) ^ g = 48 * K * R := by rw [hR]; ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hK1 hR0]

theorem flexible {K g : ℕ} (hK : 0 < K) (hKg : (K:ℝ) * (1/2) ^ g ≤ 1)
    (hg : ∀ i j, K ≤ j → i < j → L.e i + g ≤ L.e j) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (a : ℝ) :
    Flexible L.f L.S (Finset.Ico K (2 * K)) h a (L.bad K g h a) (48 * K ^ 2 * (1/2) ^ g)
      (K * (1/2) ^ g) where
  pos := hh
  le_one := h1
  meas _ := measurableSet_Icc
  meas_bad := L.measurableSet_bad K g h a
  bad_le := L.bad_mass hK hKg hh h1 a
  supp := L.supp
  sep := L.sep
  grid _ hF := L.grid_shift hK hg hh a hF

end Layout
end OracleCount.RegularSecond
