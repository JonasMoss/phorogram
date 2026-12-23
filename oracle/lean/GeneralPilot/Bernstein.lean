module

public import GeneralPilot.Regular
public import GeneralPilot.Stochastic
public import Mathlib.Data.Nat.Choose.Sum

/-! # The cell-based Bernstein density pilot

A sample point in cell k contributes the density of a Beta(k+1,m-k)
variable, with k starting at zero and m cells.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot
namespace Bernstein

def basis (n k : ℕ) (x : ℝ) := x^k * (1-x)^(n-k) * n.choose k

theorem cont (n k : ℕ) : Continuous (basis n k) := by unfold basis; fun_prop

theorem partition (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), basis n k x) = 1 := by
  unfold basis
  rw [← add_pow, add_sub_cancel, one_pow]

theorem bounds (n k : ℕ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hk : k ≤ n) :
    basis n k x ∈ Icc (0:ℝ) 1 := by
  have h (i : ℕ) : 0 ≤ basis n i x := by
    have := hx.1
    have := sub_nonneg.mpr hx.2
    unfold basis
    positivity
  exact ⟨h k, (Finset.single_le_sum (f := fun i => basis n i x) (fun i _ => h i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans_eq (partition n x)⟩

/-- Adjacent basis polynomials have the same integral by a boundary term. -/
theorem adjacent {n k : ℕ} (hk : k < n) :
    (∫ x in (0:ℝ)..1, basis n k x) = ∫ x in (0:ℝ)..1, basis n (k+1) x := by
  have h₁ : (n.choose (k+1) : ℝ) * (k+1:ℝ) = n.choose k * ((n-k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  let v := fun x : ℝ => x^(k+1) * (1-x)^(n-k) * (n.choose k:ℝ)
  have hd (x : ℝ) : HasDerivAt v (((k:ℝ)+1) * (basis n k x - basis n (k+1) x)) x := by
    have h := (((hasDerivAt_id' x).pow (k+1)).mul
      (((hasDerivAt_id' x).const_sub 1).pow (n-k))).mul_const (n.choose k : ℝ)
    convert h using 1
    simp only [basis, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.sub_sub,
      Pi.pow_apply, mul_one, mul_neg]
    linear_combination -(x^(k+1) * (1-x)^(n-(k+1))) * h₁
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun x _ => hd x) ((((cont n k).sub (cont n (k+1))).const_mul _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((cont n k).intervalIntegrable _ _) ((cont n (k+1)).intervalIntegrable _ _)] at h
  have h0 : v 0 = 0 := by simp [v]
  have h1 : v 1 = 0 := by simp [v, zero_pow (by omega : n-k ≠ 0)]
  rw [h1, h0, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

theorem integral_basis {n k : ℕ} (hk : k ≤ n) :
    ((n:ℝ)+1) * (∫ x in (0:ℝ)..1, basis n k x) = 1 := by
  have he (i : ℕ) (hi : i ≤ n) : (∫ x in (0:ℝ)..1, basis n i x) =
      ∫ x in (0:ℝ)..1, basis n 0 x := by
    induction i with
    | zero => rfl
    | succ i ih => exact (adjacent (by omega : i < n)).symm.trans (ih (by omega))
  have h : (∫ x in (0:ℝ)..1, ∑ i ∈ Finset.range (n+1), basis n i x) = 1 := by
    simp [partition]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (cont n i).intervalIntegrable _ _)] at h
  rw [Finset.sum_congr rfl (fun i hi => he i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))] at h
  rw [he k hk]
  simpa using h

end Bernstein

/-- The mean of these kernel columns is the Bernstein density estimate. -/
def bernstein (m : ℕ) (x t : ℝ) := (m:ℝ) * Bernstein.basis (m-1) (meshTag m t) x

theorem bernstein_col (m : ℕ) (t : ℝ) :
    MemLp (fun x => bernstein m x t) 2 unitVol :=
  cont_memLp ((Bernstein.cont _ _).const_mul _)

theorem bernstein_good {m : ℕ} (hm : 0 < m) : GoodKernel 1 m (bernstein m) := by
  have h : (0:ℝ) < m := by positivity
  have hm1 : m-1+1 = m := by omega
  apply stochastic_good
  · unfold Function.uncurry bernstein Bernstein.basis
    have ht : Measurable fun z : ℝ × ℝ => meshTag m z.2 := (tag_meas m).comp measurable_snd
    exact measurable_select (s := fun z : ℝ × ℝ => meshTag m z.2)
      (φ := fun k z => m * Bernstein.basis (m-1) k z.1)
      (fun k => ht (measurableSet_singleton k))
      (fun k => (((Bernstein.cont _ k).comp continuous_fst).const_mul _).measurable)
  · intro x hx t ht
    have hk := (meshTag_spec hm ht).1
    have hb := Bernstein.bounds (m-1) (meshTag m t) hx (by omega)
    exact ⟨mul_nonneg h.le hb.1, mul_le_of_le_one_right h.le hb.2⟩
  · intro x _
    rw [← unit_int]
    have hi : IntervalIntegrable (bernstein m x) volume 0 1 :=
      memLp_ii (tag_memLp hm (fun i => m * Bernstein.basis (m-1) i x))
    rw [← sum_cells hm hi]
    have hp := Bernstein.partition (m-1) x
    rw [hm1] at hp
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hp
    have he : ∫ t in ((i:ℝ)/m)..(((i:ℝ)+1)/m), bernstein m x t =
        ∫ _t in ((i:ℝ)/m)..(((i:ℝ)+1)/m), m * Bernstein.basis (m-1) i x := by
      refine cell_congr fun t ht => ?_
      rw [bernstein, meshTag_eq hm ⟨ht.1,ht.2.le⟩]
    rw [he, intervalIntegral.integral_const, smul_eq_mul,
      show ((i:ℝ)+1)/m - (i:ℝ)/m = 1 / m by ring]
    field_simp
  · intro t ht
    have hk := (meshTag_spec hm ht).1
    have hb := Bernstein.integral_basis (by omega : meshTag m t ≤ m-1)
    rw [← Nat.cast_add_one, hm1] at hb
    rw [← unit_int]
    unfold bernstein
    rw [intervalIntegral.integral_const_mul]
    exact hb

end OracleCount.GeneralPilot
