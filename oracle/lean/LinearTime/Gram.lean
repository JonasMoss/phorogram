import GeneralPilot.Spline

/-! Local equations for one row of the inverse spline Gram matrix.
Integrating two affine functions leaves a tridiagonal system. -/
open MeasureTheory OracleCount.GeneralPilot
noncomputable section
namespace LinearTime
variable {J i k : ℕ}

private theorem inner_cell (hi : i < J) (c d : ℕ → ℝ) :
    6*J * (∫ x in ((i:ℝ)/J)..(((i:ℝ)+1)/J), hatSum J c x * hatSum J d x) =
      (2*c i + c (i+1))*d i + (c i + 2*c (i+1))*d (i+1) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  let l := (i:ℝ)/J
  let r := ((i:ℝ)+1)/J
  let e := fun k => c k - d k
  have h (x : ℝ) : 2 * (hatSum J c x * hatSum J d x) =
      ((hatSum J c x)^2 + (hatSum J d x)^2) - (hatSum J e x)^2 := by
    unfold e
    rw [hatSum_sub]
    ring
  have he : (∫ x in l..r, 2 * (hatSum J c x * hatSum J d x)) =
      ∫ x in l..r, ((hatSum J c x)^2 + (hatSum J d x)^2) - (hatSum J e x)^2 :=
    intervalIntegral.integral_congr fun x _ => h x
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hatSum_sq_integrable J c l r).add
      (hatSum_sq_integrable J d l r)) (hatSum_sq_integrable J e l r),
    intervalIntegral.integral_add (hatSum_sq_integrable J c l r)
      (hatSum_sq_integrable J d l r)] at he
  unfold l r at he
  rw [hatSum_sq_cell hi,hatSum_sq_cell hi,hatSum_sq_cell hi] at he
  unfold e at he
  field_simp at he
  linarith only [he]

def rhs (J i k : ℕ) : ℝ := if i = k then 6*J else 0

theorem local_eq (hJ : 0 < J) (hi : i ≤ J) (hk : k ≤ J) :
    let c := hatInv J i
    (if k < J then 2*c k + c (k+1) else 0) +
    (if 0 < k then c (k-1) + 2*c k else 0) = rhs J i k := by
  let c := hatInv J i
  let d := fun l : ℕ => if k = l then (1:ℝ) else 0
  have hd : hatSum J d = hat J k := by
    funext x
    simp [hatSum,d,Finset.sum_ite_eq,hk]
  have hm : (∫ x in (0:ℝ)..1, hatSum J c x * hatSum J d x) =
      if i = k then 1 else 0 := by
    rw [hd,hatSum_integral c ((hat_cont _ _).intervalIntegrable _ _)]
    exact hatInv_mul hJ (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
  have ht : (∑ l ∈ Finset.range J, ((2*c l + c (l+1))*d l + (c l + 2*c (l+1))*d (l+1))) =
      rhs J i k := by
    rw [← sum_cells hJ (show IntervalIntegrable
      (fun x => hatSum J c x * hatSum J d x) volume 0 1 from
        ((hatSum_cont J c).mul (hatSum_cont J d)).intervalIntegrable _ _) ] at hm
    have he := congrArg (fun a : ℝ => 6*J*a) hm
    simp only [Finset.mul_sum] at he
    rw [show rhs J i k = 6*J*(if i=k then (1:ℝ) else 0) by simp [rhs,mul_ite],← he]
    exact Finset.sum_congr rfl fun l hl => (inner_cell (Finset.mem_range.mp hl) c d).symm
  rw [Finset.sum_add_distrib] at ht
  have hL : (∑ l ∈ Finset.range J, (2*c l + c (l+1))*d l) =
      if k < J then 2*c k + c (k+1) else 0 := by
    simp [d,mul_ite,Finset.sum_ite_eq]
  have hR : (∑ l ∈ Finset.range J, (c l + 2*c (l+1))*d (l+1)) =
      if 0 < k then c (k-1) + 2*c k else 0 := by
    cases k with
    | zero => simp [d]
    | succ k =>
      have hk' : k < J := by omega
      simp [d,mul_ite,Finset.sum_ite_eq,hk']
  rw [hL,hR] at ht
  exact ht

end LinearTime
