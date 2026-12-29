module
public import GridCounts.ConeReplace

/-! The buffer split in step 2 of ratio-one-general, §3. A cell contributes
its unnormalised squared target integral J, minus the energy of the constant
projection, plus the squared mass error per length and the bin price. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Length l, integral Q of the target, integral J of its square, mass error U. -/
def cell (l Q J U price : ℝ) : ℝ := J + (U^2-Q^2)/l + price

theorem edge_cell {Y D q : ℝ → ℝ} {a b : ℝ} (hq : Continuous q) (hab : b ≠ a) (p : ℝ) :
    edge Y D q a b + p = cell |b-a| (∫ x in (0:ℝ)..|b-a|, q x)
      (∫ x in (0:ℝ)..|b-a|, q x ^ 2) (Y b - Y a - (D b - D a)) p := by
  let l := |b-a|
  have hl : 0 < l := abs_pos.mpr (sub_ne_zero.mpr hab)
  let u := average q l
  have he (x : ℝ) : (q x - average q |b-a|)^2 = (q x)^2 - (2*u)*q x + u^2 := by ring
  have hc : Continuous (fun x => (2*u)*q x) := continuous_const.mul hq
  unfold edge bias cell
  simp_rw [he]
  erw [intervalIntegral.integral_add (((hq.pow 2).sub hc).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_sub ((hq.pow 2).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp only [u, average, l, Pi.pow_apply]
  have h := hl.ne'
  unfold l at h
  field_simp
  ring

/-- Between-bin gain minus the noise of the split and its price. -/
theorem split_identity {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (Q R J K U V p : ℝ) :
    cell (l+m) (Q+R) (J+K) (U+V) p - (cell l Q J U p + cell m R K V p) =
      l*m/(l+m)*(Q/l - R/m)^2 - (l+m)/(l*m)*(U-l/(l+m)*(U+V))^2 - p := by
  unfold cell
  have hs : l+m ≠ 0 := by positivity
  field_simp
  ring

/-- Any bin straddling a buffer midpoint with these bounds can be
improved by inserting that midpoint. The target means have a fixed
contrast, while the mass error at the midpoint lies close to its chord. -/
theorem buffer_split {l m Q R J K U V p : ℝ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hQ : 2/5 * (l+m) ≤ |Q/l - R/m|)
    (hU : |U-l/(l+m)*(U+V)| ≤ l*m/3) (hp : p ≤ 1/16) :
    cell l Q J U p + cell m R K V p < cell (l+m) (Q+R) (J+K) (U+V) p := by
  have hl' : 0 < l := by linarith
  have hm' : 0 < m := by linarith
  rw [← sub_pos, split_identity hl' hm']
  have ht := pow_le_pow_left₀ (by positivity) hQ 2
  have hn := pow_le_pow_left₀ (abs_nonneg _) hU 2
  rw [sq_abs] at ht hn
  have he : l*m/(l+m)*(2/5*(l+m))^2 - (l+m)/(l*m)*(l*m/3)^2 =
      11/225 * (l*m*(l+m)) := by field_simp; ring
  have h0 : 2 ≤ l*m*(l+m) := by nlinarith [one_le_mul_of_one_le_of_one_le hl hm]
  linarith only [h0,hp,he,mul_le_mul_of_nonneg_left ht (show 0 ≤ l*m/(l+m) by positivity),
    mul_le_mul_of_nonneg_left hn (show 0 ≤ (l+m)/(l*m) by positivity)]

end OracleCount.GridCone
