module

public import PseudoRegular.StageF
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open Finset

private theorem residue_sum {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) (d : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ range (d*a), F (i*b%a) = d * ∑ i ∈ range a, F i := by
  let p := fun i => i*b%a
  have hi : InjOn p (↑(range a)) := by
    intro i hi j hj hij
    exact (Nat.ModEq.cancel_right_of_coprime hab (show Nat.ModEq a (i*b) (j*b) from hij)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have he : (range a).image p = range a := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => mem_range.mpr (Nat.mod_lt _ ha))
    (card_image_of_injOn hi).ge
  have he' : ∑ i ∈ range a, F (i*b%a) = ∑ i ∈ range a, F i :=
    (sum_image (f := F) hi).symm.trans (by rw [he])
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    refine Eq.trans (sum_congr rfl fun i _ => ?_) he'
    rw [show (d*a+i)*b = i*b + a*(d*b) by ring,Nat.add_mul_mod_self_left]

private theorem residue_area (n : ℕ) :
    ∑ i ∈ range n, (i:ℝ)*(n-i) = n*((n:ℝ)^2-1)/6 := by
  have hsum (k : ℕ) : (∑ i ∈ range k, (i:ℝ)) = k*((k:ℝ)-1)/2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have he (i : ℕ) : (i:ℝ)*(n+1-i) = i*((n:ℝ)-i)+i := by ring
    simp_rw [he]
    rw [sum_add_distrib,ih,hsum]
    ring

theorem boundary_area {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∑ i ∈ range m, (↑(i*k%m):ℝ)*(m-↑(i*k%m)) =
      m*((m:ℝ)^2-(Nat.gcd m k:ℝ)^2)/6 := by
  let d := Nat.gcd m k
  let a := m/d
  let b := k/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have ha : d*a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hb : d*b = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have hap : 0 < a := Nat.pos_of_mul_pos_left (ha.trans_gt hm)
  have hh := residue_sum hap (show a.Coprime b from Nat.coprime_div_gcd_div_gcd hd) d
    (fun r => (r:ℝ)*(a-r))
  have he (i : ℕ) : (↑(i*k%m):ℝ)*(m-↑(i*k%m)) =
      (d:ℝ)^2*((↑(i*b%a):ℝ)*(a-↑(i*b%a))) := by
    rw [← hb,← ha,mul_left_comm i d b,Nat.mul_mod_mul_left]
    push_cast
    ring
  simp_rw [he]
  rw [← mul_sum,← ha,hh,residue_area]
  rw [show Nat.gcd (d*a) k = d by rw [ha]]
  change _ = ↑(d*a)*((↑(d*a):ℝ)^2-(d:ℝ)^2)/6
  push_cast
  ring


/-- Length of the part of fine cell j lying to the left of y, in units
of the common grid of size m*k. -/
def cellPrefix (m j y : ℕ) : ℝ := min m (y-j*m : ℕ)

private theorem prefix_zero {m j y : ℕ} (h : y ≤ j*m) : cellPrefix m j y = 0 := by
  simp [cellPrefix,Nat.sub_eq_zero_of_le h]

private theorem prefix_full {m j y : ℕ} (h : (j+1)*m ≤ y) : cellPrefix m j y = m := by
  rw [Nat.succ_mul] at h
  unfold cellPrefix
  rw [min_eq_left (by exact_mod_cast (show m ≤ y-j*m by omega))]

private theorem prefix_step {m k : ℕ} (hmk : m ≤ k) (i j : ℕ) :
    (cellPrefix m j ((i+1)*k)-cellPrefix m j (i*k))^2 =
    cellPrefix m j ((i+1)*k)^2 - cellPrefix m j (i*k)^2 -
      2*(cellPrefix m j (i*k)*(m-cellPrefix m j (i*k))) := by
  rcases le_total (i*k) (j*m) with h|h
  · rw [prefix_zero h]; ring
  · rw [prefix_full (show (j+1)*m ≤ (i+1)*k by rw [Nat.succ_mul,Nat.succ_mul]; omega)]
    ring

private theorem prefix_cut {m k y : ℕ} (hm : 0 < m) (hy : y < k*m) :
    ∑ j ∈ range k, cellPrefix m j y*(m-cellPrefix m j y) =
      (↑(y%m):ℝ)*(m-↑(y%m)) := by
  rw [sum_eq_single_of_mem (y/m) (mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr hy))]
  · have he : cellPrefix m (y/m) y = ↑(y%m) := by
      unfold cellPrefix
      rw [mul_comm (y/m),← Nat.mod_eq_sub_mul_div,min_eq_right (by exact_mod_cast (Nat.mod_lt y hm).le)]
    rw [he]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · have hh := (Nat.mul_le_mul_right m (show j+1 ≤ y/m from h)).trans (Nat.div_mul_le_self _ _)
      rw [prefix_full hh]; ring
    · rw [prefix_zero ((Nat.div_lt_iff_lt_mul hm).mp h).le]; ring

/-- Sum of squared inner products of the two normalized equal-cell bases.
On the common refinement the inner product equals the overlap length
in grid units divided by √(m*k). -/
def countOverlap (m k : ℕ) : ℝ :=
  (∑ j ∈ range k, ∑ i ∈ range m,
    (cellPrefix m j ((i+1)*k)-cellPrefix m j (i*k))^2) / (m*k:ℝ)

theorem countOverlap_eq {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    countOverlap m k = m - ((m:ℝ)^2-(Nat.gcd m k:ℝ)^2)/(3*k) := by
  have hk := hm.trans_le hmk
  have hrow (j : ℕ) (hj : j ∈ range k) :
      (∑ i ∈ range m, (cellPrefix m j ((i+1)*k)-cellPrefix m j (i*k))^2) =
      (m:ℝ)^2 - 2 * ∑ i ∈ range m, cellPrefix m j (i*k)*(m-cellPrefix m j (i*k)) := by
    simp_rw [prefix_step hmk]
    rw [sum_sub_distrib,← mul_sum,sum_range_sub (fun i => cellPrefix m j (i*k)^2)]
    have hh : (j+1)*m ≤ m*k := by
      rw [mul_comm m k]
      exact Nat.mul_le_mul_right _ (mem_range.mp hj)
    rw [prefix_full hh,zero_mul,prefix_zero (Nat.zero_le _)]
    ring
  have hcol (i : ℕ) (hi : i ∈ range m) : i*k < k*m := by
    rw [mul_comm k m]
    exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) hk
  unfold countOverlap
  rw [sum_congr rfl hrow,sum_sub_distrib,← mul_sum,sum_comm,
    sum_congr rfl (fun i hi => prefix_cut hm (hcol i hi)),boundary_area hm,
    sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring


/-- Any two distinct counts with the same positive limiting density have
a universal normalized overlap. No relative primality is required. -/
theorem countOverlap_limit {ι : Type*} {l : Filter ι} {H : ι → ℝ} {m k : ι → ℕ}
    {v : ℝ} (hv : 0 < v) (hH : ∀ᶠ i in l, 0 < H i)
    (hm : Tendsto (fun i => (m i:ℝ)/H i) l (𝓝 v))
    (hk : Tendsto (fun i => (k i:ℝ)/H i) l (𝓝 v))
    (hne : ∀ᶠ i in l, m i < k i) :
    Tendsto (fun i => countOverlap (m i) (k i)/H i) l (𝓝 (2*v/3)) := by
  have hg : Tendsto (fun i => (Nat.gcd (m i) (k i):ℝ)/H i) l (𝓝 0) := by
    have hh := hk.sub hm
    rw [sub_self] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [hH] with i hi
      exact div_nonneg (Nat.cast_nonneg _) hi.le
    filter_upwards [hH,hne] with i hi hn
    have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hn)
      (Nat.dvd_sub (Nat.gcd_dvd_right (m i) (k i)) (Nat.gcd_dvd_left _ _))
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by rw [← Nat.cast_sub hn.le]; exact_mod_cast hd) hi.le
  have hh := hm.sub (((hm.pow 2).sub (hg.pow 2)).div (hk.const_mul 3) (by positivity))
  rw [show v - (v^2-(0:ℝ)^2)/(3*v) = 2*v/3 by field_simp; ring] at hh
  refine hh.congr' ?_
  filter_upwards [hH,hne,hm.eventually_const_lt hv] with i hi hn hmi
  have hm0 : 0 < m i := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hmi)
  have hk0 := hm0.trans hn
  rw [countOverlap_eq hm0 hn.le]
  simp only [Pi.div_apply]
  field_simp

end OracleCount.PseudoRegular
