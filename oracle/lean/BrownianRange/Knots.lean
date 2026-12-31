module

public import BrownianRange.NoZero
public import BrownianC.Main
public import BrownianRange.Certificate
import Mathlib.Tactic

/-! # A partition with knots at zeros of the residual

Cut [0,T] into cells of width δ. Take one zero of the residual in each cell that has one, apart from
the first and the last cell. The increments cost at most the energy of the smoothed path. The cubes
cost at most a sum over pairs of cells with no zero strictly between them. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open AlmostSure BrownianC

variable {w R p : ℝ → ℝ} {b δ T u v z z' : ℝ} {i j k n : ℕ} {B : Bins}

theorem smooth_deriv (hw : Continuous w) (b T t : ℝ) :
    HasDerivAt (fun t => w t - resid b T w t) (slope b T w t) t := by
  have hp {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) : HasDerivAt (fun t => ∫ r in a..t, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h1 := hp (f := fun r => exp (b*r) * w r) (by fun_prop) 0
  have h2 := hp (f := fun r => exp (-(b*r)) * w r) (by fun_prop) T
  have he (c : ℝ) : HasDerivAt (fun t => exp (c*t)) (exp (c*t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  have e1 (t : ℝ) : ∫ r in (0:ℝ)..t, b * exp (b*(r-t)) * w r =
      b * (exp ((-b)*t) * ∫ r in (0:ℝ)..t, exp (b*r) * w r) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext r
    rw [show b*(r-t) = (-b)*t + b*r by ring, exp_add]; ring
  have e2 (t : ℝ) : ∫ r in t..T, b * exp (b*(t-r)) * w r =
      -(b * (exp (b*t) * ∫ r in T..t, exp (-(b*r)) * w r)) := by
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 2; funext r
    rw [show b*(t-r) = b*t + -(b*r) by ring, exp_add]; ring
  have e3 (t : ℝ) : exp (b*(t-T)) = exp (b*t) * exp (-(b*T)) := by rw [← exp_add]; congr 1; ring
  have h := (((((he (-b)).mul h1).const_mul b).add (((he b).mul_const (exp (-(b*T)))).mul_const (w T))).sub
    (((he b).mul h2).const_mul b)).div_const 2
  have ef : (fun t => w t - resid b T w t) = fun t => (b * (exp ((-b)*t) * ∫ r in (0:ℝ)..t, exp (b*r) * w r) +
      exp (b*t) * exp (-(b*T)) * w T - b * (exp (b*t) * ∫ r in T..t, exp (-(b*r)) * w r))/2 := by
    funext t
    unfold resid fwd bwd
    rw [e1, e2, e3]; ring
  rw [ef]
  refine h.congr_deriv ?_
  unfold slope fwd bwd
  rw [e1, e2, e3]
  have x1 : exp ((-b)*t) * exp (b*t) = 1 := by rw [← exp_add]; simp
  have x2 : exp (b*t) * exp (-(b*t)) = 1 := by rw [← exp_add]; simp
  linear_combination (b*w t/2)*x1 - (b*w t/2)*x2

theorem energy (hp : Continuous p) (hg : ∀ t, HasDerivAt (fun t => w t - R t) (p t) t) (huv : u < v)
    (hu : R u = 0) (hv : R v = 0) : (w v - w u)^2/(v-u) ≤ ∫ t in u..v, p t^2 := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v) (fun t _ => hg t)
    (hp.intervalIntegrable _ _)
  rw [hu, hv, sub_zero, sub_zero] at h1
  have hd := sub_pos.2 huv
  set c := (w v - w u)/(v-u) with hc
  have h2 : 0 ≤ ∫ t in u..v, (p t - c)^2 :=
    intervalIntegral.integral_nonneg huv.le fun t _ => sq_nonneg _
  have h3 : ∫ t in u..v, (p t - c)^2 = (∫ t in u..v, p t^2) - (∫ t in u..v, 2*c*p t) +
      ∫ _ in u..v, c^2 := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext t; ring
  rw [h3, intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_const, smul_eq_mul] at h2
  have h4 : c*(v-u) = w v - w u := by rw [hc]; field_simp
  have h5 : (w v - w u)^2/(v-u) = c*(w v - w u) := by rw [hc]; ring
  have h6 : (v-u)*c^2 = c*(w v - w u) := by rw [← h4]; ring
  rw [h5]
  linarith

/-! ### Adding one bin at the right end -/

theorem part_empty : PartOn 0 0 (∅ : Bins) := ⟨by simp, by simp, by simp⟩

theorem part_snoc (hB : PartOn 0 z B) (h0 : 0 ≤ z) (hz : z < z') : PartOn 0 z' (insert (z,z') B) := by
  refine ⟨fun e he => ?_, fun e he d hd => ?_, fun t ht => ?_⟩
  · rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨h0, hz, le_rfl⟩
    · have := hB.proper e he; exact ⟨this.1, this.2.1, this.2.2.trans hz.le⟩
  · rcases Finset.mem_insert.1 he with rfl | he <;> rcases Finset.mem_insert.1 hd with rfl | hd
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hB.proper d hd).2.2)
    · exact Or.inr (Or.inl (hB.proper e he).2.2)
    · exact hB.sep e he d hd
  · by_cases h : t < z
    · obtain ⟨e, he, h1⟩ := hB.covers t ⟨ht.1, h⟩
      exact ⟨e, Finset.mem_insert_of_mem he, h1⟩
    · exact ⟨_, Finset.mem_insert_self _ _, not_lt.1 h, ht.2⟩

theorem part_new (hB : PartOn 0 z B) (hz : z < z') : (z,z') ∉ B := fun h =>
  absurd (hB.proper _ h).2.2 (not_le.2 hz)

/-! ### Cells and pairs -/

/-- Cell k holds a zero of R. -/
def Hit (R : ℝ → ℝ) (δ : ℝ) (k : ℕ) : Prop := ∃ z ∈ Icc (k*δ) ((k+1)*δ), R z = 0

/-- No zero in the cells strictly between i and j. -/
def Quiet (R : ℝ → ℝ) (δ : ℝ) (i j : ℕ) : Prop := ∀ k, i < k → k < j → ¬Hit R δ k

open Classical in
/-- The charge of the pairs (j-l,j). -/
def row (R : ℝ → ℝ) (δ : ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (j+1), if Quiet R δ (j-l) j then δ^3/2*((l:ℝ)+1) else 0

/-- The charge of all pairs up to cell j. -/
def charge (R : ℝ → ℝ) (δ : ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range (j+1), row R δ k

private theorem tri (N : ℕ) : ∑ l ∈ Finset.range N, ((l:ℝ)+1) = N*(N+1)/2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem row_nonneg (hδ : 0 ≤ δ) (R : ℝ → ℝ) (j : ℕ) : 0 ≤ row R δ j :=
  Finset.sum_nonneg fun l _ => by split_ifs <;> positivity

theorem row_ge (hδ : 0 ≤ δ) (hq : Quiet R δ i j) (hij : i ≤ j) :
    δ^3/2*(((j:ℝ)-i+1)*((j:ℝ)-i+2)/2) ≤ row R δ j := by
  have h1 : ∑ l ∈ Finset.range (j-i+1), δ^3/2*((l:ℝ)+1) = δ^3/2*(((j:ℝ)-i+1)*((j:ℝ)-i+2)/2) := by
    rw [← Finset.mul_sum, tri]; push_cast [Nat.cast_sub hij]; ring
  rw [← h1]
  unfold row
  refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : j-i+1 ≤ j+1)) fun l _ _ => by split_ifs <;> positivity)
  rw [ite_eq_left]
  exact fun k h1 h2 => hq k (by have := Finset.mem_range.1 hl; omega) h2

theorem charge_ge (hδ : 0 ≤ δ) (hij : i ≤ j) (hq : Quiet R δ i j) :
    charge R δ i + δ^3/2*(((j:ℝ)-i+1)*((j:ℝ)-i+2)*((j:ℝ)-i+3)/6 - 1) ≤ charge R δ j := by
  induction j, hij using Nat.le_induction with
  | base => simp; norm_num
  | succ j hij ih =>
    have h1 := ih fun k h1 h2 => hq k h1 (by omega)
    have h2 := row_ge hδ hq (by omega)
    rw [show charge R δ (j+1) = charge R δ j + row R δ (j+1) from Finset.sum_range_succ _ _]
    push_cast at h2 ⊢
    refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
    ring

/-- The cube of a bin from cell i to cell j. -/
theorem cube_le (hδ : 0 ≤ δ) (hij : i < j) (hq : Quiet R δ i j) (huv : u ≤ v) (hu : i*δ ≤ u)
    (hv : v ≤ (j+1)*δ) : charge R δ i + (v-u)^3/12 ≤ charge R δ j := by
  refine le_trans ?_ (charge_ge hδ hij.le hq)
  have h1 : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  set M := (j:ℝ)-i+1 with hM
  have h2 : (v-u)^3 ≤ (M*δ)^3 := by
    refine pow_le_pow_left₀ (sub_nonneg.2 huv) ?_ 3
    rw [hM]; linarith
  have h3 : 0 ≤ δ^3 := by positivity
  have h4 : 2 ≤ M := by linarith
  have h5 : M^3/6 ≤ M*(M+1)*(M+2)/6 - 1 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 h3
  rw [show (j:ℝ)-i+2 = M+1 by ring, show (j:ℝ)-i+3 = M+2 by ring]
  rw [mul_pow] at h2
  linarith

/-! ### The partition -/

/-- Cost with a free first bin. -/
def halfCost (w : ℝ → ℝ) (e : ℝ × ℝ) : ℝ :=
  (e.2 - e.1)^3/12 + if e.1 = 0 then 0 else (w e.2 - w e.1)^2/(e.2 - e.1)

private theorem build (hδ : 0 < δ) (hp : Continuous p)
    (hg : ∀ t, HasDerivAt (fun t => w t - R t) (p t) t) (k : ℕ) :
    ∃ i ≤ k, ∃ z, i*δ ≤ z ∧ z ≤ (i+1)*δ ∧ (z = 0 ∨ R z = 0) ∧ Quiet R δ i (k+1) ∧
      ∃ B, PartOn 0 z B ∧ ∑ e ∈ B, halfCost w e ≤ (∫ t in (0:ℝ)..z, p t^2) + charge R δ i := by
  have hc : Continuous fun t => p t^2 := by fun_prop
  have hmono {i j : ℕ} (h : i ≤ j) : charge R δ i ≤ charge R δ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun k _ _ => row_nonneg hδ.le R k
  induction k with
  | zero =>
    refine ⟨0, le_rfl, 0, by simp, by simp [hδ.le], Or.inl rfl, fun k h1 h2 => by omega, ∅,
      part_empty, ?_⟩
    have h : 0 ≤ charge R δ 0 := Finset.sum_nonneg fun k _ => row_nonneg hδ.le R k
    simpa using h
  | succ k ih =>
    obtain ⟨i, hik, z, hz1, hz2, hz0, hq, B, hB, hcost⟩ := ih
    by_cases hh : Hit R δ (k+1)
    · obtain ⟨z', ⟨h1, h2⟩, h3⟩ := hh
      push_cast at h1 h2
      have hik' : (i:ℝ) ≤ k := by exact_mod_cast hik
      have hzz : z ≤ z' := hz2.trans (le_trans (by gcongr) h1)
      refine ⟨k+1, le_rfl, z', by push_cast; exact h1, by push_cast; exact h2, Or.inr h3,
        fun m h1 h2 => by omega, ?_⟩
      rcases hzz.eq_or_lt with rfl | hlt
      · exact ⟨B, hB, hcost.trans (by gcongr; exact hmono (by omega))⟩
      have hz00 : 0 ≤ z := le_trans (by positivity) hz1
      refine ⟨insert (z,z') B, part_snoc hB hz00 hlt, ?_⟩
      rw [Finset.sum_insert (part_new hB hlt)]
      have hcu := cube_le (R := R) hδ.le (by omega : i < k+1) hq hlt.le hz1 (by push_cast; exact h2)
      have hen : (if z = 0 then 0 else (w z' - w z)^2/(z'-z)) ≤ ∫ t in z..z', p t^2 := by
        split_ifs with h
        · exact intervalIntegral.integral_nonneg hlt.le fun t _ => sq_nonneg _
        · exact energy hp hg hlt (hz0.resolve_left h) h3
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 z)
        (hc.intervalIntegrable z z')]
      have e : halfCost w (z,z') = (z'-z)^3/12 +
        if z = 0 then 0 else (w z' - w z)^2/(z'-z) := rfl
      rw [e]
      linarith
    · refine ⟨i, by omega, z, hz1, hz2, hz0, fun m h1 h2 => ?_, B, hB, hcost⟩
      rcases (by omega : m < k+1 ∨ m = k+1) with h | rfl
      · exact hq m h1 h
      · exact hh

/-- **The cost with free ends is at most the energy of the smoothed path plus the charge.** -/
theorem open_upper (hδ : 0 < δ) (hp : Continuous p)
    (hg : ∀ t, HasDerivAt (fun t => w t - R t) (p t) t) (n : ℕ) :
    openOpt ((n+2)*δ) w ≤ (∫ t in (0:ℝ)..(n+2)*δ, p t^2) + charge R δ (n+1) := by
  obtain ⟨i, hik, z, hz1, hz2, -, hq, B, hB, hcost⟩ := build hδ hp hg n
  have hc : Continuous fun t => p t^2 := by fun_prop
  have hik' : (i:ℝ) ≤ n := by exact_mod_cast hik
  have hz00 : 0 ≤ z := le_trans (by positivity) hz1
  have hlt : z < (n+2)*δ := hz2.trans_lt (mul_lt_mul_of_pos_right (by linarith) hδ)
  refine (openOpt_le w (part_snoc hB hz00 hlt)).trans ?_
  rw [Finset.sum_insert (part_new hB hlt)]
  have h1 : ∑ e ∈ B, openCost ((n+2)*δ) w e ≤ ∑ e ∈ B, halfCost w e := by
    refine Finset.sum_le_sum fun e he => ?_
    have := (hB.proper e he).2.1
    unfold openCost halfCost
    gcongr
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (sub_pos.2 this).le
    · exact absurd (Or.inl h2) h1
    · exact le_rfl
  have h2 := cube_le (R := R) hδ.le (by omega : i < n+1) hq hlt.le hz1 (by push_cast; linarith)
  have h3 : 0 ≤ ∫ t in z..(n+2)*δ, p t^2 :=
    intervalIntegral.integral_nonneg hlt.le fun t _ => sq_nonneg _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 z)
    (hc.intervalIntegrable z _)]
  have e : openCost ((n+2)*δ) w (z,(n+2)*δ) = ((n+2)*δ-z)^3/12 := by simp [openCost]
  rw [e]
  linarith

end OracleCount.BrownianRange
