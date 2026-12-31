module

public import WeakTrend.Law
public import WeakTrend.Near
public import GeneralPilot.Compact
import Mathlib.Tactic

/-! # The weak line and its cells

`wline b` is the density 1 + b(x-1/2) and `wcdf b` its distribution function. `tk b n i` is the
point with distribution function i/n and `lst` the list of the counts in the n cells between these
points. The height of the counting path is n times the count error there (`ht_eq`). -/

open MeasureTheory Set Finset
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n i : ℕ} {b x y l r : ℝ}

/-- The density 1 + b(x-1/2). -/
def wline (b x : ℝ) : ℝ := 1 + b*(x-1/2)

/-- Its distribution function on [0,1]. -/
def wcdf (b x : ℝ) : ℝ := x + b*(x^2-x)/2

theorem wline_cont (b : ℝ) : Continuous (wline b) := by unfold wline; fun_prop
theorem wcdf_cont (b : ℝ) : Continuous (wcdf b) := by unfold wcdf; fun_prop

theorem wcdf_deriv (b x : ℝ) : HasDerivAt (wcdf b) (wline b x) x := by
  have h := (hasDerivAt_id' x).add ((((hasDerivAt_pow 2 x).sub (hasDerivAt_id' x)).const_mul b).div_const 2)
  refine h.congr_deriv ?_
  unfold wline; norm_num; ring

theorem wline_int (b l r : ℝ) : ∫ x in l..r, wline b x = wcdf b r - wcdf b l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => wcdf_deriv b x)
    ((wline_cont b).intervalIntegrable _ _)

theorem wprim (b x : ℝ) : prim (wline b) x = wcdf b x := by
  rw [prim, wline_int]; simp [wcdf]

theorem wcdf_zero : wcdf b 0 = 0 := by simp [wcdf]
theorem wcdf_one : wcdf b 1 = 1 := by simp [wcdf]

theorem wline_h1 (hb : |b| < 2) : H1Density (wline b) := by
  have hd (x : ℝ) : HasDerivAt (wline b) b x := by
    have h := (((hasDerivAt_id' x).sub_const (1/2)).const_mul b).const_add 1
    rw [mul_one] at h; exact h
  have hd' : deriv (wline b) = fun _ => b := funext fun x => (hd x).deriv
  refine ⟨?_, ?_, fun x hx => ?_, ?_⟩
  · have hl : LipschitzWith (Real.nnabs b) (wline b) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, ← abs_mul]
      apply le_of_eq; congr 1; unfold wline; ring
    exact hl.lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [hd']; exact intervalIntegrable_const
  · unfold wline
    have := abs_lt.mp hb
    nlinarith [hx.1, hx.2]
  · rw [wline_int, wcdf_one, wcdf_zero, sub_zero]

/-! ### Slopes -/

theorem wcdf_le (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    wcdf b y - wcdf b x ≤ (1+|b|/2)*(y-x) := by
  have h1 : b*(x+y-1) ≤ |b| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩))
  have h2 : wcdf b y - wcdf b x = (1 + b*(x+y-1)/2)*(y-x) := by unfold wcdf; ring
  rw [h2]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem wcdf_ge (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    (1-|b|/2)*(y-x) ≤ wcdf b y - wcdf b x := by
  have h1 : -|b| ≤ b*(x+y-1) := (abs_le.mp (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩) : |b*(x+y-1)| ≤ |b|)).1
  have h2 : wcdf b y - wcdf b x = (1 + b*(x+y-1)/2)*(y-x) := by unfold wcdf; ring
  rw [h2]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem wcdf_strict (hb : |b| < 2) : StrictMonoOn (wcdf b) (Icc 0 1) := fun x hx y hy hxy => by
  have := wcdf_ge (b := b) hx hy hxy.le
  nlinarith [mul_pos (show 0 < 1-|b|/2 by linarith) (sub_pos.mpr hxy)]

/-- The loss of one bin. -/
theorem wbin (hlr : l < r) (X : Fin n → ℝ) : binLossOf (wline b) X l r =
    b^2/12*(r-l)^3 + (wcdf b r - wcdf b l - sampleMass X l r)^2/(r-l) := by
  have h0 := (sub_pos.mpr hlr).ne'
  have hd (c x : ℝ) : HasDerivAt (fun x => (b^2*x^3/3 + b*(1-b/2-c)*x^2 + (1-b/2-c)^2*x))
      ((wline b x - c)^2) x := by
    have h := ((((hasDerivAt_pow 3 x).const_mul (b^2)).div_const 3).add
      ((hasDerivAt_pow 2 x).const_mul (b*(1-b/2-c)))).add ((hasDerivAt_id' x).const_mul ((1-b/2-c)^2))
    refine h.congr_deriv ?_
    unfold wline; norm_num; ring
  rw [binLossOf, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd _ x)
    (by apply Continuous.intervalIntegrable; unfold wline; fun_prop), sampleHeight]
  unfold wcdf
  field_simp
  ring

/-! ### The cells -/

/-- The point with distribution function i/n. -/
def tk (b : ℝ) (n i : ℕ) : ℝ := Function.invFunOn (wcdf b) (Icc 0 1) ((i:ℝ)/n)

theorem tk_ex (hn : 0 < n) (hi : i ≤ n) : ∃ x ∈ Icc (0:ℝ) 1, wcdf b x = (i:ℝ)/n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := intermediate_value_Icc zero_le_one (wcdf_cont b).continuousOn
  rw [wcdf_zero, wcdf_one] at h
  exact h ⟨by positivity, (div_le_one hn0).mpr (by exact_mod_cast hi)⟩

theorem tk_mem (hn : 0 < n) (hi : i ≤ n) : tk b n i ∈ Icc (0:ℝ) 1 :=
  Function.invFunOn_mem (tk_ex hn hi)

theorem tk_eq (hn : 0 < n) (hi : i ≤ n) : wcdf b (tk b n i) = (i:ℝ)/n :=
  Function.invFunOn_eq (tk_ex hn hi)

theorem lt_tk (hb : |b| < 2) (hn : 0 < n) (hi : i ≤ n) (hx : x ∈ Icc (0:ℝ) 1) :
    x < tk b n i ↔ n * wcdf b x < i := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← (wcdf_strict hb).lt_iff_lt hx (tk_mem hn hi), tk_eq hn hi, lt_div_iff₀ hn0, mul_comm]

theorem tk_lt (hb : |b| < 2) (hn : 0 < n) {i j : ℕ} (hj : j ≤ n) (hij : i < j) :
    tk b n i < tk b n j := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [lt_tk hb hn hj (tk_mem hn (hij.le.trans hj)), tk_eq hn (hij.le.trans hj), mul_div_cancel₀ _ hn0.ne']
  exact_mod_cast hij

theorem tk_zero (hb : |b| < 2) (hn : 0 < n) : tk b n 0 = 0 :=
  (wcdf_strict hb).injOn (tk_mem hn n.zero_le) ⟨le_rfl, zero_le_one⟩ (by
    rw [tk_eq hn n.zero_le, wcdf_zero]; simp)

theorem tk_one (hb : |b| < 2) (hn : 0 < n) : tk b n n = 1 :=
  (wcdf_strict hb).injOn (tk_mem hn le_rfl) ⟨zero_le_one, le_rfl⟩ (by
    rw [tk_eq hn le_rfl, wcdf_one, div_self (by positivity)])

/-- The number of the cell of x. -/
def cellOf (b : ℝ) (hn : 0 < n) (x : ℝ) : Fin n := ⟨min ⌊n * wcdf b x⌋₊ (n-1), by omega⟩

theorem cellOf_lt (hb : |b| < 2) (hn : 0 < n) (hi : i ≤ n) (hx : x ∈ Ioo (0:ℝ) 1) :
    (cellOf b hn x : ℕ) < i ↔ x < tk b n i := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hx' := Ioo_subset_Icc_self hx
  have h0 : 0 < wcdf b x := by
    have := wcdf_strict hb ⟨le_rfl, zero_le_one⟩ hx' hx.1; rwa [wcdf_zero] at this
  have h1 : wcdf b x < 1 := by
    have := wcdf_strict hb hx' ⟨zero_le_one, le_rfl⟩ hx.2; rwa [wcdf_one] at this
  have h2 : ⌊n * wcdf b x⌋₊ < n := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
  rw [lt_tk hb hn hi hx', ← Nat.floor_lt (by positivity)]
  simp only [cellOf]; omega

theorem cellOf_meas (hn : 0 < n) : Measurable (cellOf b hn) := by
  have h : Measurable fun x => min ⌊n * wcdf b x⌋₊ (n-1) :=
    (Nat.measurable_floor.comp ((wcdf_cont b).measurable.const_mul _)).min measurable_const
  refine measurable_to_countable' fun j => ?_
  have : cellOf b hn ⁻¹' {j} = (fun x => min ⌊n * wcdf b x⌋₊ (n-1)) ⁻¹' {(j:ℕ)} := by
    ext x; simp [cellOf, Fin.ext_iff]
  rw [this]; exact h (measurableSet_singleton _)

theorem cnt_take {M m : ℕ} (ω : Fin m → Fin M) (hi : i ≤ M) :
    ((cnt ω).take i).sum = (univ.filter fun r => (ω r:ℕ) < i).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hl : i < (cnt ω).length := by rw [cnt, List.length_ofFn]; omega
    rw [← List.take_append_getElem hl, List.sum_append, ih (by omega), List.sum_singleton]
    have h1 : (cnt ω)[i] = (univ.filter fun r => (ω r:ℕ) = i).card := by
      simp only [cnt, List.getElem_ofFn, Fin.ext_iff]
    rw [h1, ← card_union_of_disjoint (disjoint_left.mpr fun r h h' => by
      have := (mem_filter.mp h).2; have := (mem_filter.mp h').2; omega)]
    congr 1; ext r; simp only [Finset.mem_union, mem_filter, Finset.mem_univ, true_and]; omega

/-- The numbers of observations in the cells. -/
def lst (b : ℝ) (hn : 0 < n) (X : Fin n → ℝ) : List ℕ := cnt fun r => cellOf b hn (X r)

/-- **The height of the counting path.** -/
theorem ht_eq (hb : |b| < 2) (hn : 0 < n) (hi : i ≤ n) {X : Fin n → ℝ}
    (hX : ∀ r, X r ∈ Ioo (0:ℝ) 1) :
    (ht i (lst b hn X) : ℝ) = n * (leftCDF X (tk b n i) - wcdf b (tk b n i)) := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  rw [ht, lst, cnt_take _ hi, tk_eq hn hi, leftCDF, mul_sub, mul_div_cancel₀ _ hn0,
    mul_div_cancel₀ _ hn0, Finset.sum_boole]
  simp only [cellOf_lt hb hn hi (hX _)]
  push_cast; ring

theorem at0_iff {l' : List ℕ} : At0 0 i l' ↔ ht i l' = 0 := by unfold At0 ht; constructor <;> intro h <;> omega

end OracleCount.WeakTrend
