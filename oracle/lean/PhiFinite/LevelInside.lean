module

public import PhiFinite.LevelFresh
public import SharpCount.Osc
import Mathlib.Tactic

/-! # Moments of the inside of a window

9.7(b) of `oracle/notes/phi-law-finite.md`. The count of the windows under a wedge has the weight
(1+M)(1+(M-X_N)^+). Here are the means with this weight of the error of Lemma 7 (`inside_err`), of
the square of the loss (`inside_two`), and of the paths with M = 0 (`inside_zero`). For the error
the last L steps are treated apart. If the first passage is before them, the error is at most
1/√L + oscillation/L. If not, the highest point is among them, and the second factor of the weight
is an oscillation over L steps. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (fourth fourth_nonneg dya dya_nonneg dya_bound dya_moment)

/-! ### The oscillation -/

/-- The oscillation of the sums over the first p steps. -/
def osc (p : ℕ) (s : ℕ → ℝ) : ℝ := top 0 s p + top 0 (fun l => -s l) p

variable {p n N L j : ℕ} {s : ℕ → ℝ} {m : ℝ}

theorem osc_nonneg (p : ℕ) (s : ℕ → ℝ) : 0 ≤ osc p s :=
  add_nonneg (floor_le_top _ _ _) (floor_le_top _ _ _)

theorem abs_le_osc (h : j ≤ p) : |psum s j| ≤ osc p s := by
  have h1 := le_top (m := 0) (s := s) h
  have h2 := le_top (m := 0) (s := fun l => -s l) h
  rw [psum_neg] at h2
  have h3 := floor_le_top 0 s p
  have h4 := floor_le_top 0 (fun l => -s l) p
  rw [osc, abs_le]; constructor <;> linarith

theorem osc_congr {s' : ℕ → ℝ} (h : ∀ l < p, s l = s' l) : osc p s = osc p s' := by
  have h1 : ∀ l < p, -s l = -s' l := fun l hl => by rw [h l hl]
  rw [osc, osc, top_congr 0 h, top_congr 0 h1]

theorem osc_measurable (p : ℕ) : Measurable (osc p) := by
  have h : Measurable fun (s : ℕ → ℝ) l => -s l := by fun_prop
  exact (top_measurable 0 p).add ((top_measurable 0 p).comp h)

theorem osc_four : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, 1 ≤ p → Integrable (fun g => (osc p g)^4) gaussLaw ∧
    ∫ g, (osc p g)^4 ∂gaussLaw ≤ C * (p:ℝ)^2 := by
  have hf := fourth_nonneg
  refine ⟨16*(170*fourth*4) + 1, by positivity, fun p hp => ?_⟩
  obtain ⟨J, h1, h2⟩ : ∃ J : ℕ, p ≤ 2^J ∧ 2^J ≤ 2*p := by
    obtain ⟨J, h1, h2⟩ := exists_nat_pow_near hp one_lt_two
    exact ⟨J+1, h2.le, by rw [pow_succ]; omega⟩
  obtain ⟨i1, i2⟩ := dya_moment J
  have key (g : ℕ → ℝ) : (osc p g)^4 ≤ 16 * dya J g := by
    let b := √√(dya J g)
    have hd := dya_nonneg J g
    have hb : b^4 = dya J g := by
      rw [show b^4 = ((√√(dya J g))^2)^2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hd]
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have h3 (j : ℕ) (hj : j ≤ p) : |psum g j| ≤ b := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hb0 ?_
      rw [hb, Even.pow_abs (by decide)]
      exact dya_bound J g (hj.trans h1)
    have h4 : osc p g ≤ 2*b := by
      have h5 : top 0 g p ≤ b := top_le_iff.mpr ⟨hb0, fun j hj => (le_abs_self _).trans (h3 j hj)⟩
      have h6 : top 0 (fun l => -g l) p ≤ b := top_le_iff.mpr ⟨hb0, fun j hj => by
        rw [psum_neg]; exact (neg_le_abs _).trans (h3 j hj)⟩
      rw [osc]; linarith
    calc (osc p g)^4 ≤ (2*b)^4 := pow_le_pow_left₀ (osc_nonneg p g) h4 4
      _ = 16 * dya J g := by rw [mul_pow, hb]; norm_num
  have i3 : Integrable (fun g => (osc p g)^4) gaussLaw :=
    (i1.const_mul 16).mono' ((osc_measurable p).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun g => by
        rw [Real.norm_of_nonneg (by have := osc_nonneg p g; positivity)]; exact key g)
  refine ⟨i3, (integral_mono i3 (i1.const_mul 16) key).trans ?_⟩
  rw [integral_const_mul]
  have h5 : (4:ℝ)^J ≤ 4*(p:ℝ)^2 := by
    have h6 : (2:ℝ)^J ≤ 2*p := by exact_mod_cast h2
    calc (4:ℝ)^J = ((2:ℝ)^J)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2*(p:ℝ))^2 := by gcongr
      _ = _ := by ring
  have h7 : 170*fourth*(4:ℝ)^J ≤ 170*fourth*(4*(p:ℝ)^2) := by gcongr
  nlinarith [sq_nonneg (p:ℝ)]

/-! ### The slope of the last steps -/

/-- A bound for the slopes of the last k steps, for all k. -/
def lastSlope (n : ℕ) (s : ℕ → ℝ) : ℝ := √√(tailFour n s)

theorem tailFour_nonneg (n : ℕ) (s : ℕ → ℝ) : 0 ≤ tailFour n s :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem lastSlope_four (n : ℕ) (s : ℕ → ℝ) : (lastSlope n s)^4 = tailFour n s := by
  rw [show (lastSlope n s)^4 = ((√√(tailFour n s))^2)^2 by unfold lastSlope; ring,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (tailFour_nonneg n s)]

theorem lastSlope_nonneg (n : ℕ) (s : ℕ → ℝ) : 0 ≤ lastSlope n s := Real.sqrt_nonneg _

theorem le_lastSlope {k : ℕ} (h0 : 0 < k) (hk : k ≤ n) (s : ℕ → ℝ) :
    |psum s n - psum s (n-k)| / k ≤ lastSlope n s := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h0
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (lastSlope_nonneg n s) ?_
  rw [lastSlope_four, div_pow, Even.pow_abs (by decide), psum_sub s (Nat.sub_le _ _)]
  push_cast
  exact Finset.single_le_sum (f := fun i : ℕ =>
    (∑ l ∈ Finset.Ico (n-(i+1)) n, s l)^4 / ((i:ℝ)+1)^4) (fun _ _ => by positivity)
    (Finset.mem_range.2 hk)

theorem tailFour_measurable (n : ℕ) : Measurable (tailFour n) := by unfold tailFour; fun_prop

theorem lastSlope_measurable (n : ℕ) : Measurable (lastSlope n) := by
  have := tailFour_measurable n
  unfold lastSlope; fun_prop

theorem lastSlope_congr {s' : ℕ → ℝ} (h : ∀ l < n, s l = s' l) :
    lastSlope n s = lastSlope n s' := by
  have : tailFour n s = tailFour n s' := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun l hl => h l (Finset.mem_Ico.mp hl).2]
  rw [lastSlope, lastSlope, this]

/-- The error is bounded without any condition on the path. -/
theorem lossErr_le (hm : 0 ≤ m) (n : ℕ) (s : ℕ → ℝ) : lossErr m n s ≤ 2 + 2*lastSlope n s := by
  have hA := lastSlope_nonneg n s
  unfold lossErr
  split_ifs with h h1
  · obtain ⟨h2, h3, h4, h5⟩ := firstUp_spec hm h
    have h6 := gapErr_le (n - firstUp m s) (psum s n - psum s (firstUp m s))
    rw [h1.2, sub_self, abs_zero, zero_div, add_zero] at h6
    have h7 := le_lastSlope one_pos (show 1 ≤ n by omega) s
    rw [Nat.cast_one, div_one] at h7
    have h8 := h5 (n-1) (by omega)
    rw [h1.2, sub_self]
    linarith [le_abs_self (psum s n - psum s (n-1))]
  · have h3 := (first_iff.mp ⟨h, rfl⟩).1
    have h6 := gapErr_le (n - firstUp m s) (psum s n - psum s (firstUp m s))
    have h7 : |psum s n - psum s (firstUp m s)| / (max (n - firstUp m s) 1 : ℕ) ≤
        lastSlope n s := by
      rcases Nat.eq_zero_or_pos (n - firstUp m s) with h8 | h8
      · rw [show firstUp m s = n by omega, sub_self, abs_zero, zero_div]; exact hA
      · have h9 := le_lastSlope h8 (Nat.sub_le _ _) s
        rwa [Nat.sub_sub_self h3, ← max_eq_left (show 1 ≤ n - firstUp m s from h8)] at h9
    linarith
  · linarith

/-! ### The error on one path -/

/-- The bound for the error on the paths that pass. -/
def errBound (N L : ℕ) (s : ℕ → ℝ) : ℝ :=
  open scoped Classical in
  1/√(L:ℝ) + osc N s*2/L + if top 0 s (N-1) - psum s N ≤ 2*osc (L+1) (stepsFrom (N-1-L) s) then
    2 + 2*lastSlope (N-1) s else 0

theorem errBound_nonneg (N L : ℕ) (s : ℕ → ℝ) : 0 ≤ errBound N L s := by
  have h1 := osc_nonneg N s
  have h2 := lastSlope_nonneg (N-1) s
  unfold errBound
  split_ifs <;> positivity

theorem errBound_measurable (N L : ℕ) : Measurable (errBound N L) := by
  classical
  have h1 := osc_measurable N
  have h2 := lastSlope_measurable (N-1)
  unfold errBound
  refine ((measurable_const.add ((h1.mul_const _).div_const _))).add
    (Measurable.ite ?_ (measurable_const.add (h2.const_mul _)) measurable_const)
  exact measurableSet_le ((top_measurable 0 _).sub (MeshExcess.psum_measurable _))
    (((osc_measurable (L+1)).comp (steps_measurable _)).const_mul _)

/-- The highest point is after the first passage. -/
theorem top_after (hm : 0 ≤ m) (h : Live m s n) :
    ∃ j ≤ n, firstUp m s ≤ j ∧ top 0 s n = psum s j := by
  obtain ⟨h1, h2, h3⟩ := first_iff.mp ⟨h, rfl⟩
  have h4 := le_top (m := 0) (s := s) h1
  rcases top_cases 0 s n with h5 | ⟨j, hj, h5⟩
  · linarith
  · refine ⟨j, hj, ?_, h5⟩
    by_contra! h6
    linarith [h3 j h6]

theorem errBound_le (hm : 0 ≤ m) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (h : Live m s (N-1)) : lossErr m (N-1) s ≤ errBound N L s := by
  classical
  have h1 := (first_iff.mp ⟨h, rfl⟩).1
  have hO := osc_nonneg N s
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  by_cases hk : N - 1 - firstUp m s ≤ L
  · have h2 : top 0 s (N-1) - psum s N ≤ 2*osc (L+1) (stepsFrom (N-1-L) s) := by
      obtain ⟨j, hj, hj1, hj2⟩ := top_after hm h
      have e (i : ℕ) (hi : N-1-L ≤ i) (hi' : i ≤ N) :
          |psum s i - psum s (N-1-L)| ≤ osc (L+1) (stepsFrom (N-1-L) s) := by
        have h3 := psum_add s (N-1-L) (i - (N-1-L))
        rw [show N-1-L + (i - (N-1-L)) = i by omega] at h3
        rw [h3, add_sub_cancel_left]
        exact abs_le_osc (s := stepsFrom (N-1-L) s) (by omega)
      have h4 := e j (by omega) (by omega)
      have h5 := e N (by omega) le_rfl
      rw [hj2]
      linarith [(abs_le.mp h4).2, (abs_le.mp h5).1]
    refine (lossErr_le hm (N-1) s).trans ?_
    rw [errBound, ite_eq_left h2]
    exact le_add_of_nonneg_left (by positivity)
  · have h2 : lossErr m (N-1) s = gapErr (N-1-firstUp m s)
        (psum s (N-1) - psum s (firstUp m s)) := by
      unfold lossErr
      rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    have h3 : (L:ℝ) ≤ (N-1-firstUp m s : ℕ) := by exact_mod_cast (by omega)
    have h4 : |psum s (N-1) - psum s (firstUp m s)| ≤ osc N s*2 := by
      have h5 := abs_le_osc (s := s) (show N-1 ≤ N by omega)
      have h6 := abs_le_osc (s := s) (show firstUp m s ≤ N by omega)
      refine (abs_sub _ _).trans ?_
      linarith
    have hk0 : (0:ℝ) < (N-1-firstUp m s : ℕ) := hL0.trans_le h3
    rw [h2, gapErr, max_eq_left (show 1 ≤ N-1-firstUp m s by omega), add_div, div_div,
      Real.mul_self_sqrt hk0.le]
    have h7 : 1/√((N-1-firstUp m s : ℕ):ℝ) ≤ 1/√(L:ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL0) (Real.sqrt_le_sqrt h3)
    have h8 : |psum s (N-1) - psum s (firstUp m s)|/((N-1-firstUp m s : ℕ):ℝ) ≤ osc N s*2/L :=
      div_le_div₀ (by positivity) h4 hL0 h3
    unfold errBound
    have h9 := lastSlope_nonneg (N-1) s
    refine (add_le_add h7 h8).trans (le_add_of_nonneg_right ?_)
    split_ifs <;> positivity

/-! ### The means with the weight of the count -/

/-- The weight in `under_count`. -/
def countWeight (N : ℕ) (s : ℕ → ℝ) : ℝ :=
  (1 + top 0 s (N-1)) * (1 + max 0 (top 0 s (N-1) - psum s N))

theorem top_le_osc (N : ℕ) (s : ℕ → ℝ) : top 0 s (N-1) ≤ osc N s :=
  top_le_iff.mpr ⟨osc_nonneg N s, fun _ hj => (le_abs_self _).trans (abs_le_osc (by omega))⟩

theorem over_le_osc (N : ℕ) (s : ℕ → ℝ) : max 0 (top 0 s (N-1) - psum s N) ≤ 2*osc N s := by
  have h1 := osc_nonneg N s
  have h2 := top_le_osc N s
  have h3 := (abs_le.mp (abs_le_osc (s := s) (le_refl N))).1
  exact max_le (by linarith) (by linarith)

theorem countWeight_nonneg (N : ℕ) (s : ℕ → ℝ) : 0 ≤ countWeight N s :=
  mul_nonneg (by linarith [floor_le_top 0 s (N-1)])
    (by linarith [le_max_left 0 (top 0 s (N-1) - psum s N)])

theorem countWeight_measurable (N : ℕ) : Measurable (countWeight N) :=
  ((top_measurable 0 _).const_add _).mul
    ((measurable_const.max ((top_measurable 0 _).sub (MeshExcess.psum_measurable _))).const_add _)

theorem countWeight_le {r w : ℝ} (hr : 1 ≤ r) (hw : osc N s = r*w) (hw0 : 0 ≤ w) :
    countWeight N s ≤ r^2*(1+2*w)^2 := by
  have h1 := top_le_osc N s
  have h2 := over_le_osc N s
  have h3 := floor_le_top 0 s (N-1)
  rw [hw] at h1 h2
  have h4 : 1 + r*w ≤ r*(1+2*w) := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) hw0]
  have h5 : 1 + 2*(r*w) ≤ r*(1+2*w) := by nlinarith
  calc countWeight N s ≤ (r*(1+2*w))*(r*(1+2*w)) := by
        unfold countWeight
        exact mul_le_mul (by linarith) (by linarith)
          (by linarith [le_max_left 0 (top 0 s (N-1) - psum s N)]) (by positivity)
    _ = _ := by ring

theorem cube_le {w : ℝ} (hw : 0 ≤ w) : (1+2*w)^3 ≤ 27*(1+w^4) := by
  rcases le_total w 1 with h | h
  · have h1 : (1+2*w)^3 ≤ 3^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith [pow_nonneg hw 4]
  · have h1 : (1+2*w)^3 ≤ (3*w)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : w^3 ≤ w^4 := pow_le_pow_right₀ h (by norm_num)
    nlinarith

theorem four_le {w : ℝ} (hw : 0 ≤ w) : (1+2*w)^4 ≤ 81*(1+w^4) := by
  rcases le_total w 1 with h | h
  · have h1 : (1+2*w)^4 ≤ 3^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    nlinarith [pow_nonneg hw 4]
  · have h1 : (1+2*w)^4 ≤ (3*w)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    nlinarith

theorem prod_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ x^3 + y^3 + z^3 := by
  have h1 : 0 ≤ (x+y+z)*((x-y)^2 + (y-z)^2 + (z-x)^2) := by positivity
  nlinarith [pow_nonneg hx 3, pow_nonneg hy 3, pow_nonneg hz 3]

/-- The error times the weight, on one path. -/
theorem err_weight (hL : 1 ≤ L) (hLN : L ≤ N) (s : ℕ → ℝ) : errBound N L s * countWeight N s ≤
    100 * (N*√(N:ℝ)/L + √(N:ℝ)*√(L:ℝ)) * (3 + tailFour (N-1) s + (osc N s)^4/(N:ℝ)^2 +
      (osc (L+1) (stepsFrom (N-1-L) s))^4/(L:ℝ)^2) := by
  classical
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hN1 : (L:ℝ) ≤ N := by exact_mod_cast hLN
  let r := √(N:ℝ)
  let q := √(L:ℝ)
  have hq : 1 ≤ q := Real.one_le_sqrt.mpr hL1
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (hL1.trans hN1)
  have hqr : q ≤ r := Real.sqrt_le_sqrt hN1
  have hr2 : r^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hq2 : q^2 = L := Real.sq_sqrt (Nat.cast_nonneg _)
  let O := osc N s
  let c := osc (L+1) (stepsFrom (N-1-L) s)
  let w := O/r
  let v := c/q
  let A := lastSlope (N-1) s
  have hO : 0 ≤ O := osc_nonneg _ _
  have hc : 0 ≤ c := osc_nonneg _ _
  have hA : 0 ≤ A := lastSlope_nonneg _ _
  have hw : 0 ≤ w := by positivity
  have hv : 0 ≤ v := by positivity
  have hr0 : r ≠ 0 := by positivity
  have hq0 : q ≠ 0 := by positivity
  have eO : O = r*w := by simp only [w]; field_simp
  have ec : c = q*v := by simp only [v]; field_simp
  have ew : O^4/(N:ℝ)^2 = w^4 := by rw [← hr2, eO]; field_simp
  have ev : c^4/(L:ℝ)^2 = v^4 := by rw [← hq2, ec]; field_simp
  have eA : tailFour (N-1) s = A^4 := (lastSlope_four _ _).symm
  change errBound N L s * countWeight N s ≤
    100*(N*r/L + r*q)*(3 + tailFour (N-1) s + O^4/(N:ℝ)^2 + c^4/(L:ℝ)^2)
  rw [ew, ev, eA]
  let Z := 3 + A^4 + w^4 + v^4
  have hZ : 0 ≤ Z := by positivity
  have hW := countWeight_le hr eO hw
  have hW0 := countWeight_nonneg N s
  have hL0 : (0:ℝ) < L := by linarith
  -- the part before the last L steps
  have p1 : (1/q + O*2/L) * countWeight N s ≤ 27*(N*r/L)*Z := by
    have h1 : 1/q + O*2/L ≤ r/L*(1+2*w) := by
      have h2 : 1/q ≤ r/L := by
        rw [← hq2, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      rw [eO]
      calc 1/q + r*w*2/L ≤ r/L + r*w*2/L := by linarith
        _ = _ := by ring
    calc (1/q + O*2/L) * countWeight N s ≤ (r/L*(1+2*w)) * (r^2*(1+2*w)^2) :=
          mul_le_mul h1 hW hW0 (by positivity)
      _ = N*r/L*(1+2*w)^3 := by rw [hr2]; ring
      _ ≤ N*r/L*(27*(1+w^4)) := by gcongr; exact cube_le hw
      _ ≤ N*r/L*(27*Z) := by
          gcongr
          simp only [Z]
          linarith [pow_nonneg hA 4, pow_nonneg hv 4]
      _ = _ := by ring
  -- the part with the highest point among the last L steps
  have p2 : (if top 0 s (N-1) - psum s N ≤ 2*c then 2 + 2*A else 0) * countWeight N s ≤
      54*(r*q)*Z := by
    split_ifs with h
    swap
    · rw [zero_mul]; positivity
    have h1 : countWeight N s ≤ (r*(1+2*w))*(q*(1+2*v)) := by
      have h2 := top_le_osc N s
      have h3 : max 0 (top 0 s (N-1) - psum s N) ≤ 2*c := max_le (by linarith) h
      have h4 := floor_le_top 0 s (N-1)
      unfold countWeight
      refine mul_le_mul ?_ ?_ (by linarith [le_max_left 0 (top 0 s (N-1) - psum s N)])
        (by positivity)
      · have : top 0 s (N-1) ≤ r*w := h2.trans_eq eO
        nlinarith [mul_nonneg (by linarith : 0 ≤ r) hw]
      · rw [ec] at h3; nlinarith
    calc (2+2*A) * countWeight N s ≤ (2*(1+2*A)) * ((r*(1+2*w))*(q*(1+2*v))) :=
          mul_le_mul (by linarith) h1 hW0 (by positivity)
      _ = 2*(r*q)*((1+2*A)*(1+2*w)*(1+2*v)) := by ring
      _ ≤ 2*(r*q)*((1+2*A)^3 + (1+2*w)^3 + (1+2*v)^3) := by
          gcongr; exact prod_le (by positivity) (by positivity) (by positivity)
      _ ≤ 2*(r*q)*(27*(1+A^4) + 27*(1+w^4) + 27*(1+v^4)) := by
          gcongr <;> exact cube_le ‹_›
      _ = _ := by simp only [Z]; ring
  have e1 : errBound N L s = (1/q + O*2/L) +
      (if top 0 s (N-1) - psum s N ≤ 2*c then 2 + 2*A else 0) := rfl
  rw [e1, add_mul]
  have h5 : 0 ≤ N*r/L*Z := by positivity
  have h6 : 0 ≤ r*q*Z := by positivity
  change _ ≤ 100*(N*r/L + r*q)*Z
  linarith

theorem steps_law (a : ℕ) : gaussLaw.map (stepsFrom a) = gaussLaw :=
  SharpCount.Mesh.gaussLaw_comp fun _ _ h => Nat.add_left_cancel h

/-- A mean over the steps from a on. -/
theorem steps_int {f : (ℕ → ℝ) → ℝ} (hf : Integrable f gaussLaw) (a : ℕ) :
    Integrable (fun g => f (stepsFrom a g)) gaussLaw ∧
      ∫ g, f (stepsFrom a g) ∂gaussLaw = ∫ g, f g ∂gaussLaw := by
  have hm := steps_measurable a
  constructor
  · rw [← steps_law a] at hf
    exact hf.comp_aemeasurable hm.aemeasurable
  · conv_rhs => rw [← steps_law a]
    rw [← steps_law a] at hf
    exact (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm

/-- A lower integral from a bound for the function and for the mean. -/
theorem lint_le {f u : (ℕ → ℝ) → ℝ} {c : ℝ} (h1 : ∀ s, f s ≤ u s) (h0 : ∀ s, 0 ≤ u s)
    (hu : Integrable u gaussLaw) (hc : ∫ s, u s ∂gaussLaw ≤ c) :
    ∫⁻ s, ENNReal.ofReal (f s) ∂gaussLaw ≤ ENNReal.ofReal c := by
  refine (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (h1 s)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ h0)]
  exact ENNReal.ofReal_le_ofReal hc

theorem tail_mean : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∫ g, tailFour n g ∂gaussLaw ≤ C := by
  refine ⟨fourth * ∑' i : ℕ, 1 / ((i:ℝ)+1)^2 + 1, ?_,
    fun n => (tailFour_mean n).trans (by linarith)⟩
  have h1 : 0 ≤ ∑' i : ℕ, 1 / ((i:ℝ)+1)^2 := tsum_nonneg fun i => by positivity
  linarith [mul_nonneg fourth_nonneg h1]

/-- The error. The two terms are equal for L of order N^(2/3), and then they are of order
N^(5/6). -/
theorem inside_err : ∃ C : ℝ, 0 < C ∧ ∀ N L : ℕ, 1 ≤ L → L ≤ N →
    ∫⁻ s, ENNReal.ofReal (errBound N L s * countWeight N s) ∂gaussLaw ≤
      ENNReal.ofReal (C * (N*√(N:ℝ)/L + √(N:ℝ)*√(L:ℝ))) := by
  obtain ⟨C₁, hC₁, h1⟩ := osc_four
  obtain ⟨C₂, hC₂, h2⟩ := tail_mean
  refine ⟨100*(3 + C₂ + C₁ + 4*C₁), by positivity, fun N L hL hLN => ?_⟩
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨i1, e1⟩ := h1 N (by omega)
  obtain ⟨i2, e2⟩ := h1 (L+1) (by omega)
  obtain ⟨i3, e3⟩ := steps_int i2 (N-1-L)
  have j1 : Integrable (fun s => 3 + tailFour (N-1) s) gaussLaw :=
    (integrable_const _).add (tailFour_integrable _)
  have j2 : Integrable (fun s => 3 + tailFour (N-1) s + (osc N s)^4/(N:ℝ)^2) gaussLaw :=
    j1.add (i1.div_const _)
  have j3 : Integrable (fun s => 3 + tailFour (N-1) s + (osc N s)^4/(N:ℝ)^2 +
      (osc (L+1) (stepsFrom (N-1-L) s))^4/(L:ℝ)^2) gaussLaw := j2.add (i3.div_const _)
  refine lint_le (err_weight hL hLN) (fun s => ?_) (j3.const_mul _) ?_
  · have := tailFour_nonneg (N-1) s
    positivity
  rw [integral_const_mul, integral_add j2 (i3.div_const _), integral_add j1 (i1.div_const _),
    integral_add (integrable_const _) (tailFour_integrable _), integral_div, integral_div, e3]
  simp only [integral_const, probReal_univ, one_smul]
  have k1 : (∫ g, (osc N g)^4 ∂gaussLaw)/(N:ℝ)^2 ≤ C₁ := (div_le_iff₀ (by positivity)).mpr e1
  have k2 : (∫ g, (osc (L+1) g)^4 ∂gaussLaw)/(L:ℝ)^2 ≤ 4*C₁ := by
    refine (div_le_iff₀ (by positivity)).mpr (e2.trans ?_)
    have : ((L+1 : ℕ):ℝ) ≤ 2*L := by exact_mod_cast (by omega : L+1 ≤ 2*L)
    have h3 : ((L+1 : ℕ):ℝ)^2 ≤ (2*L)^2 := by gcongr
    nlinarith
  have k3 : 0 ≤ N*√(N:ℝ)/L + √(N:ℝ)*√(L:ℝ) := by positivity
  have k4 := h2 (N-1)
  have k5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (le_refl (3:ℝ)) k4) k1)
    k2) (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) k3)
  refine k5.trans_eq (by ring)

/-- The paths without a positive sum. -/
theorem inside_zero : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∫⁻ s, {s | top 0 s (N-1) ≤ 0}.indicator
      (fun s => ENNReal.ofReal (countWeight N s)) s ∂gaussLaw ≤ ENNReal.ofReal (C * √(N:ℝ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := osc_four
  refine ⟨2 + C₁, by positivity, fun N hN => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  let r := √(N:ℝ)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hr2 : r^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨i1, e1⟩ := h1 N hN
  have i2 : Integrable (fun s => 2 + (osc N s)^4/(N:ℝ)^2) gaussLaw :=
    (integrable_const _).add (i1.div_const _)
  have key (s : ℕ → ℝ) : {s | top 0 s (N-1) ≤ 0}.indicator (countWeight N) s ≤
      r*(2 + (osc N s)^4/(N:ℝ)^2) := by
    have hO := osc_nonneg N s
    by_cases h : top 0 s (N-1) ≤ 0
    swap
    · rw [indicator_of_notMem h]; positivity
    rw [indicator_of_mem (show s ∈ {s | top 0 s (N-1) ≤ 0} from h)]
    have h2 := le_antisymm h (floor_le_top 0 s (N-1))
    have h3 := (abs_le.mp (abs_le_osc (s := s) (le_refl N))).1
    have h4 : countWeight N s ≤ 1 + osc N s := by
      rw [countWeight, h2]
      have := max_le hO (show 0 - psum s N ≤ osc N s by linarith)
      linarith
    let w := osc N s/r
    have hw : 0 ≤ w := by positivity
    have e : osc N s = r*w := by simp only [w]; field_simp
    have e2 : (osc N s)^4/(N:ℝ)^2 = w^4 := by rw [← hr2, e]; field_simp
    have h5 : w ≤ 1 + w^4 := by nlinarith [sq_nonneg (w^2-1), sq_nonneg (w-1), sq_nonneg w]
    rw [e2]
    refine h4.trans ?_
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ r)]
  have e3 (s : ℕ → ℝ) : {s | top 0 s (N-1) ≤ 0}.indicator
      (fun s => ENNReal.ofReal (countWeight N s)) s =
        ENNReal.ofReal ({s | top 0 s (N-1) ≤ 0}.indicator (countWeight N) s) := by
    by_cases h : s ∈ {s | top 0 s (N-1) ≤ 0}
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
  simp only [e3]
  refine lint_le key (fun s => ?_) (i2.const_mul r) ?_
  · have hO := osc_nonneg N s; positivity
  rw [integral_const_mul, integral_add (integrable_const _) (i1.div_const _), integral_div]
  simp only [integral_const, probReal_univ, one_smul]
  have k1 : (∫ g, (osc N g)^4 ∂gaussLaw)/(N:ℝ)^2 ≤ C₁ := (div_le_iff₀ (by positivity)).mpr e1
  change r*_ ≤ (2+C₁)*r
  nlinarith

/-! ### The loss -/

theorem gap_le_osc (N : ℕ) (s : ℕ → ℝ) : loss 0 0 s (N-1) ≤ osc N s := by
  rw [loss]; linarith [top_le_osc N s, floor_le_topPar 0 0 s (N-1)]

/-- The loss is at most the largest step. -/
theorem gap_pow (N : ℕ) (s : ℕ → ℝ) :
    (loss 0 0 s (N-1))^16 ≤ ∑ l ∈ Finset.range N, (s l)^16 := by
  have h0 := loss_nonneg 0 0 s (N-1)
  have hs (l : ℕ) : 0 ≤ (s l)^16 := (show Even 16 by decide).pow_nonneg _
  rcases top_cases 0 s (N-1) with h | ⟨j, hj, h⟩
  · have h1 : loss 0 0 s (N-1) = 0 := by
      refine le_antisymm ?_ h0
      rw [loss, h]; linarith [floor_le_topPar 0 0 s (N-1)]
    rw [h1, zero_pow (by norm_num)]
    exact Finset.sum_nonneg fun l _ => hs l
  · rcases Nat.eq_zero_or_pos (j%2) with h2 | h2
    · have h1 : loss 0 0 s (N-1) = 0 := by
        refine le_antisymm ?_ h0
        rw [loss, h]; linarith [le_topPar (m := 0) (s := s) hj h2]
      rw [h1, zero_pow (by norm_num)]
      exact Finset.sum_nonneg fun l _ => hs l
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      have h3 := le_topPar (m := 0) (s := s) (show k ≤ N-1 by omega) (show k%2 = 0 by omega)
      have h4 : loss 0 0 s (N-1) ≤ s k := by rw [loss, h, psum_succ]; linarith
      refine (pow_le_pow_left₀ h0 h4 16).trans ?_
      exact Finset.single_le_sum (f := fun l => (s l)^16) (fun l _ => hs l)
        (Finset.mem_range.mpr (by omega))

theorem step_moment : ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, Integrable (fun g : ℕ → ℝ => (g l)^16) gaussLaw ∧
    ∫ g : ℕ → ℝ, (g l)^16 ∂gaussLaw ≤ C := by
  have hi : Integrable (fun x : ℝ => x^16) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((16:ℕ):ENNReal)
      (ENNReal.natCast_ne_top 16)).integrable_norm_pow (by norm_num)
    exact h.congr (ae_of_all _ fun x => Even.pow_abs (by decide) x)
  refine ⟨|∫ x, x^16 ∂gaussianReal 0 1| + 1, by positivity, fun l => ?_⟩
  have h1 : gaussLaw.map (fun g : ℕ → ℝ => g l) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval _ l
  have hm : AEMeasurable (fun g : ℕ → ℝ => g l) gaussLaw := (measurable_pi_apply l).aemeasurable
  constructor
  · rw [← h1] at hi
    exact hi.comp_aemeasurable hm
  · have h2 : ∫ g : ℕ → ℝ, (g l)^16 ∂gaussLaw = ∫ x, x^16 ∂gaussianReal 0 1 := by
      rw [← h1] at hi ⊢
      exact (integral_map hm hi.aestronglyMeasurable).symm
    rw [h2]; linarith [le_abs_self (∫ x, x^16 ∂gaussianReal 0 1)]

/-- The square of the loss. θ is N^(1/16) or more. -/
theorem inside_two : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (θ : ℝ), 1 ≤ N → 1 ≤ θ → N ≤ θ^16 →
    ∫⁻ s, ENNReal.ofReal ((loss 0 0 s (N-1))^2 * countWeight N s) ∂gaussLaw ≤
      ENNReal.ofReal (C * (N * θ^2)) := by
  obtain ⟨C₁, hC₁, h1⟩ := osc_four
  obtain ⟨C₂, hC₂, h2⟩ := step_moment
  refine ⟨82 + 81*C₁ + C₂, by positivity, fun N θ hN hθ hNθ => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hθ0 : 0 < θ := by linarith
  let r := √(N:ℝ)
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hr2 : r^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨i1, e1⟩ := h1 N hN
  have i2 : Integrable (fun s : ℕ → ℝ => ∑ l ∈ Finset.range N, (s l)^16) gaussLaw :=
    integrable_finsetSum _ fun l _ => (h2 l).1
  have i3 : Integrable (fun s => 82 + 81*((osc N s)^4/(N:ℝ)^2)) gaussLaw :=
    (integrable_const _).add ((i1.div_const _).const_mul _)
  have i4 : Integrable (fun s : ℕ → ℝ => 82 + 81*((osc N s)^4/(N:ℝ)^2) +
      (∑ l ∈ Finset.range N, (s l)^16)/N) gaussLaw := i3.add (i2.div_const _)
  have key (s : ℕ → ℝ) : (loss 0 0 s (N-1))^2 * countWeight N s ≤ N*θ^2*(82 +
      81*((osc N s)^4/(N:ℝ)^2) + (∑ l ∈ Finset.range N, (s l)^16)/N) := by
    have hO := osc_nonneg N s
    let w := osc N s/r
    have hw : 0 ≤ w := by positivity
    have e : osc N s = r*w := by simp only [w]; field_simp
    have e2 : (osc N s)^4/(N:ℝ)^2 = w^4 := by rw [← hr2, e]; field_simp
    let D := loss 0 0 s (N-1)
    have hD : 0 ≤ D := loss_nonneg _ _ _ _
    let x := D/θ
    have hx : 0 ≤ x := by positivity
    have eD : D = θ*x := by simp only [x]; field_simp
    have h3 : x^16 ≤ (∑ l ∈ Finset.range N, (s l)^16)/N := by
      rw [div_pow]
      have h4 := gap_pow N s
      exact div_le_div₀ ((pow_nonneg hD 16).trans h4) h4 hN0 hNθ
    have h5 : x^4 ≤ 1 + x^16 := by
      have : x^16 = (x^4)^4 := by ring
      rw [this]
      nlinarith [sq_nonneg ((x^4)^2-1), sq_nonneg (x^4-1), sq_nonneg (x^4)]
    have h6 : x^2*(1+2*w)^2 ≤ x^4 + (1+2*w)^4 := by
      nlinarith [sq_nonneg (x^2 - (1+2*w)^2), sq_nonneg (x^2), sq_nonneg ((1+2*w)^2)]
    rw [e2]
    calc D^2*countWeight N s ≤ D^2*(r^2*(1+2*w)^2) :=
          mul_le_mul_of_nonneg_left (countWeight_le hr e hw) (sq_nonneg D)
      _ = N*θ^2*(x^2*(1+2*w)^2) := by rw [hr2, eD]; ring
      _ ≤ N*θ^2*(82 + 81*w^4 + (∑ l ∈ Finset.range N, (s l)^16)/N) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [four_le hw]
  refine lint_le key (fun s => ?_) (i4.const_mul _) ?_
  · have hO := osc_nonneg N s
    have h3 : 0 ≤ ∑ l ∈ Finset.range N, (s l)^16 :=
      Finset.sum_nonneg fun l _ => (show Even 16 by decide).pow_nonneg _
    positivity
  rw [integral_const_mul, integral_add i3 (i2.div_const _),
    integral_add (integrable_const _) ((i1.div_const _).const_mul _), integral_const_mul,
    integral_div, integral_div, integral_finsetSum _ fun l _ => (h2 l).1]
  simp only [integral_const, probReal_univ, one_smul]
  have k1 : (∫ g, (osc N g)^4 ∂gaussLaw)/(N:ℝ)^2 ≤ C₁ := (div_le_iff₀ (by positivity)).mpr e1
  have k2 : (∑ l ∈ Finset.range N, ∫ g : ℕ → ℝ, (g l)^16 ∂gaussLaw)/N ≤ C₂ := by
    refine (div_le_iff₀ hN0).mpr ((Finset.sum_le_sum fun l _ => (h2 l).2).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [mul_comm _ (N*θ^2)]
  refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end OracleCount.PhiFinite
