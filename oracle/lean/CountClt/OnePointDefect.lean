module

public import CountClt.Stops
public import CountClt.Levels
import CountClt.Covariance
import CountClt.Defect
import CountClt.DefectBlocks
import Mathlib.Tactic

/-! # The defect at one point

Cut a problem on [x,z) at a point y. The defect is the count of [x,z) minus the counts of [x,y) and
of [y,z). It depends on the data between the cuts next to y only. So it is of order n^{1/3}, with a
fourth moment. No bound depends on x, y or z. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {b : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The bound for the fourth moment, for level k. -/
def pointBound (C c : ℝ) (M : ℕ → ℝ) (k : ℕ) : ℝ :=
  √(2*C) * √(256*|M 8|) * 81 * (((k:ℝ)+1)^4 * Real.exp (-(c/2*√k)))

theorem pointBound_nonneg {C c : ℝ} {M : ℕ → ℝ} (k : ℕ) : 0 ≤ pointBound C c M k := by
  unfold pointBound; positivity

theorem pointBound_summable {C c : ℝ} (hc : 0 < c) (M : ℕ → ℝ) :
    Summable (pointBound C c M) :=
  (level_summable (c := c/2) (by positivity) 4).mul_left _

/-- **The fourth moment of the defect at one point**, for one n. -/
theorem point_defect_at [IsProbabilityMeasure (densLaw f)] {C c : ℝ} {M : ℕ → ℝ}
    (hT : Tools f b C c M n) (hf : Continuous f) (hb : 0 < b) (hC : 0 ≤ C) (hc : 0 < c)
    (hw : IsWin win) {x y z : ℝ} (hx : 0 ≤ x) (hz : z ≤ 1) (hxy : b ≤ (n:ℝ)^(1/3:ℝ)*(y-x))
    (hyz : b ≤ (n:ℝ)^(1/3:ℝ)*(z-y)) :
    Integrable (fun w => |win f n x z w - win f n x y w - win f n y z w|^4)
        (poissonSample (densLaw f) n) ∧
      ∫ w, |win f n x z w - win f n x y w - win f n y z w|^4 ∂poissonSample (densLaw f) n ≤
        (∑' k, pointBound C c M k) * ((n:ℝ)^(1/3:ℝ))^4 := by
  have hn := hT.npos
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  -- the blocks
  obtain ⟨N, q, s, hq, s0, s2, smono, qs⟩ := exists_blocks hn hb 2
    (fun a => if a = 0 then x else if a = 1 then y else z) (by simpa) (by simpa) (by
      intro a ha
      interval_cases a
      · simp only [zero_add, one_ne_zero, ite_true, ite_false]; exact hxy
      · norm_num only [ite_true, ite_false]; exact hyz)
  have qx : q 0 = x := by rw [← s0]; simpa using qs 0 (by omega)
  have qy : q (s 1) = y := by simpa using qs 1 (by omega)
  have qz : q N = z := by rw [← s2]; simpa using qs 2 le_rfl
  have t0 : 0 < s 1 := by have := smono 0 (by omega); rwa [s0] at this
  have tN : s 1 < N := by have := smono 1 (by omega); rwa [s2] at this
  set t := s 1
  have hN : 0 < N := by omega
  set P := poissonSample (densLaw f) n
  have hid : HasCounts P (fun w => w) (densLaw f) n :=
    ⟨@measurable_id'' _ _ _ (countField_le _), fun E _ => rfl⟩
  let F (k : ℕ) : Set Batch := {w | ∀ κ, ¬ RightStop f n q N (t-1) k w w κ} ∪
    {w | ∀ κ, ¬ LeftStop f n q t k w w κ}
  have hFN : F N = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    rcases hw with hw | hw
    · exact hw _ (Or.inl ⟨Nat.le_add_left _ _, rfl⟩)
    · exact hw _ (Or.inl ⟨tN, rfl⟩)
  have hFp (k : ℕ) : P.real (F k) ≤ 2*C*Real.exp (-(c*√k)) := by
    refine (measureReal_union_le _ _).trans ?_
    have h1 := right_likely hq hb (k := k) hT hC P hid hid (i := t-1) fun _ _ _ _ => rfl
    have h2 := left_likely hq hb (k := k) hT hC P hid hid tN.le fun _ _ _ _ => rfl
    linarith
  have env (k : ℕ) := row_envelope hq hT P hid (lo := t-k-1) (hi := min (t+k) N) (m := 2*k+1)
    (by omega) (min_le_right _ _) (by omega)
  choose Z z1 z2 z3 using env
  let U (k : ℕ) (w : Batch) : ℝ := 2*Z k w
  let A (k j : ℕ) : ℝ := 2^j*(|M j| * (((2*k+1:ℕ):ℝ)*T)^j)
  have hU (k : ℕ) : Moments P (U k) (A k) := (z2 k).const_mul zero_le_two
  let D (w : Batch) : ℝ := win f n x z w - win f n x y w - win f n y z w
  have hxy' : x < y := by linarith [pos_of_mul_pos_right (hb.trans_le hxy) hT0.le]
  have hyz' : y < z := by linarith [pos_of_mul_pos_right (hb.trans_le hyz) hT0.le]
  have mD : Measurable D := by
    have m {u v : ℝ} (h : u < v) : Measurable (win f n u v) :=
      (hw.measurable hf hn h).mono (countField_le _) le_rfl
    exact ((m (hxy'.trans hyz')).sub (m hxy')).sub (m hyz')
  -- the defect between the stops
  have size (k : ℕ) : ∀ᵐ w ∂P, w ∉ F k → |D w| ≤ U k w := by
    filter_upwards [z3 k] with w h1 hω
    simp only [F, mem_union, mem_ofPred_eq, not_or, not_forall, not_not] at hω
    obtain ⟨⟨κ', hR⟩, κ, hL⟩ := hω
    have et : t - 1 + 1 = t := by omega
    have r1 := hR.range hq hb (by omega)
    have r2 := hL.range hq hb tN.le
    rw [et, qy] at r1
    rw [qy] at r2
    -- distances of the stops from y
    have d1 : b/4 ≤ T*(κ'-y) := by
      rcases hR with ⟨-, rfl⟩ | ⟨j, j1, j2, j3, j4⟩
      · rw [qz]; linarith
      · have k1 : y ≤ q j := by rw [← qy]; exact row_mono hq hb (by omega) j3.le
        have k2 := (hq j j3).2.2.1
        have k3 : T*((q (j+1) - q j)/4) ≤ T*(κ'-y) :=
          mul_le_mul_of_nonneg_left (by linarith [j4.2.2.1]) hT0.le
        linarith
    have d2 : b/4 ≤ T*(y-κ) := by
      rcases hL with ⟨-, rfl⟩ | ⟨j, j1, j2, j4⟩
      · rw [qx]; linarith
      · have k1 : q (j+1) ≤ y := by rw [← qy]; exact row_mono hq hb j2 tN.le
        have k2 := (hq j (by omega)).2.2.1
        have k3 : T*((q (j+1) - q j)/4) ≤ T*(y-κ) :=
          mul_le_mul_of_nonneg_left (by linarith [j4.2.2.2]) hT0.le
        linarith
    have l1 : y < κ' := by
      linarith [pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0 < b/4) d1) hT0.le]
    have l2 : κ < y := by
      linarith [pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0 < b/4) d2) hT0.le]
    have l3 : κ' ≤ z := by
      rw [← qz]; exact r1.2.trans (row_mono hq hb (min_le_right _ _) le_rfl)
    have l4 : x ≤ κ := by
      rw [← qx]; exact (row_mono hq hb (Nat.zero_le _) (by omega)).trans r2.1
    have y0 : 0 ≤ y := hx.trans hxy'.le
    -- the splits
    have a1 := (right_add hq hb hR hw hf hn (t := N) le_rfl hx (by rw [et, qy]; exact hxy'.le)).1
    have a2 := (right_add hq hb hR hw hf hn (t := N) le_rfl y0 (by rw [et, qy])).1
    rw [qz, min_eq_right l3] at a1 a2
    have a3 := (left_add hq hb hL hw hf hn (s := 0) (Nat.zero_le _) tN.le hN (v := κ')
      (l3.trans hz) (by rw [qy]; exact l1.le)).1
    have a4 := (left_add hq hb hL hw hf hn (s := 0) (Nat.zero_le _) tN.le hN (v := y)
      (hyz'.le.trans hz) qy.le).1
    rw [qx, max_eq_right l4] at a3 a4
    have e : D w = win f n κ κ' w - win f n κ y w - win f n y κ' w := by
      simp only [D]; rw [a1, a2, a3, a4]; ring
    -- sizes
    have o1 : q (t-k-1) ≤ κ := (row_mono hq hb (by omega) (by omega)).trans r2.1
    have o2 : κ' ≤ q (min (t+k) N) := by
      refine r1.2.trans (row_mono hq hb ?_ (min_le_right _ _)); omega
    have b1 := h1 κ κ' o1 o2 (by nlinarith) win hw
    have b2 := h1 κ y o1 (l1.le.trans o2) d2 win hw
    have b3 := h1 y κ' (o1.trans l2.le) o2 d1 win hw
    have c1 := (hw.range hf hn (l2.trans l1) w).1
    have c2 := (hw.range hf hn l2 w).1
    have c3 := (hw.range hf hn l1 w).1
    rw [e]
    exact abs_le.mpr ⟨by simp only [U]; linarith, by simp only [U]; linarith⟩
  have zero (w : Batch) (hω : w ∉ F 0) : False := by
    simp only [F, mem_union, mem_ofPred_eq, not_or, not_forall, not_not] at hω
    obtain ⟨⟨κ', hR⟩, -⟩ := hω
    rcases hR with ⟨h1, -⟩ | ⟨j, h1, h2, -⟩ <;> omega
  obtain ⟨i1, i2⟩ := levels (h := 0) mD four_ne_zero (fun k _ => hU k) hFN (fun k _ => hFp k)
    (fun k _ => size k) fun k _ hk w hω => by
      obtain rfl : k = 0 := by omega
      exact (zero w hω).elim
  refine ⟨i1, i2.trans ?_⟩
  have term (k : ℕ) : √(2*C*Real.exp (-(c*√k))) * √(A (k+1) (2*4)) ≤ pointBound C c M k * T^4 := by
    have e1 : √(2*C*Real.exp (-(c*√k))) = √(2*C)*Real.exp (-(c/2*√k)) := by
      have : Real.exp (-(c*√k)) = Real.exp (-(c/2*√k))^2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [Real.sqrt_mul (by positivity), this, Real.sqrt_sq (Real.exp_pos _).le]
    have e2 : √(A (k+1) (2*4)) = √(256*|M 8|)*(((2*(k+1)+1:ℕ):ℝ)*T)^4 := by
      have : A (k+1) (2*4) = (256*|M 8|)*((((2*(k+1)+1:ℕ):ℝ)*T)^4)^2 := by simp only [A]; ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [e1, e2]
    have e3 : ((2*(k+1)+1:ℕ):ℝ) ≤ 3*((k:ℝ)+1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc _ ≤ √(2*C)*Real.exp (-(c/2*√k)) * (√(256*|M 8|)*((3*((k:ℝ)+1))*T)^4) := by gcongr
      _ = _ := by unfold pointBound; ring
  refine (Finset.sum_le_sum fun k _ => term k).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((pointBound_summable hc M).sum_le_tsum _ fun k _ => pointBound_nonneg k) (by positivity)

/-- **The fourth moment of the defect at one point.** -/
theorem point_defect (hr : Regular f) (hK : HasCutter f) : ∃ b C : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x y z, 0 ≤ x → z ≤ 1 → b ≤ (n:ℝ)^(1/3:ℝ)*(y-x) → b ≤ (n:ℝ)^(1/3:ℝ)*(z-y) →
      ∀ win, IsWin win →
        Integrable (fun w => |win f n x z w - win f n x y w - win f n y z w|^4)
          (poissonSample (densLaw f) n) ∧
        ∫ w, |win f n x z w - win f n x y w - win f n y z w|^4 ∂poissonSample (densLaw f) n ≤
          C*((n:ℝ)^(1/3:ℝ))^4 := by
  have := hr.h1.prob
  obtain ⟨b, C, c, M, hb, hC, hc, h⟩ := exists_tools hr hK
  refine ⟨b, ∑' k, pointBound C c M k, hb, ?_⟩
  filter_upwards [h] with n hT x y z hx hz hxy hyz win hw
  exact point_defect_at hT hr.cont hb hC.le hc hw hx hz hxy hyz

end OracleCount.CLT
