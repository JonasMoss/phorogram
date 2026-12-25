module

public import TameBins.SparseProbPairs
import Mathlib.Tactic

/-!
# The sparse law, probability: windows that are not good, part 2

The probability that no site of a window has a gap with few points to the left of it (the events 1
and 2 of P2 in the note), and the bound for blocks that are not good (`good_fail`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Prob
open OracleCount

variable {n : ℕ} {ν : Measure ℝ} {Y : ℝ}

/-! ### Numbers -/

theorem half_exp_le {G : ℝ} (hn : 4 * G ^ 2 ≤ n) (hG : 1 ≤ G) :
    G / n ≤ 1 / 2 ∧ 1 / 2 * Real.exp (-G) ≤ (1 - G / n) ^ n := by
  have hn0 : (0 : ℝ) < n := by nlinarith
  have h1 : G / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; nlinarith
  refine ⟨h1, ?_⟩
  set g := G / n
  have hg : 0 ≤ g := by positivity
  have hng : n * g = G := by simp only [g]; field_simp
  have hng2 : n * g ^ 2 ≤ 1 / 4 := by
    have : n * g ^ 2 = G ^ 2 / n := by simp only [g]; field_simp
    rw [this, div_le_iff₀ hn0]; linarith
  have h2 : -g - 2 * g ^ 2 ≤ Real.log (1 - g) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
    have h3 : (1 - g)⁻¹ ≤ 1 + g + 2 * g ^ 2 := by
      rw [← one_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg g) (show 0 ≤ 1 - 2 * g by linarith)]
    linarith
  have h4 : (1 - g) ^ n = Real.exp (n * Real.log (1 - g)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
  rw [h4]
  have h5 : -G - 1 / 2 ≤ n * Real.log (1 - g) := by
    have := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith
  refine le_trans ?_ (Real.exp_le_exp.2 h5)
  rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]

/-- The ratio of the geometric sum for the second event. -/
def ratio : ℝ := Real.exp (1 / 2) * (3 / 2 : ℝ) ^ (-(3 / 2) : ℝ)

theorem ratio_facts : 0 ≤ ratio ∧ ratio < 1 ∧ Real.exp (1 / 2) * (1 - ratio)⁻¹ ≤ 17 := by
  have h0 : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 1.6488 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h2 : (3 / 2 : ℝ) ^ (-(3 / 2) : ℝ) ≤ 0.5444 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : 0 < (3 / 2 : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : ratio ≤ 1.6488 * 0.5444 := mul_le_mul h1 h2 h3.le (by norm_num)
  refine ⟨(mul_pos h0 h3).le, h4.trans_lt (by norm_num), ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  linarith

variable [IsProbabilityMeasure ν]

/-! ### Gaps -/

theorem gap_fail (h : Spread ν n Y) {b : ℝ} (hb : 0 ≤ b) {B M : ℕ}
    (hM : M = ⌈Real.exp (B + 3) * (3 / 2 : ℝ) ^ (B / 2 : ℝ)⌉₊) (hY : b + M * (B + 3) ≤ Y)
    (hn : 4 * (B + 3 : ℝ) ^ 2 ≤ n) :
    (sampleLaw n ν).real {Z | ¬∃ i < M, num (pts Y Z) (Ioo (b + i * (B + 3))
      (b + i * (B + 3) + (B + 3))) = 0 ∧ ∀ a : ℝ, 0 ≤ a → a ≤ b + i * (B + 3) →
        (num (pts Y Z) (Icc a (b + i * (B + 3))) : ℝ) ≤ 3 / 2 * (b + i * (B + 3) - a) + B} ≤
      36 * (2 / 3 : ℝ) ^ (B / 2 : ℝ) := by
  set G : ℝ := B + 3 with hG
  have hG1 : 1 ≤ G := by linarith [B.cast_nonneg (α := ℝ)]
  set x : ℕ → ℝ := fun i => b + i * G with hx
  have hn0 : (0 : ℝ) < n := by nlinarith
  obtain ⟨hg, hge⟩ := half_exp_le hn hG1
  set M₀ := Real.exp G * (3 / 2 : ℝ) ^ (B / 2 : ℝ)
  have hr1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (B / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
  have hr2 : (2 / 3 : ℝ) ^ (B / 2 : ℝ) = ((3 / 2 : ℝ) ^ (B / 2 : ℝ))⁻¹ := by
    rw [← Real.inv_rpow (by norm_num)]; norm_num
  set R := (3 / 2 : ℝ) ^ (B / 2 : ℝ)
  have hR0 : 0 < R := by linarith
  have hM1 : 1 ≤ M₀ := by
    have := Real.add_one_le_exp G
    nlinarith
  have hM2 : M₀ ≤ M := hM ▸ Nat.le_ceil _
  have hM3 : (M : ℝ) ≤ 2 * M₀ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M₀ by linarith)
    rw [← hM] at this; linarith
  have hMp : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  let A (i : ℕ) : Set ℝ := Ioo (x i) (x i + G)
  have hstep : ∀ i j : ℕ, i < j → x i + G ≤ x j := fun i j hij => by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    simp only [hx]; nlinarith
  have hA : ∀ i < M, A i ∩ Ioo 0 Y = A i := fun i hi => by
    refine inter_eq_left.2 fun v hv => ⟨lt_of_le_of_lt (by positivity) hv.1, hv.2.trans_le ?_⟩
    have := hstep i M hi
    linarith
  have hAm : ∀ i < M, n * ν.real (A i) = G := fun i hi => by
    have h1 := h.real (measurableSet_Ioo (a := x i) (b := x i + G))
    change n * ν.real (A i ∩ Ioo 0 Y) = volume.real (A i ∩ Ioo 0 Y) at h1
    rw [hA i hi] at h1
    rw [h1, Real.volume_real_Ioo_of_le (by linarith)]; ring
  -- no gap at all
  have hE1 : (sampleLaw n ν).real {Z | ∀ i : Fin M, tally Z (A i) ≠ 0} ≤ 2 * R⁻¹ := by
    have h1 := none_empty (n := n) (ν := ν) hMp (S := fun i => A i) (fun i => measurableSet_Ioo)
      (fun i j hij => by
        rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e)) with h2 | h2
        · exact Set.disjoint_left.2 fun v h3 h4 =>
            absurd (hstep _ _ h2) (not_le.2 (h4.1.trans h3.2))
        · exact Set.disjoint_left.2 fun v h3 h4 =>
            absurd (hstep _ _ h2) (not_le.2 (h3.1.trans h4.2)))
      hg (fun i => by rw [eq_div_iff hn0.ne', mul_comm]; exact hAm i i.2)
    refine h1.trans ?_
    have h2 : 1 / 2 * R ≤ M * (1 - G / n) ^ n := by
      calc 1 / 2 * R = M₀ * (1 / 2 * Real.exp (-G)) := by
            have : Real.exp G * Real.exp (-G) = 1 := by rw [← Real.exp_add]; simp
            simp only [M₀]; linear_combination (-(1 / 2) * R) * this
        _ ≤ _ := mul_le_mul hM2 hge (by positivity) (by positivity)
    calc _ ≤ (1 / 2 * R)⁻¹ := inv_anti₀ (by positivity) h2
      _ = _ := by rw [mul_inv]; norm_num
  -- a gap with many points to the left
  let F (i m : ℕ) : Set (Fin n → ℝ) := {Z | tally Z (A i) = 0 ∧
    (3 / 2 * m + B : ℝ) ≤ tally Z (Icc (x i - (m + 1)) (x i) ∩ Ioo 0 Y)}
  have hF : ∀ i < M, ∀ m, (sampleLaw n ν).real (F i m) ≤
      Real.exp (-G) * (R⁻¹ * R⁻¹) * Real.exp (1 / 2) * ratio ^ m := fun i hi m => by
    have h1 := chernoff (n := n) (ν := ν) (measurableSet_Ioo (a := x i) (b := x i + G))
      ((measurableSet_Icc (a := x i - (m + 1)) (b := x i)).inter
        (measurableSet_Ioo (a := 0) (b := Y)))
      (Set.disjoint_left.2 fun v h3 h4 => absurd h4.1.2 (not_le.2 h3.1))
      (show (1 : ℝ) ≤ 3 / 2 by norm_num) (3 / 2 * m + B : ℝ)
    refine h1.trans ?_
    have h2 := h.le (measurableSet_Icc (a := x i - (m + 1)) (b := x i))
      (show x i - ((m : ℝ) + 1) ≤ x i by linarith [m.cast_nonneg (α := ℝ)]) subset_rfl
    have h3 := hAm i hi
    change n * ν.real (Ioo (x i) (x i + G)) = G at h3
    rw [h3]
    have h4 : (3 / 2 : ℝ) ^ (-(3 / 2 * m + B : ℝ)) =
        ((3 / 2 : ℝ) ^ (-(3 / 2) : ℝ)) ^ m * (R⁻¹ * R⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← mul_inv,
        ← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h5 : Real.exp (-G + (3 / 2 - 1) *
        (n * ν.real (Icc (x i - (m + 1)) (x i) ∩ Ioo 0 Y))) ≤
        Real.exp (-G) * (Real.exp (1 / 2) * Real.exp (1 / 2) ^ m) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    rw [ratio, mul_pow]; ring
  have hE2 : (sampleLaw n ν).real (⋃ i ∈ Finset.range M, ⋃ m ∈ Finset.range n, F i m) ≤
      34 * R⁻¹ := by
    obtain ⟨r0, r1, r2⟩ := ratio_facts
    calc _ ≤ ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range n, (sampleLaw n ν).real (F i m) :=
          (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ i ∈ Finset.range M, ∑ m ∈ Finset.range n,
            Real.exp (-G) * (R⁻¹ * R⁻¹) * Real.exp (1 / 2) * ratio ^ m :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun m _ =>
            hF i (Finset.mem_range.1 hi) m
      _ = M * (Real.exp (-G) * (R⁻¹ * R⁻¹) * (Real.exp (1 / 2) *
            ∑ m ∈ Finset.range n, ratio ^ m)) := by
          simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (2 * M₀) * (Real.exp (-G) * (R⁻¹ * R⁻¹) * 17) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left (geom_le r0 r1 n) (Real.exp_pos _).le).trans r2
      _ = _ := by
          have h1 : Real.exp G * Real.exp (-G) = 1 := by rw [← Real.exp_add]; simp
          have h2 : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0.ne'
          simp only [M₀]
          linear_combination (34 * R * R⁻¹ * R⁻¹) * h1 + 34 * R⁻¹ * h2
  rw [hr2]
  refine (measureReal_mono (s₂ := {Z | ∀ i : Fin M, tally Z (A i) ≠ 0} ∪
    ⋃ i ∈ Finset.range M, ⋃ m ∈ Finset.range n, F i m) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hE1 hE2).trans_eq (by ring)))
  intro Z hZ
  by_contra hno
  rw [mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  simp only [mem_ofPred_eq] at h1
  push Not at h1
  obtain ⟨i, hi⟩ := h1
  refine hZ ⟨i, i.2, ?_, fun a ha hax => ?_⟩
  · have h3 := num_le Y Z (A i)
    rw [hA i i.2, hi] at h3
    exact Nat.le_zero.1 h3
  · by_contra hlt
    push Not at hlt
    change 0 ≤ a at ha
    change a ≤ x i at hax
    change 3 / 2 * (x i - a) + B < (num (pts Y Z) (Icc a (x i)) : ℝ) at hlt
    have h3 := Nat.floor_le (sub_nonneg.2 hax)
    have h4 := Nat.lt_floor_add_one (x i - a)
    set m := ⌊x i - a⌋₊
    have h5 : (num (pts Y Z) (Icc a (x i)) : ℝ) ≤
        tally Z (Icc (x i - (m + 1)) (x i) ∩ Ioo 0 Y) :=
      Nat.cast_le.2 ((num_le Y Z _).trans (tally_mono Z (inter_subset_inter_left _
        (Icc_subset_Icc_left (by linarith)))))
    have h6 : (tally Z (Icc (x i - (m + 1)) (x i) ∩ Ioo 0 Y) : ℝ) ≤ n :=
      Nat.cast_le.2 (tally_le _ _)
    have h7 : (m : ℝ) < n := by linarith [B.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
    exact h2 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 i.2, mem_iUnion₂.2
      ⟨m, Finset.mem_range.2 (by exact_mod_cast h7), hi, by linarith⟩⟩)

/-- **P2.** A block is good with a high probability. -/
theorem good_fail (h : Spread ν n Y) {ε δ μ₀ ν' μ : ℝ} {B M T K : ℕ}
    (hc : Constants ε B M T K μ₀ ν' μ δ) (hn : 4 * (B + 3 : ℝ) ^ 2 ≤ n) (j : ℕ)
    (hj : j * T + 2 * T < Y) :
    (sampleLaw n ν).real {Z | ¬Good (pts Y Z) B M T K μ₀ j} ≤ ε ^ 4 / 6 := by
  have hb : (0 : ℝ) ≤ j * T := by positivity
  have hM : (1 : ℝ) ≤ M := by
    have h1 : 0 < M := by rw [hc.sites]; exact Nat.ceil_pos.2 (by positivity)
    exact_mod_cast h1
  have hTM : 4 * ((B + 3 : ℝ) * M) ≤ T := by exact_mod_cast hc.block.1
  have hT : (12 : ℝ) ≤ T := by nlinarith [B.cast_nonneg (α := ℝ)]
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := by linarith
    exact_mod_cast this
  have p1 := gap_fail h hb hc.sites (by linarith) hn
  have p2 := some_fail (n := n) h (a := j * T + T / 4) (b := j * T + T / 2) (by linarith)
    (by linarith) (by linarith)
  have p3 := some_fail (n := n) h (a := j * T + T / 2) (b := j * T + 3 * T / 4) (by linarith)
    (by linarith) (by linarith)
  have p4 := few_fail (n := n) h (j * T) K
  have p5 := apart_fail (n := n) h (j * T) hT1 hc.apart.1 hc.apart.2.1
  have e2 : -((j * T + T / 2 : ℝ) - (j * T + T / 4)) = -(T / 4 : ℝ) := by ring
  have e3 : -((j * T + 3 * T / 4 : ℝ) - (j * T + T / 2)) = -(T / 4 : ℝ) := by ring
  rw [e2] at p2
  rw [e3] at p3
  have g1 := hc.guard.2
  have g2 := hc.block.2
  have g3 := hc.right
  have g4 := hc.apart.2.2
  refine (measureReal_mono (h₂ := measure_ne_top _ _) (fun Z hZ => ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add p1 p2)) p3)) p4)) p5).trans (by linarith)))
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hno
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hno
  exact hZ ⟨h1, h2, h3, h4, h5⟩

end TameBins.Sparse.Prob
