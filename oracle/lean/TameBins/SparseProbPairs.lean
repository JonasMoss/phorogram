module

public import TameBins.SparseProbCount
import Mathlib.Tactic

/-!
# The sparse law, probability: windows that are not good, part 1

The probabilities that a window has no point, that it has many points near its left end, and that
two points have almost a half integer distance (the events 3, 4 and 5 of P2 in the note).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Prob
open OracleCount

variable {n : ℕ} {ν : Measure ℝ} {Y : ℝ} {A I : Set ℝ}

theorem num_pos {Z : Fin n → ℝ} (h : tally Z (I ∩ Ioo 0 Y) ≠ 0) : 1 ≤ num (pts Y Z) I := by
  rw [Ne, tally_eq_zero] at h
  push Not at h
  obtain ⟨i, h1, h2⟩ := h
  exact (ncard_pos (((finite_range Z).inter_of_left _).inter_of_left _)).2
    ⟨Z i, ⟨⟨i, rfl⟩, h2⟩, h1⟩

theorem geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, r ^ m ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => pow_nonneg h0 _

variable [IsProbabilityMeasure ν]

/-- An interval without points. -/
theorem some_fail (h : Spread ν n Y) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Y) :
    (sampleLaw n ν).real {Z | ¬1 ≤ num (pts Y Z) (Ico a b)} ≤ Real.exp (-(b - a)) := by
  have hs : Ico a b ∩ Ioo 0 Y = Ico a b :=
    inter_eq_left.2 fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_le hb⟩
  have h1 := h.real (measurableSet_Ico (a := a) (b := b))
  rw [hs, Real.volume_real_Ico_of_le hab] at h1
  have h2 := empty_le (n := n) (ν := ν) (measurableSet_Ico (a := a) (b := b))
  rw [h1] at h2
  refine (measureReal_mono fun Z hZ => ?_).trans h2
  by_contra h3
  exact hZ (num_pos (by rwa [hs]))

/-- Many points near the left end `b`. -/
theorem few_fail (h : Spread ν n Y) (b : ℝ) (K : ℕ) :
    (sampleLaw n ν).real {Z | ¬∀ u : ℝ, 0 ≤ u →
      (num (pts Y Z) (Icc b (b + u)) : ℝ) ≤ K + 2 * u} ≤ 9 * (2 : ℝ)⁻¹ ^ K := by
  let F (m : ℕ) : Set (Fin n → ℝ) :=
    {Z | (K + 2 * m : ℝ) ≤ tally Z (Icc b (b + (m + 1)) ∩ Ioo 0 Y)}
  have hF : ∀ m, (sampleLaw n ν).real (F m) ≤
      (2 : ℝ)⁻¹ ^ K * Real.exp 1 * (Real.exp 1 / 4) ^ m := fun m => by
    have h1 := many_le (n := n) (ν := ν)
      ((measurableSet_Icc (a := b) (b := b + (m + 1))).inter (measurableSet_Ioo (a := 0) (b := Y)))
      one_le_two (K + 2 * m : ℝ)
    refine h1.trans ?_
    have h2 := h.le (measurableSet_Icc (a := b) (b := b + (m + 1)))
      (show b ≤ b + ((m : ℝ) + 1) by linarith [m.cast_nonneg (α := ℝ)]) subset_rfl
    have h3 : (2 : ℝ) ^ (-(K + 2 * m : ℝ)) = 2⁻¹ ^ K * (1 / 4) ^ m := by
      rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
        Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
      norm_num
    have h4 : Real.exp ((2 - 1) * (n * ν.real (Icc b (b + (m + 1)) ∩ Ioo 0 Y))) ≤
        Real.exp 1 * Real.exp 1 ^ m := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [div_pow, div_pow, one_pow]; ring
  have hsub : {Z : Fin n → ℝ | ¬∀ u : ℝ, 0 ≤ u →
      (num (pts Y Z) (Icc b (b + u)) : ℝ) ≤ K + 2 * u} ⊆ ⋃ m ∈ Finset.range n, F m := by
    intro Z hZ
    simp only [mem_ofPred_eq] at hZ
    push Not at hZ
    obtain ⟨u, hu, h1⟩ := hZ
    have h2 := Nat.floor_le hu
    have h3 := Nat.lt_floor_add_one u
    have h4 : (num (pts Y Z) (Icc b (b + u)) : ℝ) ≤
        tally Z (Icc b (b + (⌊u⌋₊ + 1)) ∩ Ioo 0 Y) :=
      Nat.cast_le.2 ((num_le Y Z _).trans (tally_mono Z (inter_subset_inter_left _
        (Icc_subset_Icc_right (by linarith)))))
    refine mem_iUnion₂.2 ⟨⌊u⌋₊, Finset.mem_range.2 ?_, show _ ≤ _ by linarith⟩
    have h5 : (tally Z (Icc b (b + (⌊u⌋₊ + 1)) ∩ Ioo 0 Y) : ℝ) ≤ n := Nat.cast_le.2 (tally_le _ _)
    have h6 : (⌊u⌋₊ : ℝ) < n := by linarith [K.cast_nonneg (α := ℝ)]
    exact_mod_cast h6
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hg : ∑ m ∈ Finset.range n, (Real.exp 1 / 4) ^ m ≤ (1 - Real.exp 1 / 4)⁻¹ :=
    geom_le (by positivity) (by linarith) n
  calc _ ≤ ∑ m ∈ Finset.range n, (sampleLaw n ν).real (F m) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ m ∈ Finset.range n, (2 : ℝ)⁻¹ ^ K * Real.exp 1 * (Real.exp 1 / 4) ^ m :=
        Finset.sum_le_sum fun m _ => hF m
    _ ≤ (2 : ℝ)⁻¹ ^ K * Real.exp 1 * (1 - Real.exp 1 / 4)⁻¹ := by
        rw [← Finset.mul_sum]; gcongr
    _ ≤ _ := by
        rw [mul_assoc, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        linarith

/-! ### Pairs -/

/-- The law of two observations. -/
theorem pair_law {i j : Fin n} (hij : i ≠ j) :
    (sampleLaw n ν).map (fun Z => (Z i, Z j)) = ν.prod ν := by
  have h := (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ x => x)
    fun _ => aemeasurable_id).indepFun hij
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 h
  rw [(measurePreserving_eval (fun _ : Fin n => ν) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq] at h1
  exact h1

/-- The probability that some pair of observations is in `W`, if the sections of `W` are small. -/
theorem pair_fail {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) {J : Set ℝ} (hJ : MeasurableSet J)
    {p q : ℝ} (hWJ : ∀ v ∉ J, Prod.mk v ⁻¹' W = ∅)
    (hq : ∀ v ∈ J, n * ν.real (Prod.mk v ⁻¹' W) ≤ q) (hp : n * ν.real J ≤ p) (hq0 : 0 ≤ q) :
    (sampleLaw n ν).real {Z | ∃ i j, i < j ∧ (Z i, Z j) ∈ W} ≤ p * q / 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have hp0 : 0 ≤ p := by simpa using hp
    refine (measureReal_mono (s₂ := ∅) fun Z hZ => ?_).trans (by simp; positivity)
    obtain ⟨i, -⟩ := hZ
    exact i.elim0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ i j : Fin n, i ≠ j →
      (sampleLaw n ν).real {Z | (Z i, Z j) ∈ W} ≤ p * q / n ^ 2 := fun i j hij => by
    have e : (sampleLaw n ν).real {Z | (Z i, Z j) ∈ W} = (ν.prod ν).real W := by
      rw [← pair_law hij, map_measureReal_apply (by fun_prop) hW]; rfl
    have e2 : (ν.prod ν).real W = ∫ v, ν.real (Prod.mk v ⁻¹' W) ∂ν := by
      rw [measureReal_def, Measure.prod_apply hW]
      exact (integral_toReal (measurable_measure_prodMk_left hW).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)).symm
    have h2 : ∀ v, ν.real (Prod.mk v ⁻¹' W) ≤ J.indicator (fun _ => q / n) v := fun v => by
      by_cases hv : v ∈ J
      · rw [indicator_of_mem hv, le_div_iff₀ hn', mul_comm]; exact hq v hv
      · rw [indicator_of_notMem hv, hWJ v hv, measureReal_empty]
    rw [e, e2]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
      ((integrable_const _).indicator hJ) (ae_of_all _ h2)).trans ?_
    rw [integral_indicator hJ, setIntegral_const, smul_eq_mul]
    have h3 : ν.real J ≤ p / n := by rw [le_div_iff₀ hn', mul_comm]; exact hp
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
    field_simp
  have hpq : 0 ≤ p * q :=
    mul_nonneg ((mul_nonneg hn'.le measureReal_nonneg).trans hp) hq0
  have hsub : {Z : Fin n → ℝ | ∃ i j, i < j ∧ (Z i, Z j) ∈ W} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin n)), ⋃ i ∈ Finset.Iio j, {Z | (Z i, Z j) ∈ W} := by
    rintro Z ⟨i, j, h2, h3⟩
    exact mem_iUnion₂.2 ⟨j, Finset.mem_univ _, mem_iUnion₂.2 ⟨i, Finset.mem_Iio.2 h2, h3⟩⟩
  calc _ ≤ ∑ j : Fin n, ∑ i ∈ Finset.Iio j, (sampleLaw n ν).real {Z | (Z i, Z j) ∈ W} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun j _ => measureReal_biUnion_finset_le _ _))
    _ ≤ ∑ j : Fin n, ∑ _i ∈ Finset.Iio j, p * q / n ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i hi =>
          h1 i j (Finset.mem_Iio.1 hi).ne
    _ = (∑ j ∈ Finset.range n, (j : ℝ)) * (p * q / n ^ 2) := by
        simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n]
    _ ≤ (n ^ 2 / 2) * (p * q / n ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h3 := Finset.sum_range_id_mul_two n
        have h4 : ((∑ j ∈ Finset.range n, j : ℕ) : ℝ) * 2 ≤ n * n := by
          exact_mod_cast h3.trans_le (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        push_cast at h4
        linarith
    _ = _ := by field_simp

/-- Two points in a window whose distance is almost a multiple of one half. -/
theorem apart_fail (h : Spread ν n Y) (b : ℝ) {T : ℕ} (hT : 1 ≤ T) {μ₀ : ℝ} (h0 : 0 < μ₀)
    (h1 : μ₀ ≤ 1 / 4) :
    (sampleLaw n ν).real {Z | ¬∀ ξ ∈ pts Y Z ∩ Icc b (b + 2 * T),
      ∀ η ∈ pts Y Z ∩ Icc b (b + 2 * T),
      ξ ≠ η → ∀ k : ℤ, μ₀ < |ξ - η - k / 2|} ≤ 27 * T ^ 2 * μ₀ := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set J := Icc b (b + 2 * T) ∩ Ioo 0 Y
  have hJ : MeasurableSet J := measurableSet_Icc.inter measurableSet_Ioo
  let s : Finset ℤ := Finset.Icc (-(4 * T)) (4 * T)
  let W : Set (ℝ × ℝ) := ⋃ k ∈ s, {x | x.1 ∈ J ∧ x.2 ∈ J ∧ |x.1 - x.2 - k / 2| ≤ μ₀}
  have hW : MeasurableSet W := by
    refine Finset.measurableSet_biUnion _ fun k _ => ?_
    exact (measurable_fst hJ).inter ((measurable_snd hJ).inter
      (measurableSet_le (((measurable_fst.sub measurable_snd).sub_const _).norm)
        measurable_const))
  have hsec : ∀ v, n * ν.real (Prod.mk v ⁻¹' W) ≤ (8 * T + 1) * (2 * μ₀) := fun v => by
    have e : Prod.mk v ⁻¹' W ⊆ ⋃ k ∈ s, Icc (v - k / 2 - μ₀) (v - k / 2 + μ₀) ∩ Ioo 0 Y := by
      intro w hw
      obtain ⟨k, hk, -, h3, h4⟩ := mem_iUnion₂.1 hw
      have h5 := abs_le.1 h4
      dsimp only at h5
      exact mem_iUnion₂.2 ⟨k, hk, ⟨by linarith [h5.2], by linarith [h5.1]⟩, h3.2⟩
    calc _ ≤ n * ∑ k ∈ s, ν.real (Icc (v - k / 2 - μ₀) (v - k / 2 + μ₀) ∩ Ioo 0 Y) :=
          mul_le_mul_of_nonneg_left ((measureReal_mono e (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le _ _)) n.cast_nonneg
      _ ≤ ∑ _k ∈ s, 2 * μ₀ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => (h.le measurableSet_Icc ?_ subset_rfl).trans ?_ <;>
            linarith
      _ = _ := by
          have : s.card = 8 * T + 1 := by simp only [s, Int.card_Icc]; omega
          rw [Finset.sum_const, this, nsmul_eq_mul]; push_cast; ring
  have hJm : n * ν.real J ≤ 2 * T :=
    (h.le measurableSet_Icc (by linarith) subset_rfl).trans_eq (by ring)
  have hmain := pair_fail (n := n) (ν := ν) hW hJ (fun v hv => by
    refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
    obtain ⟨k, hk, h3, -⟩ := mem_iUnion₂.1 hw
    exact hv h3) (fun v _ => hsec v) hJm (by positivity)
  refine (measureReal_mono fun Z hZ => ?_).trans (hmain.trans ?_)
  · simp only [mem_ofPred_eq] at hZ ⊢
    push Not at hZ
    obtain ⟨_, ⟨⟨⟨i, rfl⟩, h2⟩, h3⟩, _, ⟨⟨⟨j, rfl⟩, h4⟩, h5⟩, hne, k, h6⟩ := hZ
    have key : ∀ i j : Fin n, ∀ k : ℤ, Z i ∈ J → Z j ∈ J → |Z i - Z j - k / 2| ≤ μ₀ →
        (Z i, Z j) ∈ W := fun i j k h7 h8 h9 => by
      refine mem_iUnion₂.2 ⟨k, ?_, h7, h8, h9⟩
      have h10 := abs_le.1 h9
      have h11 := h7.1; have h12 := h8.1
      have h13 : (k : ℝ) < 4 * T + 1 := by linarith [h11.1, h11.2, h12.1, h12.2]
      have h14 : -(4 * T + 1 : ℝ) < k := by linarith [h11.1, h11.2, h12.1, h12.2]
      have h15 : k < 4 * T + 1 := by exact_mod_cast h13
      have h16 : -(4 * T + 1 : ℤ) < k := by exact_mod_cast h14
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rcases lt_trichotomy i j with h7 | h7 | h7
    · exact ⟨i, j, h7, key i j k ⟨h3, h2⟩ ⟨h5, h4⟩ h6⟩
    · exact absurd (h7 ▸ rfl) hne
    · refine ⟨j, i, h7, key j i (-k) ⟨h5, h4⟩ ⟨h3, h2⟩ ?_⟩
      rw [← abs_neg]; push_cast
      convert h6 using 2; ring
  · nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < T) (by linarith : (0:ℝ) < T)) h0,
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ T) (sub_nonneg.2 hT')) h0.le]

end TameBins.Sparse.Prob
