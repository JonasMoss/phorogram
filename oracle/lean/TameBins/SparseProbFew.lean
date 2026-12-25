module

public import TameBins.SparseProbGap
import Mathlib.Tactic

/-!
# The sparse law, probability: few points outside of the calm blocks

P3 of the note, and the points near the ends of `(0, Y)`. Together: with a high probability at most
`4 ε Y` points are in no calm block (`loose_fail`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Prob
open OracleCount

variable {n : ℕ} {ν : Measure ℝ} {Y : ℝ}

/-- The places that are in no calm block. -/
def loose (Ξ : Set ℝ) (ε Y : ℝ) (B M T K : ℕ) (μ₀ : ℝ) : Set ℝ :=
  {ξ | ¬∃ j, Calm Ξ ε Y B M T K μ₀ j ∧ ξ ∈ Ico ((j + 1) * T : ℝ) ((j + 2) * T)}

/-- The places near the ends of `(0, Y)`. -/
def border (ε Y : ℝ) (T : ℕ) : Set ℝ := Iio (ε * Y + 2 * T) ∪ Ici ((1 - ε) * Y - 3 * T)

theorem measurableSet_border (ε Y : ℝ) (T : ℕ) : MeasurableSet (border ε Y T) :=
  measurableSet_Iio.union measurableSet_Ici

/-- A place in no calm block is near an end, or in a block next to a block that is not good. -/
theorem loose_cases {Ξ : Set ℝ} {ε : ℝ} {B M T K : ℕ} {μ₀ ξ : ℝ} (hT : 1 ≤ T) (h0 : 0 < ξ)
    (hε : 0 ≤ ε * Y) (h : ξ ∈ loose Ξ ε Y B M T K μ₀) : ξ ∈ border ε Y T ∨
      ∃ j, Inner ε Y T j ∧ Inner ε Y T (j + 1) ∧ ξ ∈ Ico ((j + 1) * T : ℝ) ((j + 2) * T) ∧
        ¬(Good Ξ B M T K μ₀ j ∧ Good Ξ B M T K μ₀ (j + 1) ∧ Good Ξ B M T K μ₀ (j + 2)) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  by_contra hno
  rw [not_or, border, mem_union, not_or, mem_Iio, not_lt, mem_Ici, not_le] at hno
  obtain ⟨⟨h1, h2⟩, h3⟩ := hno
  have h4 := Nat.floor_le (div_nonneg h0.le hT'.le)
  have h5 := Nat.lt_floor_add_one (ξ / T)
  rw [le_div_iff₀ hT'] at h4
  rw [div_lt_iff₀ hT'] at h5
  rcases hi : ⌊ξ / T⌋₊ with _ | j
  · rw [hi] at h5; push_cast at h5; linarith
  rw [hi] at h4 h5
  push_cast at h4 h5
  have h6 : ξ ∈ Ico ((j + 1) * T : ℝ) ((j + 2) * T) := ⟨h4, by linarith⟩
  have i1 : Inner ε Y T j := ⟨by linarith, by linarith⟩
  have i2 : Inner ε Y T (j + 1) := ⟨by push_cast; linarith, by push_cast; linarith⟩
  refine h ⟨j, ⟨i1, i2, ?_⟩, h6⟩
  by_contra h7
  exact h3 ⟨j, i1, i2, h6, h7⟩

variable [IsProbabilityMeasure ν]

/-- The mean number of points in a set, on an event. -/
theorem mean_on {I : Set ℝ} (hI : MeasurableSet I) {t a : ℝ} (ht : 2 ≤ t) (ha : 0 < a)
    (hm : n * ν.real I ≤ t) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    Integrable (fun Z => E.indicator (fun Z => (tally Z I : ℝ)) Z) (sampleLaw n ν) ∧
    ∫ Z, E.indicator (fun Z => (tally Z I : ℝ)) Z ∂sampleLaw n ν ≤
      a * t ^ 2 + (sampleLaw n ν).real E / (2 * a) := by
  obtain ⟨m1, m2, m3, m4⟩ := tally_moments (n := n) (ν := ν) hI
  set m := n * ν.real I
  have hm0 : 0 ≤ m := mul_nonneg n.cast_nonneg measureReal_nonneg
  have i1 : Integrable (E.indicator fun _ => (1 : ℝ)) (sampleLaw n ν) :=
    (integrable_const 1).indicator hE
  let q : (Fin n → ℝ) → ℝ := fun Z => a / 2 * ((tally Z I - m) ^ 2 + (2 * m * tally Z I - m ^ 2)) +
    1 / (2 * a) * E.indicator (fun _ => (1 : ℝ)) Z
  have j1 : Integrable (fun Z : Fin n → ℝ => 2 * m * (tally Z I : ℝ) - m ^ 2) (sampleLaw n ν) :=
    (m1.const_mul _).sub (integrable_const _)
  have j2 : Integrable (fun Z : Fin n → ℝ => a / 2 * (((tally Z I : ℝ) - m) ^ 2 +
      (2 * m * tally Z I - m ^ 2))) (sampleLaw n ν) := (m3.add j1).const_mul _
  have hq : Integrable q (sampleLaw n ν) := j2.add (i1.const_mul _)
  have hle : ∀ Z, E.indicator (fun Z => (tally Z I : ℝ)) Z ≤ q Z := fun Z => by
    simp only [q]
    by_cases hZ : Z ∈ E
    · rw [indicator_of_mem hZ, indicator_of_mem hZ]
      have h1 : 0 ≤ (a * tally Z I - 1) ^ 2 / (2 * a) := by positivity
      have h2 : (a * tally Z I - 1) ^ 2 / (2 * a) =
          a / 2 * (tally Z I : ℝ) ^ 2 - tally Z I + 1 / (2 * a) := by field_simp; ring
      nlinarith
    · rw [indicator_of_notMem hZ, indicator_of_notMem hZ]
      have : 0 ≤ a / 2 * (tally Z I : ℝ) ^ 2 := by positivity
      nlinarith
  refine ⟨m1.indicator hE, (integral_mono (m1.indicator hE) hq hle).trans ?_⟩
  have e1 : ∫ Z, q Z ∂sampleLaw n ν = _ := integral_add j2 (i1.const_mul _)
  have e2 : ∫ Z : Fin n → ℝ, (((tally Z I : ℝ) - m) ^ 2 + (2 * m * tally Z I - m ^ 2))
      ∂sampleLaw n ν = _ := integral_add m3 j1
  have e3 : ∫ Z : Fin n → ℝ, (2 * m * (tally Z I : ℝ) - m ^ 2) ∂sampleLaw n ν = _ :=
    integral_sub (m1.const_mul _) (integrable_const _)
  rw [e1, integral_const_mul, integral_const_mul, e2, e3, integral_const_mul, m2,
    integral_indicator hE]
  simp only [integral_const, probReal_univ, measureReal_restrict_apply_univ, smul_eq_mul,
    mul_one]
  have h1 : 2 * m + (2 * m * m - m ^ 2) ≤ 2 * t ^ 2 := by nlinarith
  have h2 : a / 2 * ((∫ Z : Fin n → ℝ, ((tally Z I : ℝ) - m) ^ 2 ∂sampleLaw n ν) +
      (2 * m * m - m ^ 2)) ≤ a / 2 * (2 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 1 / (2 * a) * (sampleLaw n ν).real E = (sampleLaw n ν).real E / (2 * a) := by ring
  rw [h3]; linarith

/-- **P3.** Few points in blocks next to a block that is not good, and few points near the ends. -/
theorem loose_fail (h : Spread ν n Y) {ε δ μ₀ ν' μ : ℝ} {B M T K : ℕ}
    (hc : Constants ε B M T K μ₀ ν' μ δ) (hn : 4 * (B + 3 : ℝ) ^ 2 ≤ n) (hY : 0 < Y) :
    (sampleLaw n ν).real {Z | 4 * ε * Y < num (pts Y Z) (loose (pts Y Z) ε Y B M T K μ₀)} ≤
      ε + (3 / 2 : ℝ) ^ (-(3 * ε * Y)) * Real.exp (ε * Y + 5 / 2 * T) := by
  classical
  obtain ⟨hε, hε1⟩ := hc.eps
  have hM : (1 : ℝ) ≤ M := by
    have h1 : 0 < M := by rw [hc.sites]; exact Nat.ceil_pos.2 (by positivity)
    exact_mod_cast h1
  have hTM : 4 * ((B + 3 : ℝ) * M) ≤ T := by exact_mod_cast hc.block.1
  have hT : (12 : ℝ) ≤ T := by nlinarith [B.cast_nonneg (α := ℝ)]
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hεY : 0 < ε * Y := by positivity
  let Bad (j : ℕ) : Set (Fin n → ℝ) := {Z | ¬(Good (pts Y Z) B M T K μ₀ j ∧
    Good (pts Y Z) B M T K μ₀ (j + 1) ∧ Good (pts Y Z) B M T K μ₀ (j + 2))}
  let E (j : ℕ) : Set (Fin n → ℝ) := toMeasurable (sampleLaw n ν) (Bad j)
  let I (j : ℕ) : Set ℝ := Ico ((j + 1) * T : ℝ) ((j + 2) * T) ∩ Ioo 0 Y
  let J : Finset ℕ := {j ∈ Finset.range ⌊Y / T⌋₊ | Inner ε Y T j ∧ Inner ε Y T (j + 1)}
  have hJ : ∀ j, Inner ε Y T j → Inner ε Y T (j + 1) → j ∈ J := fun j h1 h2 => by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h1, h2⟩
    have h3 := h2.2
    push_cast at h3
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by linarith)]
    push_cast; nlinarith
  have hE : ∀ j ∈ J, (sampleLaw n ν).real (E j) ≤ ε ^ 4 / 2 := fun j hj => by
    have h3 := (Finset.mem_filter.1 hj).2.2.2
    push_cast at h3
    have q0 := good_fail h hc hn j (by nlinarith)
    have q1 := good_fail h hc hn (j + 1) (by push_cast; nlinarith)
    have q2 := good_fail h hc hn (j + 2) (by push_cast; nlinarith)
    have e : (sampleLaw n ν).real (E j) = (sampleLaw n ν).real (Bad j) := by
      rw [measureReal_def, measure_toMeasurable, measureReal_def]
    rw [e]
    refine (measureReal_mono (h₂ := measure_ne_top _ _) (fun Z hZ => ?_)).trans
      ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
        (add_le_add q0 q1)) q2).trans (by linarith)))
    by_contra hno
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hno
    exact hZ ⟨hno.1.1, hno.1.2, hno.2⟩
  have hmean : ∀ j ∈ J,
      Integrable (fun Z => (E j).indicator (fun Z => (tally Z (I j) : ℝ)) Z) (sampleLaw n ν) ∧
      ∫ Z, (E j).indicator (fun Z => (tally Z (I j) : ℝ)) Z ∂sampleLaw n ν ≤ ε ^ 2 * T :=
    fun j hj => by
      have h1 := h.le (measurableSet_Ico (a := ((j + 1) * T : ℝ)) (b := (j + 2) * T))
        (by nlinarith) Ico_subset_Icc_self
      obtain ⟨h2, h3⟩ := mean_on (n := n) (ν := ν) (I := I j) (t := T) (a := ε ^ 2 / (2 * T))
        (measurableSet_Ico.inter measurableSet_Ioo) (by linarith) (by positivity)
        (h1.trans_eq (by ring)) (measurableSet_toMeasurable _ (Bad j))
      refine ⟨h2, h3.trans ?_⟩
      have h4 : (sampleLaw n ν).real (E j) / (2 * (ε ^ 2 / (2 * T))) ≤
          ε ^ 4 / 2 / (2 * (ε ^ 2 / (2 * T))) := by gcongr; exact hE j hj
      refine (add_le_add_right h4 _).trans_eq ?_
      field_simp; ring
  let S : (Fin n → ℝ) → ℝ := fun Z => ∑ j ∈ J, (E j).indicator (fun Z => (tally Z (I j) : ℝ)) Z
  have hS : (sampleLaw n ν).real {Z | ε * Y ≤ S Z} ≤ ε := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw n ν) (f := S)
      (ae_of_all _ fun Z => Finset.sum_nonneg fun j _ =>
        indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _)
      (integrable_finsetSum _ fun j hj => (hmean j hj).1) (ε * Y)
    have h2 : ∫ Z, S Z ∂sampleLaw n ν ≤ ε ^ 2 * Y := by
      calc _ = ∑ j ∈ J, ∫ Z, (E j).indicator (fun Z => (tally Z (I j) : ℝ)) Z ∂sampleLaw n ν :=
            integral_finsetSum _ fun j hj => (hmean j hj).1
        _ ≤ ∑ _j ∈ J, ε ^ 2 * T := Finset.sum_le_sum fun j hj => (hmean j hj).2
        _ = J.card * (ε ^ 2 * T) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Y / T * (ε ^ 2 * T) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h3 : J.card ≤ ⌊Y / T⌋₊ :=
              (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
            exact (Nat.cast_le.2 h3).trans (Nat.floor_le (by positivity))
        _ = _ := by field_simp
    refine le_of_mul_le_mul_left ?_ hεY
    linarith
  have hB : (sampleLaw n ν).real {Z | 3 * ε * Y ≤ tally Z (border ε Y T ∩ Ioo 0 Y)} ≤
      (3 / 2 : ℝ) ^ (-(3 * ε * Y)) * Real.exp (ε * Y + 5 / 2 * T) := by
    refine (many_le (n := n) (ν := ν) ((measurableSet_border ε Y T).inter measurableSet_Ioo)
      (show (1 : ℝ) ≤ 3 / 2 by norm_num) (3 * ε * Y)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : n * ν.real (border ε Y T ∩ Ioo 0 Y) ≤ (ε * Y + 2 * T) + (ε * Y + 3 * T) := by
      have h2 : border ε Y T ∩ Ioo 0 Y ⊆ (Icc 0 (ε * Y + 2 * T) ∩ Ioo 0 Y) ∪
          (Icc ((1 - ε) * Y - 3 * T) Y ∩ Ioo 0 Y) := by
        rintro x ⟨h3 | h3, h4⟩
        · exact Or.inl ⟨⟨h4.1.le, (mem_Iio.1 h3).le⟩, h4⟩
        · exact Or.inr ⟨⟨h3, h4.2.le⟩, h4⟩
      have h3 := h.le (measurableSet_Icc (a := 0) (b := ε * Y + 2 * T)) (by positivity) subset_rfl
      have h4 := h.le (measurableSet_Icc (a := (1 - ε) * Y - 3 * T) (b := Y)) (by linarith)
        subset_rfl
      have h5 := mul_le_mul_of_nonneg_left ((measureReal_mono h2 (measure_ne_top ν _)).trans
        (measureReal_union_le _ _)) n.cast_nonneg
      linarith
    linarith
  refine (measureReal_mono (h₂ := measure_ne_top _ _) (fun Z hZ => ?_)).trans
    ((measureReal_union_le _ _).trans (add_le_add hS hB))
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_le] at hno hZ
  obtain ⟨h1, h2⟩ := hno
  have hcov : pts Y Z ∩ loose (pts Y Z) ε Y B M T K μ₀ ⊆
      (pts Y Z ∩ border ε Y T) ∪ ⋃ j ∈ {j ∈ J | Z ∈ E j}, pts Y Z ∩ Ico ((j + 1) * T : ℝ)
        ((j + 2) * T) := by
    rintro ξ ⟨h3, h4⟩
    rcases loose_cases hT1 h3.2.1 hεY.le h4 with h5 | ⟨j, h5, h6, h7, h8⟩
    · exact Or.inl ⟨h3, h5⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hJ j h5 h6,
        subset_toMeasurable _ (Bad j) h8⟩, h3, h7⟩)
  have hfin : (pts Y Z).Finite := (finite_range Z).inter_of_left _
  have h3 : num (pts Y Z) (loose (pts Y Z) ε Y B M T K μ₀) ≤
      tally Z (border ε Y T ∩ Ioo 0 Y) + ∑ j ∈ J with Z ∈ E j, tally Z (I j) := by
    refine (ncard_le_ncard hcov ((hfin.inter_of_left _).union
      (Finset.finite_toSet _ |>.biUnion fun j _ => hfin.inter_of_left _))).trans ?_
    refine (ncard_union_le _ _).trans (add_le_add (num_le Y Z _) ?_)
    refine (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun j _ => num_le Y Z _)
  have h4 : ((∑ j ∈ J with Z ∈ E j, tally Z (I j) : ℕ) : ℝ) = S Z := by
    simp only [S, Finset.sum_filter, indicator_apply]
    push_cast; rfl
  have h5 := (Nat.cast_le (α := ℝ)).2 h3
  rw [Nat.cast_add, h4] at h5
  linarith

end TameBins.Sparse.Prob
