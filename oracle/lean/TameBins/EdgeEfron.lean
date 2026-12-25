module

public import TameBins.EdgeInterface
public import CountClt.Glue
import Mathlib.Tactic

/-!
# Efron and Stein with cuts

`efronCuts`: draw the data of the cell `i` again. The parts `Φ 0 i` and `Φ (i+1) N` do not change. So
`Φ 0 N` changes as much as the sum of `Φ i (i+1)` and the two errors of the cuts at the ends of the
cell. Each of these three has the same law before and after.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge
open OracleCount (Batch poissonSample)
open OracleCount.CLT

variable {y : ℕ → ℝ} {N : ℕ}

/-! ### Rows of cells -/

theorem row_mono (hy : ∀ j < N, y j < y (j + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    y a ≤ y b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (hy b hb).le

theorem row_cell {x : ℝ} (h0 : y 0 ≤ x) : ∀ M, x < y M → ∃ j < M, x ∈ Ico (y j) (y (j + 1))
  | 0, h => absurd h0 (not_le.2 h)
  | M + 1, h => by
    rcases lt_or_ge x (y M) with h1 | h1
    · obtain ⟨j, h2, h3⟩ := row_cell h0 M h1
      exact ⟨j, by omega, h3⟩
    · exact ⟨M, by omega, h1, h⟩

theorem cells_disjoint (hy : ∀ j < N, y j < y (j + 1)) :
    Pairwise fun i j : Fin N => Disjoint (Ico (y i) (y (i + 1))) (Ico (y j) (y (j + 1))) := by
  have key (i j : Fin N) (h : i < j) : Disjoint (Ico (y i) (y (i + 1))) (Ico (y j) (y (j + 1))) :=
    disjoint_left.2 fun x h1 h2 => absurd (h1.2.trans_le
      (row_mono hy (Nat.succ_le_of_lt h) j.2.le)) (not_lt.2 h2.1)
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  exacts [key i j h, (key j i h).symm]

/-! ### The inequality -/

theorem six_squares (a a' b b' c c' : ℝ) : 1 / 2 * (a + b + c - (a' + b' + c')) ^ 2 ≤
    3 * (a ^ 2 + a' ^ 2 + (b ^ 2 + b' ^ 2) + (c ^ 2 + c' ^ 2)) := by
  nlinarith [sq_nonneg (a + a'), sq_nonneg (b + b'), sq_nonneg (c + c'),
    sq_nonneg (a - a' - (b - b')), sq_nonneg (a - a' - (c - c')), sq_nonneg (b - b' - (c - c'))]

/-- **Efron and Stein with cuts.** -/
theorem efronCuts : EfronCuts := by
  classical
  intro μ _ n N y Φ hy h0 hΦ
  set P := poissonSample μ n
  let A (i : Fin N) : Set ℝ := Ico (y i) (y (i + 1))
  have hA (i) : MeasurableSet (A i) := measurableSet_Ico
  have hd : Pairwise fun i j => Disjoint (A i) (A j) := cells_disjoint hy
  have hsub {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : Ico (y i) (y j) ⊆ ⋃ i, A i := fun x hx => by
    obtain ⟨k, h1, h2⟩ := row_cell ((row_mono hy (Nat.zero_le i) (hij.trans hj)).trans hx.1) N
      (hx.2.trans_le (row_mono hy hj le_rfl))
    exact mem_iUnion.2 ⟨⟨k, h1⟩, h2⟩
  have mΦ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : Measurable[countField (⋃ i, A i)] (Φ i j) :=
    (hΦ i j hij hj).1.mono (countField_mono (hsub hij hj)) le_rfl
  refine (efron_stein_blocks μ n hA hd (mΦ (Nat.zero_le N) le_rfl)
    (hΦ 0 N (Nat.zero_le N) le_rfl).2).trans ?_
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => 6 * (Var[Φ i (i + 1); P] +
        ∫ w, (Φ 0 N w - Φ 0 i w - Φ i N w) ^ 2 ∂P +
        ∫ w, (Φ i N w - Φ i (i + 1) w - Φ (i + 1) N w) ^ 2 ∂P))]
  refine Finset.sum_le_sum fun i _ => ?_
  let R := Measure.pi fun _ : Fin N => P
  -- both configurations have the law of the data
  have hs : MeasurePreserving (fun p : (Fin N → Batch) × (Fin N → Batch) =>
      Function.update p.1 i (p.2 i)) (R.prod R) R := by
    have := (measurePreserving_fst (μ := R) (ν := R)).comp (swapOn_preserving (fun _ => P) {i})
    convert this using 1
    ext1 p; funext j
    by_cases hj : j = i
    · subst hj; simp [swapOn]
    · simp [swapOn, hj]
  have key {g : (Fin N → Batch) × (Fin N → Batch) → Fin N → Batch}
      (hg : MeasurePreserving g (R.prod R) R) {Z : Batch → ℝ}
      (hZ : Measurable[countField (⋃ i, A i)] Z) (h2 : MemLp Z 2 P) :
      Integrable (fun p => Z (glue A (g p)) ^ 2) (R.prod R) ∧
        ∫ p, Z (glue A (g p)) ^ 2 ∂R.prod R = ∫ w, Z w ^ 2 ∂P := by
    have hm : Measurable (Z ∘ glue A) :=
      @Measurable.comp _ _ _ _ (countField _) _ _ _ hZ (measurable_glue hA _)
    have hm' : Measurable Z := hZ.mono (countField_le _) le_rfl
    have hid : IdentDistrib (fun p => Z (glue A (g p)) ^ 2) (fun w => Z w ^ 2) (R.prod R) P := by
      refine IdentDistrib.comp (f := fun p => Z (glue A (g p))) (g := Z)
        ⟨(hm.comp hg.measurable).aemeasurable, hm'.aemeasurable, ?_⟩ (measurable_id.pow_const 2)
      rw [← glue_map μ n hA hd hZ]
      change _ = Measure.map (Z ∘ glue A) R
      conv_rhs => rw [← hg.map_eq, Measure.map_map hm hg.measurable]
      rfl
    exact ⟨hid.integrable_iff.2 h2.integrable_sq, hid.integral_eq⟩
  have hf := measurePreserving_fst (μ := R) (ν := R)
  let S (Z : Batch → ℝ) (p : (Fin N → Batch) × (Fin N → Batch)) : ℝ :=
    Z (glue A p.1) ^ 2 + Z (glue A (Function.update p.1 i (p.2 i))) ^ 2
  have two {Z : Batch → ℝ} (hZ : Measurable[countField (⋃ i, A i)] Z) (h2 : MemLp Z 2 P) :
      Integrable (S Z) (R.prod R) ∧ ∫ p, S Z p ∂R.prod R = 2 * ∫ w, Z w ^ 2 ∂P := by
    refine ⟨(key hf hZ h2).1.add (key hs hZ h2).1, ?_⟩
    simp only [S]
    rw [integral_add (key hf hZ h2).1 (key hs hZ h2).1, (key hf hZ h2).2, (key hs hZ h2).2, two_mul]
  have hi := i.2
  have b1 : (i : ℕ) ≤ N := hi.le
  have b2 : (i : ℕ) + 1 ≤ N := hi
  have L {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) := (hΦ j k hjk hk).2
  -- the three parts
  set m := ∫ w, Φ i (i + 1) w ∂P with hm
  let Z₁ (w : Batch) := Φ i (i + 1) w - m
  let Z₂ (w : Batch) := Φ 0 N w - Φ 0 i w - Φ i N w
  let Z₃ (w : Batch) := Φ i N w - Φ i (i + 1) w - Φ (i + 1) N w
  have k1 := two (Z := Z₁) ((mΦ (Nat.le_succ i) b2).sub_const m)
    ((L (Nat.le_succ i) b2).sub (memLp_const m))
  have k2 := two (Z := Z₂)
    (((mΦ (Nat.zero_le N) le_rfl).sub (mΦ (Nat.zero_le i) b1)).sub (mΦ b1 le_rfl))
    (((L (Nat.zero_le N) le_rfl).sub (L (Nat.zero_le i) b1)).sub (L b1 le_rfl))
  have k3 := two (Z := Z₃)
    (((mΦ b1 le_rfl).sub (mΦ (Nat.le_succ i) b2)).sub (mΦ b2 le_rfl))
    (((L b1 le_rfl).sub (L (Nat.le_succ i) b2)).sub (L b2 le_rfl))
  have hv : Var[Φ i (i + 1); P] = ∫ w, Z₁ w ^ 2 ∂P :=
    variance_eq_integral ((mΦ (Nat.le_succ i) b2).mono (countField_le _) le_rfl).aemeasurable
  -- the outer parts do not change
  have e1 (p : (Fin N → Batch) × (Fin N → Batch)) :
      Φ 0 i (glue A (Function.update p.1 i (p.2 i))) = Φ 0 i (glue A p.1) :=
    glue_update_congr (hΦ 0 i (Nat.zero_le i) b1).1 _ _ _ (disjoint_left.2 fun x h1 h2 =>
      absurd h1.2 (not_lt.2 h2.1))
  have e2 (p : (Fin N → Batch) × (Fin N → Batch)) :
      Φ (i + 1) N (glue A (Function.update p.1 i (p.2 i))) = Φ (i + 1) N (glue A p.1) :=
    glue_update_congr (hΦ (i + 1) N b2 le_rfl).1 _ _ _ (disjoint_left.2 fun x h1 h2 =>
      absurd h2.2 (not_lt.2 h1.1))
  rw [← integral_const_mul]
  have I12 : Integrable (fun p => S Z₁ p + S Z₂ p) (R.prod R) := k1.1.add k2.1
  have I : Integrable (fun p => S Z₁ p + S Z₂ p + S Z₃ p) (R.prod R) := I12.add k3.1
  refine (integral_mono_of_nonneg (.of_forall fun p => by positivity)
    (I.const_mul 3) (.of_forall fun p => ?_)).trans (le_of_eq ?_)
  · refine le_trans (le_of_eq ?_) (six_squares (Z₁ (glue A p.1))
      (Z₁ (glue A (Function.update p.1 i (p.2 i)))) (Z₂ (glue A p.1))
      (Z₂ (glue A (Function.update p.1 i (p.2 i)))) (Z₃ (glue A p.1))
      (Z₃ (glue A (Function.update p.1 i (p.2 i)))))
    have := e1 p
    have := e2 p
    simp only [Z₁, Z₂, Z₃]
    congr 2
    linarith
  · rw [integral_const_mul, integral_add I12 k3.1, integral_add k1.1 k2.1, k1.2, k2.2, k3.2, hv]
    ring

end TameBins.Edge
