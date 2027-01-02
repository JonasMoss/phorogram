module

public import TwoNormal.LawSplit
public import TwoNormal.LawFactor
public import CantorBins.StairClt
import Mathlib.Tactic

/-!
# The sum over the flat intervals

`Row`: a sample, disjoint intervals, and a statistic `T k` of the sample in each interval that is
`Nearly` centred. `U` is a statistic of the data outside. Given these data the terms have nearly the
mean 0, so all mixed moments are small (`Row.cross`), and the variance of the sum is the sum of the
variances (`Row.sum_sq`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Law
open TameBins
open TameBins.FlatPiece (num smp Outside Restricts)
open OracleCount (iidLaw)

variable {n K : ℕ} {μ : Measure ℝ} {κ : Fin K → Measure ℝ} {a b p : Fin K → ℝ}
  {T : Fin K → ∀ m : ℕ, (Fin m → ℝ) → ℝ} {s B C A e : ℝ}

/-- A sample, intervals, and a statistic for each interval. -/
structure Row (n : ℕ) (μ : Measure ℝ) (κ : Fin K → Measure ℝ) (a b p : Fin K → ℝ)
    (T : Fin K → ∀ m : ℕ, (Fin m → ℝ) → ℝ) (s B C A e : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  probs : ∀ k, IsProbabilityMeasure (κ k)
  lt : ∀ k, a k < b k
  disj : Pairwise fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))
  restr : ∀ k, Restricts n μ (κ k) (Ico (a k) (b k)) (a k) (b k - a k)
  near : ∀ k, Nearly n (κ k) (T k) (p k) s B C A e
  far : ∀ k, (iidLaw μ n).real {X | ¬ |(num (a k) (b k) X : ℝ) - n * p k| ≤ A * √n} ≤ e
  p_pos : ∀ k, 0 < p k
  p_le : ∀ k, p k ≤ 1
  s_pos : 0 < s
  B_nonneg : 0 ≤ B
  C_nonneg : 0 ≤ C
  e_pos : 0 < e

namespace Row

/-- The statistic of the interval `k`, for the whole sample. -/
def st (T : Fin K → ∀ m : ℕ, (Fin m → ℝ) → ℝ) (a b : Fin K → ℝ) (k : Fin K) (X : Fin n → ℝ) : ℝ :=
  T k _ (smp (a k) (b k) X)

/-- The bound for the conditional means, in the mean square. -/
def rad (B e : ℝ) : ℝ := √(e ^ 2 + B * e)

theorem rad_sq (H : Row n μ κ a b p T s B C A e) : rad B e ^ 2 = e ^ 2 + B * e :=
  Real.sq_sqrt (by have := H.B_nonneg; have := H.e_pos; positivity)

theorem rad_pos (H : Row n μ κ a b p T s B C A e) : 0 < rad B e :=
  Real.sqrt_pos.2 (by have := H.B_nonneg; have := H.e_pos; positivity)

theorem bad_meas (k : Fin K) :
    MeasurableSet {X : Fin n → ℝ | ¬ |(num (a k) (b k) X : ℝ) - n * p k| ≤ A * √n} :=
  (FlatPiece.measurable_num (a k) (b k)) (MeasurableSet.of_discrete
    (s := {m : ℕ | ¬ |(m : ℝ) - n * p k| ≤ A * √n}))

theorem st_meas (H : Row n μ κ a b p T s B C A e) (k : Fin K) :
    Measurable (st (n := n) T a b k) := meas_smp (H.near k).meas

theorem st_memLp (H : Row n μ κ a b p T s B C A e) (k : Fin K) :
    MemLp (st T a b k) 2 (iidLaw μ n) := by
  have := H.prob
  obtain ⟨c, hc⟩ := (H.near k).bdd
  exact MemLp.of_bound (H.st_meas k).aestronglyMeasurable c
    (ae_of_all _ fun X => hc _ (FlatPiece.num_le _ _ X) _)

theorem st_outside (H : Row n μ κ a b p T s B C A e) {j k : Fin K} (h : j ≠ k) :
    Outside (Ico (a k) (b k)) fun X => (st (n := n) T a b j X : ℂ) :=
  outside_smp (H.disj h) fun m y => (T j m y : ℂ)

/-- A mean of a function of the number of observations: only the numbers near `n p` count. -/
theorem num_mean (H : Row n μ κ a b p T s B C A e) (k : Fin K) {D : ℕ → ℝ} {u v : ℝ} (hv : 0 ≤ v)
    (h1 : ∀ m, m ≤ n → |(m : ℝ) - n * p k| ≤ A * √n → |D m| ≤ u) (h2 : ∀ m, m ≤ n → |D m| ≤ u + v) :
    |∫ X, D (num (a k) (b k) X) ∂iidLaw μ n| ≤ u + v * e := by
  have := H.prob
  set F := {X : Fin n → ℝ | ¬ |(num (a k) (b k) X : ℝ) - n * p k| ≤ A * √n}
  have hF : MeasurableSet F := bad_meas k
  have i1 : Integrable (F.indicator fun _ => v) (iidLaw μ n) := (integrable_const v).indicator hF
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const u).add i1) (ae_of_all _ fun X => ?_)).trans
    ((integral_add (integrable_const u) i1).le.trans ?_)
  · rw [Real.norm_eq_abs]
    by_cases hX : X ∈ F
    · simpa only [Pi.add_apply, indicator_of_mem hX] using h2 _ (FlatPiece.num_le _ _ X)
    · simpa only [Pi.add_apply, indicator_of_notMem hX, add_zero] using
        h1 _ (FlatPiece.num_le _ _ X) (not_not.1 hX)
  · rw [integral_indicator_const _ hF]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (H.far k) hv
    linarith

/-- **Mixed moments are small.** `F` does not depend on the places of the observations in the
interval `k`. -/
theorem cross (H : Row n μ κ a b p T s B C A e) (k : Fin K) {F : (Fin n → ℝ) → ℝ}
    (hF : Measurable F) (h2 : MemLp F 2 (iidLaw μ n))
    (ho : Outside (Ico (a k) (b k)) fun X => (F X : ℂ)) {M : ℝ}
    (hM : ∫ X, F X ^ 2 ∂iidLaw μ n ≤ M) :
    |∫ X, F X * st T a b k X ∂iidLaw μ n| ≤ rad B e * (M + 1) / 2 := by
  have := H.prob
  have := H.probs k
  obtain ⟨c, hc⟩ := (H.near k).bdd
  have hr := H.rad_pos
  set r := rad B e
  let D (m : ℕ) : ℝ := ∫ y, T k m y ∂iidLaw (κ k) m
  have e1 : ∫ X, F X * st T a b k X ∂iidLaw μ n =
      ∫ X, F X * D (num (a k) (b k) X) ∂iidLaw μ n :=
    split_real (H.lt k) (H.restr k) hF ho (h2.integrable one_le_two) (H.near k).meas hc
  have hD (m : ℕ) (hm : m ≤ n) : D m ^ 2 ≤ B := by
    have h3 := (H.near k).memLp hm 2
    have h4 := variance_eq_sub h3
    have h5 := variance_nonneg (T k m) (iidLaw (κ k) m)
    have h6 := (H.near k).all m hm
    simp only [Pi.pow_apply] at h4
    simp only [D]; linarith
  have hD2 : ∫ X, D (num (a k) (b k) X) ^ 2 ∂iidLaw μ n ≤ r ^ 2 := by
    rw [H.rad_sq]
    refine (le_abs_self _).trans (H.num_mean k (D := fun m => D m ^ 2) H.B_nonneg
      (fun m hm hA => ?_) fun m hm => ?_)
    · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((H.near k).mean m hm hA) 2
    · rw [abs_of_nonneg (sq_nonneg _)]
      linarith [hD m hm, sq_nonneg e]
  have iD : Integrable (fun X => D (num (a k) (b k) X) ^ 2) (iidLaw μ n) :=
    Integrable.of_bound (meas_num fun m => D m ^ 2).aestronglyMeasurable B (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD _ (FlatPiece.num_le _ _ X))
  rw [e1, ← Real.norm_eq_abs]
  have i1 := h2.integrable_sq.const_mul (r / 2)
  have i2 := iD.div_const (2 * r)
  refine (norm_integral_le_of_norm_le (i1.add i2) (ae_of_all _ fun X => ?_)).trans
    ((integral_add i1 i2).le.trans ?_)
  · rw [Real.norm_eq_abs, Pi.add_apply]
    set x := F X
    set y := D (num (a k) (b k) X)
    have h3 : r / 2 * x ^ 2 + y ^ 2 / (2 * r) = ((r * x) ^ 2 + y ^ 2) / (2 * r) := by field_simp
    rw [h3, le_div_iff₀ (by positivity), abs_mul]
    have h4 : (r * x) ^ 2 + y ^ 2 = (r * |x|) ^ 2 + |y| ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
    rw [h4]; nlinarith [sq_nonneg (r * |x| - |y|)]
  · rw [integral_const_mul, integral_div]
    have h3 : (∫ X, D (num (a k) (b k) X) ^ 2 ∂iidLaw μ n) / (2 * r) ≤ r / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h4 : r / 2 * ∫ X, F X ^ 2 ∂iidLaw μ n ≤ r / 2 * M := by gcongr
    linarith

theorem mean_st (H : Row n μ κ a b p T s B C A e) (k : Fin K) :
    |∫ X, st T a b k X ∂iidLaw μ n| ≤ rad B e := by
  have := H.prob
  have := H.cross k (F := fun _ => 1) measurable_const (memLp_const _) (fun _ _ _ _ => rfl)
    (M := 1) (by simp)
  simp only [one_mul] at this
  linarith

/-- The second moment of one term. -/
theorem sq_st (H : Row n μ κ a b p T s B C A e) (k : Fin K) :
    ∫ X, st T a b k X ^ 2 ∂iidLaw μ n ≤ B ∧
      |∫ X, st T a b k X ^ 2 ∂iidLaw μ n - p k * s| ≤ e + (B + s) * e := by
  have := H.prob
  have := H.probs k
  obtain ⟨c, hc⟩ := (H.near k).bdd
  let D (m : ℕ) : ℝ := ∫ y, T k m y ^ 2 ∂iidLaw (κ k) m
  have e1 : ∫ X, st T a b k X ^ 2 ∂iidLaw μ n = ∫ X, D (num (a k) (b k) X) ∂iidLaw μ n := by
    have := split_real (F := fun _ => 1) (G := fun m y => T k m y ^ 2) (B := c ^ 2) (H.lt k)
      (H.restr k) measurable_const (fun _ _ _ _ => rfl) (integrable_const _)
      (fun m => ((H.near k).meas m).pow_const 2) fun m hm y => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc m hm y) 2
    simp only [one_mul] at this
    exact this
  have hD0 (m : ℕ) : 0 ≤ D m := integral_nonneg fun y => sq_nonneg _
  have hDB (m : ℕ) (hm : m ≤ n) : D m ≤ B := (H.near k).all m hm
  have iD : Integrable (fun X => D (num (a k) (b k) X)) (iidLaw μ n) :=
    Integrable.of_bound (meas_num D).aestronglyMeasurable B (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (hD0 _)]; exact hDB _ (FlatPiece.num_le _ _ X))
  rw [e1]
  constructor
  · refine (integral_mono iD (integrable_const B) fun X => hDB _ (FlatPiece.num_le _ _ X)).trans ?_
    simp
  · have h1 : ∫ X, (D (num (a k) (b k) X) - p k * s) ∂iidLaw μ n =
        ∫ X, D (num (a k) (b k) X) ∂iidLaw μ n - p k * s := by
      rw [integral_sub iD (integrable_const _)]; simp
    rw [← h1]
    have hB := H.B_nonneg
    have hs := H.s_pos
    have he := H.e_pos
    refine H.num_mean k (D := fun m => D m - p k * s) (by positivity)
      (fun m hm hA => (H.near k).second m hm hA) fun m hm => ?_
    have h2 : p k * s ≤ s := mul_le_of_le_one_left hs.le (H.p_le k)
    have h3 : 0 ≤ p k * s := mul_nonneg (H.p_pos k).le hs.le
    rw [abs_le]
    constructor <;> linarith [hD0 m, hDB m hm]

/-- **The variance of the sum.** -/
theorem sum_sq (H : Row n μ κ a b p T s B C A e) {U : (Fin n → ℝ) → ℝ} (hU : Measurable U)
    (hU2 : MemLp U 2 (iidLaw μ n)) (ho : ∀ k, Outside (Ico (a k) (b k)) fun X => (U X : ℂ))
    (h0 : ∫ X, U X ∂iidLaw μ n = 0) {M : ℝ} (hM : ∫ X, U X ^ 2 ∂iidLaw μ n ≤ M) :
    |∫ X, (U X + ∑ k, st T a b k X - ∑ k, ∫ Y, st T a b k Y ∂iidLaw μ n) ^ 2 ∂iidLaw μ n -
      (∫ X, U X ^ 2 ∂iidLaw μ n + ∑ k, p k * s)| ≤ K * (rad B e * (M + 1)) +
        K * (K * (rad B e * (B + 1) / 2) + (e + (B + s) * e)) + (K * rad B e) ^ 2 := by
  classical
  have := H.prob
  set P := iidLaw μ n
  set r := rad B e
  have hr : 0 < r := H.rad_pos
  have hB := H.B_nonneg
  have hs2 : MemLp (fun X => ∑ k, st T a b k X) 2 P := memLp_finsetSum _ fun k _ => H.st_memLp k
  have hW := hU2.add hs2
  have i1 (k) : Integrable (fun X => U X * st T a b k X) P := hU2.integrable_mul (H.st_memLp k)
  have i2 (j k) : Integrable (fun X => st T a b j X * st T a b k X) P :=
    (H.st_memLp j).integrable_mul (H.st_memLp k)
  have m1 : ∫ X, (U X + ∑ k, st T a b k X) ∂P = ∑ k, ∫ Y, st T a b k Y ∂P := by
    rw [integral_add (hU2.integrable one_le_two) (hs2.integrable one_le_two), h0, zero_add,
      integral_finsetSum _ fun k _ => (H.st_memLp k).integrable one_le_two]
  have m2 : ∫ X, (U X + ∑ k, st T a b k X) ^ 2 ∂P = ∫ X, U X ^ 2 ∂P +
      2 * ∑ k, ∫ X, U X * st T a b k X ∂P +
        ∑ j, ∑ k, ∫ X, st T a b j X * st T a b k X ∂P := by
    have e1 : (fun X => (U X + ∑ k, st T a b k X) ^ 2) = fun X => U X ^ 2 +
        2 * ∑ k, U X * st T a b k X + ∑ j, ∑ k, st T a b j X * st T a b k X := by
      funext X
      rw [← Finset.mul_sum, ← Finset.sum_mul_sum]; ring
    have j1 : Integrable (fun X => 2 * ∑ k, U X * st T a b k X) P :=
      (integrable_finsetSum _ fun k _ => i1 k).const_mul 2
    have j2 : Integrable (fun X => ∑ j, ∑ k, st T a b j X * st T a b k X) P :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i2 j k
    have j3 : Integrable (fun X => U X ^ 2 + 2 * ∑ k, U X * st T a b k X) P :=
      hU2.integrable_sq.add j1
    rw [e1, integral_add j3 j2, integral_add hU2.integrable_sq j1, integral_const_mul,
      integral_finsetSum _ fun k _ => i1 k,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i2 j k]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => i2 j k
  have hv := variance_eq_sub hW
  rw [variance_eq_integral hW.aestronglyMeasurable.aemeasurable] at hv
  simp only [Pi.add_apply, Pi.pow_apply] at hv
  rw [m1, m2] at hv
  rw [hv]
  -- the bounds
  have b1 : |∑ k, ∫ X, U X * st T a b k X ∂P| ≤ K * (r * (M + 1) / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      H.cross k hU hU2 (ho k) hM).trans (by simp [r]))
  have b2 : |∑ k, ∫ Y, st T a b k Y ∂P| ≤ K * r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      H.mean_st k).trans (by simp [r]))
  have b3 (j : Fin K) : |∑ k, ∫ X, st T a b j X * st T a b k X ∂P - p j * s| ≤
      K * (r * (B + 1) / 2) + (e + (B + s) * e) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have c1 : |∑ k ∈ Finset.univ.erase j, ∫ X, st T a b j X * st T a b k X ∂P| ≤
        K * (r * (B + 1) / 2) := by
      have hM' : 0 ≤ r * (B + 1) / 2 := by positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k hk =>
        H.cross k (H.st_meas j) (H.st_memLp j) (H.st_outside (Finset.ne_of_mem_erase hk).symm)
          (H.sq_st j).1).trans ?_)
      rw [nsmul_eq_mul]
      gcongr
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
    have c2 := (H.sq_st j).2
    simp only [← sq]
    rw [add_sub_right_comm]
    linarith [abs_add_le (∫ X, st T a b j X ^ 2 ∂P - p j * s)
      (∑ k ∈ Finset.univ.erase j, ∫ X, st T a b j X * st T a b k X ∂P)]
  have b4 : |∑ j, ∑ k, ∫ X, st T a b j X * st T a b k X ∂P - ∑ k, p k * s| ≤
      K * (K * (r * (B + 1) / 2) + (e + (B + s) * e)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      b3 k).trans (le_of_eq ?_))
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b5 : (∑ k, ∫ Y, st T a b k Y ∂P) ^ 2 ≤ (K * r) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have b6 := abs_le.1 b1
  have b7 := abs_le.1 b4
  have b8 := sq_nonneg (∑ k, ∫ Y, st T a b k Y ∂P)
  have b9 : (0 : ℝ) ≤ (K * r) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith [b6.1, b6.2, b7.1, b7.2]

end Row

end TwoNormal.Law
