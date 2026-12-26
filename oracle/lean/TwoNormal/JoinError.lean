module

public import TwoNormal.JoinFlat
import Mathlib.Tactic

/-!
# The mean square of the error in the assembly

The error for one sample is the error outside of the flat intervals, plus a small constant, plus, on
an event of small probability, the whole number of bins in the flat intervals. For the last term a
higher moment is needed: `Y² ≤ a²` or `Y² ≤ Y³/a` (`cut_three`), and `Z² ≤ a²` or `Z² ≤ Z⁴/a²`
(`cut_four`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open TameBins.FlatPiece (smp num ups lam Restricts)
open OracleCount (iidLaw)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω}

theorem cut_three {Y : Ω → ℝ} (hY : MemLp Y 3 P) (h0 : ∀ o, 0 ≤ Y o) {a : ℝ}
    (ha : 0 < a) : ∫ o in S, Y o ^ 2 ∂P ≤ a ^ 2 * P.real S + (∫ o, Y o ^ 3 ∂P) / a := by
  have i3 : Integrable (fun o => Y o ^ 3) P := by
    have := hY.integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun o => ?_)
    simp [abs_of_nonneg (h0 o)]
  have i2 : Integrable (fun o => Y o ^ 2) P := (hY.mono_exponent (by norm_num)).integrable_sq
  have h1 : ∫ o in S, Y o ^ 2 ∂P ≤ ∫ o in S, (a ^ 2 + Y o ^ 3 / a) ∂P := by
    refine integral_mono i2.integrableOn ((integrable_const _).add (i3.div_const a)).integrableOn
      fun o => ?_
    have := h0 o
    rcases le_total (Y o) a with h | h
    · have : 0 ≤ Y o ^ 3 / a := by positivity
      simp only; nlinarith
    · have : Y o ^ 2 ≤ Y o ^ 3 / a := by rw [le_div_iff₀ ha]; nlinarith [sq_nonneg (Y o)]
      simp only; nlinarith [sq_nonneg a]
  refine h1.trans ?_
  rw [integral_add (integrable_const _).integrableOn (i3.div_const a).integrableOn, setIntegral_const,
    smul_eq_mul, mul_comm, ← integral_div]
  exact add_le_add le_rfl (setIntegral_le_integral (i3.div_const a) (ae_of_all _ fun o => by
    have := h0 o; simp only [Pi.zero_apply]; positivity))

theorem cut_four {Z : Ω → ℝ} (hZ : MemLp Z 4 P) {a : ℝ} (ha : 0 < a) :
    ∫ o in S, Z o ^ 2 ∂P ≤ a ^ 2 * P.real S + (∫ o, Z o ^ 4 ∂P) / a ^ 2 := by
  have i4 : Integrable (fun o => Z o ^ 4) P := by
    have := hZ.integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun o => ?_)
    simp only [Real.norm_eq_abs]
    exact Even.pow_abs (by decide) _
  have i2 : Integrable (fun o => Z o ^ 2) P := (hZ.mono_exponent (by norm_num)).integrable_sq
  have h1 : ∫ o in S, Z o ^ 2 ∂P ≤ ∫ o in S, (a ^ 2 + Z o ^ 4 / a ^ 2) ∂P := by
    refine integral_mono i2.integrableOn
      ((integrable_const _).add (i4.div_const (a ^ 2))).integrableOn fun o => ?_
    have h2 : Z o ^ 2 - a ^ 2 ≤ Z o ^ 4 / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Z o ^ 2 - a ^ 2), sq_nonneg (Z o * a)]
    simp only; linarith
  refine h1.trans ?_
  rw [integral_add (integrable_const _).integrableOn (i4.div_const _).integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm, ← integral_div]
  exact add_le_add le_rfl (setIntegral_le_integral (i4.div_const _) (ae_of_all _ fun o => by
    simp only [Pi.zero_apply]; positivity))

/-- **The error and its mean square.** -/
theorem error_sq (hS : MeasurableSet S) {K : ℕ} {E Y : Ω → ℝ} {Z : Fin K → Ω → ℝ} (hE : MemLp E 2 P)
    (hY : MemLp Y 3 P) (h0 : ∀ o, 0 ≤ Y o) (hZ : ∀ k, MemLp (Z k) 4 P) {a u v : ℝ} (ha : 0 < a)
    (hu : ∫ o, Y o ^ 3 ∂P ≤ u) (hv : ∀ k, ∫ o, Z k o ^ 4 ∂P ≤ v) (c : ℝ) :
    MemLp (fun o => E o + c + S.indicator (fun o => K * Y o + ∑ k, Z k o) o) 2 P ∧
    ∫ o, (E o + c + S.indicator (fun o => K * Y o + ∑ k, Z k o) o) ^ 2 ∂P ≤
      3 * ∫ o, E o ^ 2 ∂P + 3 * c ^ 2 +
        6 * K ^ 2 * (2 * a ^ 2 * P.real S + u / a + v / a ^ 2) := by
  have y2 : MemLp Y 2 P := hY.mono_exponent (by norm_num)
  have z2 k : MemLp (Z k) 2 P := (hZ k).mono_exponent (by norm_num)
  have s2 : MemLp (fun o => ∑ k, Z k o) 2 P := memLp_finsetSum _ fun k _ => z2 k
  have w2 : MemLp (fun o => K * Y o + ∑ k, Z k o) 2 P := (y2.const_mul _).add s2
  have m2 := (hE.add (memLp_const c)).add (w2.indicator hS.nullMeasurableSet)
  refine ⟨m2, ?_⟩
  have i1 := hE.integrable_sq
  have iy := y2.integrable_sq
  have iz k := (z2 k).integrable_sq
  have is : Integrable (fun o => ∑ k, Z k o ^ 2) P := integrable_finsetSum _ fun k _ => iz k
  have iB : Integrable (S.indicator fun o => 2 * K ^ 2 * Y o ^ 2 + 2 * K * ∑ k, Z k o ^ 2) P :=
    ((iy.const_mul _).add (is.const_mul _)).indicator hS
  have h1 : ∫ o, (E o + c + S.indicator (fun o => K * Y o + ∑ k, Z k o) o) ^ 2 ∂P ≤
      ∫ o, (3 * E o ^ 2 + 3 * c ^ 2 + 3 * S.indicator (fun o => 2 * K ^ 2 * Y o ^ 2 +
        2 * K * ∑ k, Z k o ^ 2) o) ∂P := by
    refine integral_mono m2.integrable_sq (((i1.const_mul 3).add (integrable_const _)).add
      (iB.const_mul 3)) fun o => ?_
    have h2 : S.indicator (fun o => K * Y o + ∑ k, Z k o) o ^ 2 ≤
        S.indicator (fun o => 2 * K ^ 2 * Y o ^ 2 + 2 * K * ∑ k, Z k o ^ 2) o := by
      by_cases ho : o ∈ S
      · simp only [indicator_of_mem ho]
        have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => Z k o)
        rw [Finset.card_univ, Fintype.card_fin] at h3
        nlinarith [sq_nonneg (K * Y o - ∑ k, Z k o)]
      · simp [indicator_of_notMem ho]
    simp only
    nlinarith [sq_nonneg (E o - c), sq_nonneg (E o - S.indicator (fun o => K * Y o + ∑ k, Z k o) o),
      sq_nonneg (c - S.indicator (fun o => K * Y o + ∑ k, Z k o) o)]
  refine h1.trans ?_
  have i3 : Integrable (fun o => 3 * E o ^ 2 + 3 * c ^ 2) P :=
    (i1.const_mul 3).add (integrable_const _)
  rw [integral_add i3 (iB.const_mul 3), integral_add (i1.const_mul 3) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator hS,
    integral_add (iy.const_mul _).integrableOn (is.const_mul _).integrableOn, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun k _ => (iz k).integrableOn]
  have h4 := cut_three (S := S) hY h0 ha
  have h5 : ∑ k, ∫ o in S, Z k o ^ 2 ∂P ≤ K * (a ^ 2 * P.real S + v / a ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ (a ^ 2 * P.real S + v / a ^ 2) fun k _ =>
      (cut_four (hZ k) ha).trans ?_).trans
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    gcongr; exact hv k
  have h6 : (∫ o, Y o ^ 3 ∂P) / a ≤ u / a := by gcongr
  have h7 : (K : ℝ) ^ 2 * ∫ o in S, Y o ^ 2 ∂P ≤ K ^ 2 * (a ^ 2 * P.real S + u / a) := by
    gcongr; linarith
  have h8 : (K : ℝ) * ∑ k, ∫ o in S, Z k o ^ 2 ∂P ≤ K * (K * (a ^ 2 * P.real S + v / a ^ 2)) := by
    gcongr
  simp only [integral_const, probReal_univ, one_smul]
  nlinarith

/-! ## The fourth moment of `pinNo` for the sample from the density with bumps -/

theorem pinNo_le (n : ℕ) (p : ℝ) {m : ℕ} (Y : Fin m → ℝ) : pinNo n p Y ≤ 2 * m := by
  unfold pinNo sides
  split_ifs <;> linarith [FlatPiece.ups_le (lam Y 0 (1 / 2 - reach n p)) Y (Ioc 0 (1 / 2 - reach n p)),
    FlatPiece.ups_le (lam Y (1 / 2 + reach n p) 1) Y (Ioc (1 / 2 + reach n p) 1),
    FlatPiece.ups_le (lam Y 0 1) Y (Ioc 0 (1 / 2 - reach n p)),
    FlatPiece.ups_le (lam Y 0 1) Y (Ioc (1 / 2 + reach n p) 1)]

/-- The fourth moment of `pinNo` in one flat interval. -/
theorem pin_fourth {n : ℕ} {μ κ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    {a b p C : ℝ} (hR : Restricts n μ κ (Ico a b) a (b - a))
    (hm : ∀ m, Measurable (pinNo n p : (Fin m → ℝ) → ℕ))
    (h4 : ∀ m : ℕ, ∫ Y, (pinNo n p Y : ℝ) ^ 4 ∂iidLaw κ m ≤ C * m ^ 2) :
    MemLp (fun X => (pinNo n p (smp a b X) : ℝ)) 4 (iidLaw μ n) ∧
      ∫ X, (pinNo n p (smp a b X) : ℝ) ^ 4 ∂iidLaw μ n ≤ |C| * n ^ 2 := by
  have hcast : Measurable fun k : ℕ => (k : ℝ) := measurable_of_countable _
  have hle (X : Fin n → ℝ) : (pinNo n p (smp a b X) : ℝ) ≤ 2 * n := by
    have h1 := pinNo_le n p (smp a b X)
    have h2 : num a b X ≤ n := FlatPiece.num_le a b X
    have h3 : pinNo n p (smp a b X) ≤ 2 * n := h1.trans (Nat.mul_le_mul_left 2 h2)
    exact_mod_cast h3
  have hM : Measurable fun X : Fin n → ℝ => pinNo n p (smp a b X) :=
    FlatPiece.meas_inside (F := fun A X => pinNo n p (OracleCount.sub a (b - a) A X))
      measurableSet_Ico fun _ => (hm _).comp (OracleCount.sub_meas _ _ _)
  refine ⟨MemLp.of_bound (hcast.comp hM).aestronglyMeasurable (2 * n) (ae_of_all _ fun X => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]; exact hle X
  let V (k : ℕ) (Y : Fin k → ℝ) : ℝ := if k ≤ n then (pinNo n p Y : ℝ) ^ 4 else 0
  have hV k : Integrable (V k) (iidLaw κ k) := by
    by_cases hk : k ≤ n
    · simp only [V, hk, ite_true]
      refine Integrable.of_bound (((hcast.comp (hm k)).pow_const 4).aestronglyMeasurable)
        ((2 * k : ℝ) ^ 4) (ae_of_all _ fun Y => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have := pinNo_le n p Y
      gcongr; exact_mod_cast this
    · simp only [V, hk, ite_false]; exact integrable_zero _ _ _
  have hb k : ∫ y, V k y ∂iidLaw κ k ≤ |C| * n ^ 2 := by
    by_cases hk : k ≤ n
    · simp only [V, hk, ite_true]
      refine (h4 k).trans ?_
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      gcongr; exact le_abs_self C
    · simp only [V, hk, ite_false, integral_zero]; positivity
  refine le_trans (le_of_eq ?_) (FlatPiece.split_integral measurableSet_Ico hR hV hb).2
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  exact (ite_eq_left (FlatPiece.num_le a b X : num a b X ≤ n)).symm

end TwoNormal
