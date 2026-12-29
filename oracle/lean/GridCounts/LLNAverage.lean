module
public import GridCounts.LLNPacking
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # A law of large numbers for separated windows

For oracle/notes/ratio-one-general.md, §5, Step 4.
Use marginal second moments for nearby pairs, and a bound on the mixed
moment for distant pairs. The variables may already have a random centre.
-/

open MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype ι] [Nonempty ι] {x : ι → ℝ} {Z U : ι → Ω → ℝ} {ζ d c η B e t p : ℝ}

/-- Bound the second moment before applying Markov's inequality.
Only the distant pairs need a decorrelation estimate. -/
theorem lln_average_sq (he : 0 ≤ e)
    (hnear : ∀ i, ((Finset.univ.filter fun j => |x i - x j| < ζ).card : ℝ) ≤
      Fintype.card ι * p)
    (hm : ∀ i, Measurable (Z i))
    (hi : ∀ i, Integrable (fun ω => Z i ω ^ 2) P)
    (hb : ∀ i, ∫ ω, Z i ω ^ 2 ∂P ≤ B)
    (hfar : ∀ i j, ζ ≤ |x i - x j| → |∫ ω, Z i ω * Z j ω ∂P| ≤ e) :
    Integrable (fun ω => ((∑ i, Z i ω) / Fintype.card ι) ^ 2) P ∧
      (∫ ω, ((∑ i, Z i ω) / Fintype.card ι) ^ 2 ∂P) ≤ B * p + e := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hL (i) := (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr (hi i)
  have hprod (i j) : Integrable (fun ω => Z i ω * Z j ω) P :=
    (hL i).integrable_mul (hL j)
  have hcross (i j) : (∫ ω, Z i ω * Z j ω ∂P) ≤ B := by
    refine (integral_mono (hprod i j) (((hi i).add (hi j)).div_const 2) ?_).trans ?_
    · intro ω
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (Z i ω - Z j ω)]
    · simp only [integral_div, Pi.add_apply, integral_add (hi i) (hi j)]
      linarith [hb i, hb j]
  have hrow (i) : (∑ j, ∫ ω, Z i ω * Z j ω ∂P) ≤ n * (B * p + e) := by
    have hB : 0 ≤ B := (integral_nonneg fun ω => sq_nonneg (Z i ω)).trans (hb i)
    calc
      _ ≤ ∑ j, ((if |x i - x j| < ζ then B else 0) + e) := by
        apply Finset.sum_le_sum
        intro j _
        split
        · exact (hcross i j).trans (le_add_of_nonneg_right he)
        · rename_i h
          rw [zero_add]
          exact (le_abs_self _).trans (hfar i j (le_of_not_gt h))
      _ ≤ n * (B * p + e) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ]
        unfold n
        linarith only [mul_le_mul_of_nonneg_right (hnear i) hB]
  have hexp : (fun ω => ((∑ i, Z i ω) / Fintype.card ι) ^ 2) =
      fun ω => (∑ i, ∑ j, Z i ω * Z j ω) / n ^ 2 := by
    funext ω
    rw [div_pow, pow_two (∑ i, Z i ω), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rfl
  have hsum (i) : Integrable (fun ω => ∑ j, Z i ω * Z j ω) P :=
    integrable_finsetSum _ (fun j _ => hprod i j)
  rw [hexp]
  refine ⟨(integrable_finsetSum _ fun i _ => hsum i).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => hsum i), div_le_iff₀ (sq_pos_of_pos hn)]
  calc
    _ ≤ ∑ _i : ι, n * (B * p + e) := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_finsetSum _ (fun j _ => hprod i j)]
      exact hrow i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold n; ring

variable [IsProbabilityMeasure P]

/-- A common bound on the fraction of nearby centres in each row suffices. -/
theorem lln_average (hη : 0 < η) (he : 0 ≤ e)
    (hnear : ∀ i, ((Finset.univ.filter fun j => |x i - x j| < ζ).card : ℝ) ≤
      Fintype.card ι * p)
    (hm : ∀ i, Measurable (Z i))
    (hi : ∀ i, Integrable (fun ω => Z i ω ^ 2) P)
    (hb : ∀ i, ∫ ω, Z i ω ^ 2 ∂P ≤ B)
    (hfar : ∀ i j, ζ ≤ |x i - x j| → |∫ ω, Z i ω * Z j ω ∂P| ≤ e) :
    P.real {ω | η < |(∑ i, Z i ω) / Fintype.card ι|} ≤ (B * p + e) / η ^ 2 := by
  obtain ⟨hint, hs⟩ := lln_average_sq he hnear hm hi hb hfar
  rw [le_div_iff₀ (sq_pos_of_pos hη), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg η))
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hint _).trans hs)
  intro ω hω
  exact sq_le_sq.mpr ((abs_of_pos hη).le.trans (le_of_lt hω))

/-- The finite bound at positive spacing, including the diagonal. -/
theorem lln_average_packed (hη : 0 < η) (he : 0 ≤ e)
    (hζ : 0 < ζ) (hd : 0 < d) (hc : 0 < c) (hlen : c ≤ Fintype.card ι * d)
    (hsep : ∀ i j, i ≠ j → d ≤ |x i - x j|)
    (hm : ∀ i, Measurable (Z i))
    (hi : ∀ i, Integrable (fun ω => Z i ω ^ 2) P)
    (hb : ∀ i, ∫ ω, Z i ω ^ 2 ∂P ≤ B)
    (hfar : ∀ i j, ζ ≤ |x i - x j| → |∫ ω, Z i ω * Z j ω ∂P| ≤ e) :
    P.real {ω | η < |(∑ i, Z i ω) / Fintype.card ι|} ≤
      (B * ((2 * ζ + d) / c) + e) / η ^ 2 :=
  lln_average hη he (lln_near_share hζ hd hc hlen hsep) hm hi hb hfar

end OracleCount.GridCone
