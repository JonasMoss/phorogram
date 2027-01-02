module
public import GridCounts.VisitCountMomentTail
import Mathlib.Tactic

/-! # From a visited-cell second moment to a count second moment

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The variable V
bounds the total visits on the chosen scales and Y is the knot count.
Both can be suprema over all eligible fits for the same data. The
additional logarithmic term accounts for the factor polynomial in N.
-/

open MeasureTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem moment_comparison {y v l w : ℝ} (hy : 0 ≤ y)
    (h : y ≤ 5*v+2*l+w) : y^2 ≤ 100*(v^2+l^2+w^2) := by
  refine (pow_le_pow_left₀ hy h 2).trans ?_
  linarith only [sq_nonneg (5*v-2*l),sq_nonneg (5*v-w),sq_nonneg (2*l-w),
    sq_nonneg v,sq_nonneg l,sq_nonneg w]

theorem visit_count_moment {C : ℝ} (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {N H : ℝ} {Y V : Ω → ℝ},
      1 ≤ N → Measurable Y → (∀ x, 0 ≤ Y x) → Measurable V → (∀ x, 0 ≤ V x) →
      Integrable (fun x => V x ^ 2) μ → (∫ x, V x ^ 2 ∂μ) ≤ H →
      (∀ s d : ℕ, μ.real {x | Y x > (d:ℝ)+1 ∧ V x ≤ s} ≤
        C*N^2*(√N*exp (log 16 * ((2*s:ℕ):ℝ)-2*d))) →
      Integrable (fun x => Y x ^ 2) μ ∧
        (∫ x, Y x ^ 2 ∂μ) ≤ A*(1+H+(log N)^2) := by
  let B := max 0 (Tube.momentBound (2*C) 8 2)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨100*(1+B),by positivity,?_⟩
  intro Ω _ μ _ N H Y V hN hmY hY hmV hV hi hH ht
  let bad (k : ℕ) := {x | Y x > 5*V x+2*log N+8+k}
  have hm (k : ℕ) : MeasurableSet (bad k) := by
    unfold bad
    exact measurableSet_lt (by fun_prop) hmY
  have hp (k : ℕ) : μ.real (bad k) ≤ 2*C * exp (-((k:ℝ)+1)) :=
    visit_count_remainder (zero_le_one.trans hC) hN hV ht k
  let W := Tube.envelope bad 8
  obtain ⟨hWi,hWb⟩ := Tube.envelope_moment bad
    (by positivity : 0 ≤ 2*C) (by norm_num : (0:ℝ) ≤ 8) hm hp 2
  have he : ∀ᵐ x ∂μ, Y x ^ 2 ≤ 100*(V x ^ 2+(log N)^2+W x ^ 2) := by
    filter_upwards [Tube.firstGood_success bad hp] with x hx
    let k := Tube.firstGood bad x
    have h₁ : Y x ≤ 5*V x+2*log N+8+k := le_of_not_gt hx
    have h₂ : (k:ℝ)+1 ≤ ((k:ℝ)+1)^12 :=
      le_self_pow₀ (by simp) (by decide)
    refine moment_comparison (hY x) ?_
    change Y x ≤ 5*V x+2*log N+8*((k:ℝ)+1)^12
    linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) k]
  have hS : Integrable (fun x => V x ^ 2+(log N)^2) μ := hi.add (integrable_const _)
  have hT : Integrable (fun x => 100*(V x ^ 2+(log N)^2+W x ^ 2)) μ :=
    (hS.add hWi).const_mul _
  have hYi : Integrable (fun x => Y x ^ 2) μ :=
    hT.mono' (hmY.pow_const _).aestronglyMeasurable (by
      filter_upwards [he] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx)
  refine ⟨hYi,(integral_mono_ae hYi hT he).trans ?_⟩
  rw [integral_const_mul,integral_add hS hWi,integral_add hi (integrable_const _),
    integral_const,probReal_univ,one_smul]
  have hH₀ : 0 ≤ H := (integral_nonneg fun _ => sq_nonneg _).trans hH
  have hW : (∫ x, W x ^ 2 ∂μ) ≤ B := hWb.trans (le_max_right _ _)
  linarith only [hH,hW,mul_nonneg hB hH₀,mul_nonneg hB (sq_nonneg (log N))]

end OracleCount.GridCone
