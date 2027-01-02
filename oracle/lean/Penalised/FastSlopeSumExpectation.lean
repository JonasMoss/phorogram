module
public import Penalised.FastSlopeSumInsert
import Mathlib.Tactic

/-! Remove the global exceptional event in the insertion estimate using the all-sample polynomial envelope. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumExpectation
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}

variable {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν] {E : Set (Fin n → ℝ)}
  {Z : (Fin n → ℝ) → ℝ}

theorem insert_bound (hs : Safe n k f α 0 w h L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : MeasurableSet E) (hE : ν.real E ≤ 1/(n:ℝ)^(k+7))
    (hi : Integrable Z ν) (hn : ∀ Y, 0 ≤ Z Y) (hm : (∫ Y, Z Y ∂ν) ≤ M/(h*L^3))
    (hu : ∀ᵐ Y ∂ν, Y ∉ E → Allows n Y α w h L (2*a/L^3 + h*b*Z Y)) :
    ∃ J : (Fin n → ℝ) → ℝ, Integrable J ν ∧ (∀ Y, 0 ≤ J Y) ∧
      L * (∫ Y, J Y ∂ν) ≤ (2*a+b*M)/L^2 + 24/(n:ℝ) ∧
      ∀ᵐ Y ∂ν, Allows n Y α w h L (J Y) := by
  have hh := hs.small.1
  have hl : 0 < L := by linarith [hs.level]
  let c := 4*SlopeSumEnvelope.ceiling n k
  have hc : 0 ≤ c := by unfold c SlopeSumEnvelope.ceiling;positivity
  let F := fun Y => 2*a/L^3 + h*b*Z Y
  have hF (Y) : 0 ≤ F Y := by have := hn Y;unfold F;positivity
  have h₁ : Integrable F ν := (integrable_const _).add (hi.const_mul _)
  have h₂ := (integrable_const (μ := ν) c).indicator he
  refine ⟨fun Y => F Y + E.indicator (fun _ => c) Y,h₁.add h₂,
    fun Y => add_nonneg (hF Y) (indicator_nonneg (fun _ _ => hc) _),?_,?_⟩
  · rw [integral_add h₁ h₂,integral_indicator he,setIntegral_const,smul_eq_mul,mul_add]
    refine add_le_add ?_ ?_
    · unfold F
      rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
        one_smul,integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hm (mul_nonneg hh.le hb))) hl.le).trans_eq ?_
      field_simp
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hc) hl.le).trans ?_
    unfold c
    linear_combination 2 * SlopeSumSample.error hs
  filter_upwards [hu] with Y hY
  by_cases hy : Y ∈ E
  · rw [indicator_of_mem hy]
    exact (crude hs Y).mono (le_add_of_nonneg_left (hF Y))
  rw [indicator_of_notMem hy,add_zero]
  exact hY hy

theorem vanish (reg : Regime atTop N V W A) (a b M : ℝ) :
    Tendsto (fun i => (2*a+b*M)/(V i)^2 + 24/(N i:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp reg.size
  have hl : Tendsto (fun i => V i^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp reg.level
  simpa only [add_zero,div_eq_mul_inv,mul_zero,Pi.inv_apply] using
    (hl.inv_tendsto_atTop.const_mul (2*a+b*M)).add (hn.inv_tendsto_atTop.const_mul 24)

end OracleCount.Penalised.Extreme.Fast.SlopeSumExpectation
