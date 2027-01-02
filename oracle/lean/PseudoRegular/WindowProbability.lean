module

public import PseudoRegular.WindowLong
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


/-- Uniform coarse control of the positive saving. -/
def ScanMoment : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ, j < m →
    ∃ V : (ℕ → ℝ) → ℝ, Integrable (fun g => V g ^ 8) gaussLaw ∧
      (∫ g, V g ^ 8 ∂gaussLaw) ≤ C ∧
      ∀ᵐ g ∂gaussLaw, ∀ r : ScanRun m j, L ≤ r.len δ → r.len δ ≤ 2*L →
        r.noise δ g - r.gap δ/2 ≤ V g * √(L*log L)

/-- Sharp control in probability only, with additive slack in units of
the band scale. -/
def ScanProbability : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ L : ℝ in atTop,
    ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ, j < m →
    ∃ S : Set (ℕ → ℝ), MeasurableSet S ∧ gaussLaw.real S ≤ b ∧
      ∀ᵐ g ∂gaussLaw, g ∉ S → ∀ r : ScanRun m j, L ≤ r.len δ → r.len δ ≤ 2*L →
        r.noise δ g - r.gap δ ≤ √(binRate*r.len δ*log (1+r.len δ)) + a*√(L*log L)

private theorem root_four {u v : ℝ} (h : u^4 ≤ v) : u ≤ √(√v) := by
  apply le_sqrt_of_sq_le
  apply le_sqrt_of_sq_le
  rw [← pow_mul]
  exact h

theorem longScan_of_probability (hm : ScanMoment) (hp : ScanProbability) : LongScan := by
  intro η he
  obtain ⟨C,hC,hM⟩ := hm
  let a := √(√(η/3))
  let b := η/(3*C)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha4 : a^4 = η/3 := by
    unfold a
    rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
  filter_upwards [hM,hp a (η/3*b) ha (by positivity),eventually_gt_atTop 1] with L hL ht h1
  intro δ hd m j hj
  obtain ⟨V,hi,hv,hg⟩ := hL δ hd m j hj
  obtain ⟨S,hs,hp',hh⟩ := ht δ hd m j hj
  let I := S.indicator (fun _ => 1/b)
  let U := fun g => a^4 + b*V g^8 + I g
  have hiI : Integrable I gaussLaw := (integrable_const _).indicator hs
  have hiU : Integrable U gaussLaw :=
    ((integrable_const _).add (hi.const_mul b)).add hiI
  have hu : (∫ g, U g ∂gaussLaw) ≤ η := by
    have hm' : Integrable (fun g => a^4+b*V g^8) gaussLaw :=
      (integrable_const _).add (hi.const_mul b)
    unfold U
    rw [integral_add hm' hiI,integral_add (integrable_const _) (hi.const_mul b),
      integral_const_mul,integral_const,probReal_univ,one_smul,ha4,show I = S.indicator (fun _ => 1/b) from rfl,
      integral_indicator_const _ hs,smul_eq_mul]
    have hbc : b*C = η/3 := by unfold b; field_simp
    have hh' : gaussLaw.real S*(1/b) ≤ η/3 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ hb]
      exact hp'
    linarith [mul_le_mul_of_nonneg_left hv hb.le]
  have hU (g) : a^4 ≤ U g := by
    have hI : 0 ≤ I g := indicator_nonneg (fun _ _ => by positivity) _
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hI)
  let s := L*log L
  have hs' : 0 < s := mul_pos (by linarith) (log_pos h1)
  let W := fun g => √(√(U g))*√s
  have heq : (fun g => W g ^ 4) = fun g => U g * s^2 := by
    ext g
    have h0 : 0 ≤ U g := (by positivity : 0 ≤ a^4).trans (hU g)
    unfold W
    rw [mul_pow,show 4 = 2*2 by rfl,pow_mul,pow_mul (√s),sq_sqrt (sqrt_nonneg _),
      sq_sqrt h0,sq_sqrt hs'.le]
  refine ⟨W,by rw [heq]; exact hiU.mul_const _,?_,?_⟩
  · rw [heq,integral_mul_const]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  filter_upwards [hg,hh] with g h hgood
  intro r h1' h2'
  by_cases hx : g ∈ S
  · have hV : V g ^ 4 ≤ U g := by
      simp only [U,I,indicator_of_mem hx]
      have hsq := sq_nonneg (b*V g^4-1)
      field_simp
      nlinarith [mul_nonneg hb.le (show 0 ≤ a^4 by positivity),mul_nonneg hb.le
        (show 0 ≤ V g^4 by positivity)]
    have hn : 0 ≤ r.gap δ := by
      have := binRate_pos
      unfold ScanRun.gap ScanRun.ratio
      positivity
    refine le_trans (b := V g * √(L*log L)) (by linarith [h r h1' h2'])  ((mul_le_mul_of_nonneg_right (root_four hV)
      (sqrt_nonneg s)).trans (le_add_of_nonneg_left (sqrt_nonneg _)))
  exact (hgood hx r h1' h2').trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (root_four (hU g)) (sqrt_nonneg s)))

end OracleCount.PseudoRegular
