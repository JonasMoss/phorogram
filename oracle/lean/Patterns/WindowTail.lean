module
public import Patterns.WindowLaplace
import Mathlib.Tactic

/-! # Amplifying a fixed-interval lower bound

See oracle/notes/split-patterns.md, section 7.1. Only a qualitative
one-sided bound is needed on deterministic intervals. The output is
exponential in the physical length, with no specified rate constant.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open scoped NNReal Topology

variable {ι : Type} {S : ι → Pattern} {l r L M A θ c K C η ε : ℝ} {P : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ]

def low (S : ι → Pattern) (B : ℝ≥0 → Ω → ℝ) (P : ℝ → ℝ) (ε L l r : ℝ) : Set Ω :=
  {ω | localOpt S L l r (path B ω) < (P (log (L*(r-l))) - ε)*(r-l)}

/-- Probability on each deterministic interval. The bad set may vary with l,r. -/
def Pointwise (S : ι → Pattern) (B : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) (P : ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ M : ℝ, ∀ L l r, 0 < L → 0 ≤ l → l < r →
    M ≤ L*(r-l) → μ.real (low S B P ε L l r) ≤ δ

def ExpTail (S : ι → Pattern) (B : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) (P : ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ d > (0:ℝ), ∃ M : ℝ, ∀ L l r, 0 < L → 0 ≤ l → l < r →
    M ≤ L*(r-l) → μ.real (low S B P ε L l r) ≤ exp (-d*(L*(r-l)))

private theorem good_weight {z : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (he : 0 < ε) (hK : K ≤ θ*(L*(r-l))) (hz : (A-ε)*(r-l) ≤ z) :
    tilt θ L (A-2*ε) l r z ≤ exp (-(K*ε)) := by
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hz (mul_pos hθ hL).le,
    mul_le_mul_of_nonneg_right hK he.le]

variable [Fintype ι]

private theorem start_band (hB : IsPreBrownianReal B μ)
    (hL : 0 < L) (hlr : l < r) (he : 0 < ε)
    (hθ : 0 < θ) (hC : 0 ≤ C) (hp : P (log (L*(r-l))) ≤ C)
    (ha : η*K ≤ θ*(L*(r-l))) (hb : θ*(L*(r-l)) ≤ K)
    (hK : exp (-(η*K*ε)) ≤ c/2)
    (hprob : μ.real (low S B P ε L l r) ≤ c/2 / exp (K*C)) :
    moment S B μ θ L (P (log (L*(r-l)))-2*ε) l r ≤ c := by
  let E := toMeasurable μ (low S B P ε L l r)
  have hm : MeasurableSet E := measurableSet_toMeasurable _ _
  let Z := E.indicator (fun _ => exp (K*C))
  have hi : Integrable Z μ := (integrable_const _).indicator hm
  let p := P (log (L*(r-l)))
  have le (ω) : weight S θ L (p-2*ε) l r (path B ω) ≤ c/2 + Z ω := by
    by_cases h : ω ∈ E
    · rw [show Z ω = exp (K*C) from indicator_of_mem h _]
      apply le_add_of_nonneg_of_le ((exp_pos _).le.trans hK)
      apply exp_le_exp.mpr
      have hn : 0 ≤ localOpt S L l r (path B ω) := local_nonneg hL
      have hp' : p - 2*ε ≤ C := by unfold p; linarith
      have b := mul_le_mul_of_nonneg_right hp' (sub_pos.mpr hlr).le
      linarith only [mul_le_mul_of_nonneg_right hb hC,
        mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (b.trans (le_add_of_nonneg_right hn)))
          (mul_pos hθ hL).le]
    · rw [show Z ω = 0 from indicator_of_notMem h _,add_zero]
      have hn : ω ∉ low S B P ε L l r := fun hw => h (subset_toMeasurable _ _ hw)
      exact (good_weight hθ hL he ha (le_of_not_gt hn)).trans hK
  have h := integral_mono (weight_int S hB hθ hL (p-2*ε) l r)
      ((integrable_const (c/2)).add hi) le
  rw [integral_add' (integrable_const _) hi,integral_const,probReal_univ,one_smul] at h
  have hm' : μ.real E = μ.real (low S B P ε L l r) := by
    rw [measureReal_def,measureReal_def,measure_toMeasurable]
  unfold Z at h
  rw [integral_indicator_const _ hm,smul_eq_mul,hm'] at h
  exact h.trans ((add_le_add le_rfl ((le_div_iff₀ (exp_pos _)).mp hprob)).trans_eq
    (add_halves c))

private theorem finish_tail (hB : IsPreBrownianReal B μ)
    (hθ : 0 < θ) (hL : 0 < L)
    (h : moment S B μ θ L (P (log (L*(r-l)))-2*ε) l r ≤ 1) :
    μ.real (low S B P (3*ε) L l r) ≤ exp (-(θ*ε)*(L*(r-l))) := by
  let p := P (log (L*(r-l)))
  let t := θ*ε*(L*(r-l))
  have hsub : low S B P (3*ε) L l r ⊆
      {ω | exp t ≤ weight S θ L (p-2*ε) l r (path B ω)} := by
    intro ω hω
    change localOpt S L l r (path B ω) < (p-3*ε)*(r-l) at hω
    apply exp_le_exp.mpr
    unfold t
    linarith only [mul_lt_mul_of_pos_left hω (mul_pos hθ hL)]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun _ => (exp_pos _).le)) (weight_int S hB hθ hL (p-2*ε) l r) (exp t)
  rw [neg_mul,exp_neg,← one_div]
  exact (measureReal_mono hsub).trans ((le_div_iff₀' (exp_pos t)).mpr (hm.trans h))

theorem amplify (hB : IsPreBrownianReal B μ) (hη : 0 < η) (hη' : η ≤ 1)
    (hf : ∀ i j, η ≤ (S i).p j)
    (hp : ∀ i j x, P (x + log ((S i).p j)) = P x)
    (hC : 0 ≤ C) (bound : ∀ x, P x ≤ C) (fixed : Pointwise S B μ P) :
    ExpTail S B μ P := by
  intro e he
  let ε := e/3
  have he' : 0 < ε := by unfold ε; positivity
  let c := (1:ℝ)/(2*(Fintype.card ι+1:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := by
    unfold c
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hk : (Fintype.card ι : ℝ)*c ≤ 1/2 := by
    unfold c
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨K,hK,hlarge⟩ := exists_gt (max (0:ℝ) (-log (c/2)/(η*ε))) |>.imp
    (fun _ h => max_lt_iff.mp h)
  have hsmall : exp (-(η*K*ε)) ≤ c/2 := by
    apply (le_log_iff_exp_le (half_pos hc)).mp
    linarith only [(div_lt_iff₀ (mul_pos hη he')).mp hlarge]
  obtain ⟨D,hD⟩ := fixed ε he' (c/2 / exp (K*C)) (by positivity)
  obtain ⟨M,hM⟩ := exists_gt (max (D/η) (12*C+1))
  obtain ⟨hd,hM'⟩ := max_lt_iff.mp hM
  have hm : 0 < M := by linarith
  let θ := K/M
  have hθ : 0 < θ := div_pos hK hm
  have θM : θ*M = K := div_mul_cancel₀ _ hm.ne'
  have lower {x : ℝ} (hx : η*M ≤ x) : η*K ≤ θ*x := by
    linarith only [mul_le_mul_of_nonneg_left hx hθ.le,congrArg (η * ·) θM]
  refine ⟨θ*ε,mul_pos hθ he',η*M,?_⟩
  intro L l r hL hl hlr hwidth
  rw [show e = 3*ε by unfold ε; ring]
  apply finish_tail hB hθ hL
  refine le_trans ?_ hc'
  apply propagate (P := fun x => P x-2*ε) hB hθ hL hc hc' hk hm hη hf
    (fun i j x => by rw [hp i j]) _ _ hl hlr hwidth
  · intro x y hx hxy h₁ h₂
    apply start_band hB hL hxy he' hθ hC (bound _) (lower h₁)
      ((mul_le_mul_of_nonneg_left h₂ hθ.le).trans_eq θM) hsmall
    exact hD L x y hL hx hxy (le_trans (by linarith [(div_lt_iff₀ hη).mp hd] : D ≤ η*M) h₁)
  · intro x y hxy hwide
    have h₁ : η*M ≤ L*(y-x) := (mul_le_of_le_one_left hm.le hη').trans hwide
    refine (good_weight hθ hL he' (lower h₁) ?_).trans hsmall
    have h₂ : P (log (L*(y-x))) - ε ≤ (L*(y-x))^2/12 := by
      nlinarith [bound (log (L*(y-x))),sq_nonneg (L*(y-x)-1)]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr hxy).le]

#print axioms amplify

end OracleCount.Patterns.Window
