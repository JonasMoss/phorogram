module
public import GridCounts.WindowWeightNatural
public import GridCounts.ConePoisson
import Mathlib.Tactic

/-! # A single Poisson transition in natural units

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The second
height increment is (N-r)/T for N of law Poisson(r). The lower bound
r ≥ m T² b suffices, with no lower cutoff on the length b.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The slope test from (3.1) at a fixed first slope s. -/
def slopePass (M β L T a b s : ℝ) (r : ℝ≥0) (n : ℕ) : Prop :=
  |s-(((n:ℝ)-r)/T)/b| ≤ M*(a+b)+√(max (-β) 0*L^(-(6:ℝ)/5)*(a+b)/(a*b))

private theorem rate_scale {r m T b : ℝ}
    (hm : 0 < m) (hT : 0 < T) (hb : 0 < b) (hr : m*T^2*b ≤ r) :
    √m*√b ≤ 1/T*√r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hr) (by positivity))
  rw [sqrt_mul (by positivity : 0 ≤ m*T^2),sqrt_mul hm.le,sqrt_sq hT.le]
  exact le_of_eq (by field_simp)

/-- The atom estimate and interval count in poisson_small_ball give
the interval width plus one spacing. The constant depends only on m. -/
theorem poisson_transition_bound {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ℕ} {r : ℝ≥0},
      HasLaw N (poissonMeasure r) μ →
      ∀ {M β L T a b s : ℝ}, 0 ≤ M → 0 < T → 0 < a → 0 < b → m*T^2*b ≤ (r:ℝ) →
        μ.real {ω | slopePass M β L T a b s r (N ω)} ≤
          C*(2*transitionRadius M β L a b+1/T)/√b := by
  obtain ⟨K,hK,hball⟩ := poisson_small_ball
  have hpK := zero_lt_one.trans_le hK
  refine ⟨K/√m,by positivity,?_⟩
  intro Ω _ μ N r hN M β L T a b s hM hT ha hb hr
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  have hμ := hN.isProbabilityMeasure
  let R := transitionRadius M β L a b
  have hR : 0 ≤ R := by unfold R transitionRadius; positivity
  have hsub : {ω | slopePass M β L T a b s r (N ω)} ⊆
      {ω | |1/T*((N ω:ℝ)-r)-b*s| ≤ R} := by
    intro ω hw
    have hi := mem_transition_interval hb (s := s) (z := ((N ω:ℝ)-r)/T)
      (M := M) (β := β) (L := L) (a := a) hw
    rw [Set.mem_Icc] at hi
    change |1/T*((N ω:ℝ)-r)-b*s| ≤ transitionRadius M β L a b
    rw [one_div,inv_mul_eq_div]
    exact abs_le.mpr (by constructor <;> linarith [hi.1,hi.2])
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((hball hN hr' (1/T) (b*s) R (by positivity) hR).trans ?_)
  rw [abs_of_pos (by positivity : 0 < 1/T)]
  calc
    _ ≤ K*(2*R+1/T)/(√m*√b) := by
      exact div_le_div₀ (by positivity) (by gcongr; linarith) (by positivity)
        (rate_scale hm hT hb hr)
    _ = _ := by unfold R; ring

end OracleCount.GridCone
