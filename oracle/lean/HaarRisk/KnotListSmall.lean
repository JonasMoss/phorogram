module

public import HaarRisk.KnotFreeTents
public import Mathlib.Probability.BrownianMotion.Basic
public import HaarRisk.KnotList
import Mathlib.Tactic

/-! # Small probability of missing the improvement

See `oracle/notes/knot-stein.md`, "Small probability of missing the improvement".
These bounds use only marginal laws, so no conditioning on a successful
block or its observed heights enters the argument. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.ListGap
open MeasureTheory ProbabilityTheory Real Set Free
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {a δ A ε D : ℝ}

/-- A variance lower bound controls the density uniformly in the mean. -/
def densityBound (v : ℝ) := (√(2 * π * v))⁻¹

theorem normal_interval (m : ℝ) {v : ℝ≥0} {v₀ l r : ℝ}
    (hv : 0 < v₀) (hv' : v₀ ≤ v) (hlr : l ≤ r) :
    (gaussianReal m v).real (Ioc l r) ≤ (r-l) * densityBound v₀ := by
  have hvp : 0 < v := hv.trans_le hv'
  rw [Measure.real_def, gaussianReal_apply_eq_integral m hvp.ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m v))]
  have hm (x : ℝ) (_ : x ∈ Ioc l r) : gaussianPDFReal m v x ≤ densityBound v₀ := by
    rw [gaussianPDFReal_def, densityBound]
    apply (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)).trans
    · apply inv_anti₀ (by positivity)
      gcongr
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  apply (setIntegral_mono_on (integrable_gaussianPDFReal m v).integrableOn
    (integrableOn_const (by simp)) measurableSet_Ioc hm).trans
  rw [setIntegral_const, volume_real_Ioc, max_eq_left (sub_nonneg.mpr hlr), smul_eq_mul]

theorem gaussian_small {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} {v₀ z : ℝ}
    (h : HasLaw X (gaussianReal m v) P) (hv : 0 < v₀) (hv' : v₀ ≤ v) (hz : 0 ≤ z) :
    P.real {ω | |X ω| < z} ≤ 2*z * densityBound v₀ := by
  have he : P.real {ω | X ω ∈ Ioc (-z) z} = (gaussianReal m v).real (Ioc (-z) z) :=
    h.measureReal_eq (p := fun x => x ∈ Ioc (-z) z) measurableSet_Ioc
  apply (measureReal_mono (s₂ := {ω | X ω ∈ Ioc (-z) z}) ?_).trans
  · rw [he, show 2*z = z-(-z) by ring]
    exact normal_interval m hv hv' (by linarith)
  · exact fun ω hω => Ioo_subset_Ioc_self (abs_lt.mp hω)

omit [IsProbabilityMeasure P] in
private theorem increments (h : IsPreBrownianReal W P) {l x r : ℝ≥0} (hl : l ≤ x) (hr : x ≤ r) :
    IndepFun (W x - W l) (W r - W x) P := by
  have hm : Measurable (fun g : ℝ≥0 → ℝ => g (r-x)) := measurable_pi_apply (r-x)
  have h' := (h.indepFun_shift x).symm.comp
    (φ := fun f : Iic x → ℝ => f ⟨x,le_rfl⟩ - f ⟨l,hl⟩)
    (ψ := fun g : ℝ≥0 → ℝ => g (r-x)) (by fun_prop) hm
  simp only [Function.comp_def, add_tsub_cancel_of_le hr] at h'
  exact h'

private theorem var_bound {l x T : ℝ} (hl : 0 ≤ l) (hx : l < x) (ht : x-l ≤ T) :
    1 / T ≤ ((nnDist (x.toNNReal:ℝ) (l.toNNReal:ℝ) /
      NNReal.mk ((x-l)^2) (sq_nonneg _):ℝ≥0):ℝ) := by
  rw [NNReal.coe_div, NNReal.coe_mk, ← dist_nnDist, Real.dist_eq,
    Real.coe_toNNReal _ (hl.trans hx.le), Real.coe_toNNReal _ hl,
    abs_of_pos (sub_pos.mpr hx)]
  calc
    _ ≤ 1/(x-l) := one_div_le_one_div_of_le (by linarith) ht
    _ = _ := by field_simp

omit [IsProbabilityMeasure P] in
/-- The two adjacent increments are independent before conditioning on the path. -/
theorem jump_law (h : IsPreBrownianReal W P) (hd : 0 < δ)
    (ha : 0 ≤ a) (s : Site a δ) :
    ∃ (m : ℝ) (v : ℝ≥0), 2/(26*δ) ≤ v ∧
      HasLaw (fun ω => jump (path W ω) s) (gaussianReal m v) P := by
  have hl := ha.trans s.ha
  have hx : s.l < s.x := by linarith [s.hl]
  have hr : s.x < s.r := by linarith [s.hr]
  have hi := increments h (Real.toNNReal_mono hx.le) (Real.toNNReal_mono hr.le)
  let m := (s.x^2/2 - s.l^2/2 - a*(s.x-s.l))/(s.x-s.l)
  let b := (s.r^2/2 - s.x^2/2 - a*(s.r-s.x))/(s.r-s.x)
  have h1 := gaussianReal_add_const
    (gaussianReal_div_const (h.hasLaw_sub s.x.toNNReal s.l.toNNReal) (s.x-s.l)) m
  have h2 := gaussianReal_neg (gaussianReal_add_const
    (gaussianReal_div_const (h.hasLaw_sub s.r.toNNReal s.x.toNNReal) (s.r-s.x)) b)
  have hd' := hi.comp (φ := fun z => z / (s.x-s.l) + m)
    (ψ := fun z => -(z / (s.r-s.x) + b)) (by fun_prop) (by fun_prop)
  have he := gaussianReal_add_gaussianReal_of_indepFun hd' h1 h2
  refine ⟨_, _, ?_, HasLaw.congr ⟨h1.aemeasurable.add h2.aemeasurable, he⟩ ?_⟩
  · rw [NNReal.coe_add, show (2:ℝ)/(26*δ) = 1/(26*δ) + 1/(26*δ) by ring]
    exact add_le_add (var_bound hl hx (by linarith [s.hb, s.ha]))
      (var_bound (hl.trans hx.le) hr (by linarith [s.ha,s.hb]))
  · filter_upwards with ω
    simp only [jump, flat, path, m, b, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    ring

def speed (δ A : ℝ) := 26*δ + 2*(A+1)/δ

def K (δ D : ℝ) := 1 + 2*densityBound (2/(26*δ)) + D

theorem K_ge (δ : ℝ) (hD : 0 ≤ D) : 1 ≤ K δ D := by
  unfold K densityBound
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hD)

def low (Y : Ω → ℝ → ℝ) (s : Site a δ) (A σ z : ℝ) : Set Ω :=
  {ω | ∀ u : ℝ, 0 ≤ u → u ≤ δ/20 →
      σ * (Y ω (s.x+u) - Y ω s.x - ((s.x+u)^2-s.x^2)/2) -
        speed δ A*u ≤ z}

/-- Union over both signs before conditioning on the random height difference. -/
theorem missing_le (hw : IsPreBrownianReal W P) (hd : 0 < δ) (ha : 0 ≤ a)
    (s : Site a δ) (he : 0 < ε)
    (h : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ z : ℝ, 0 < z →
      P.real (low (path W) s A σ z) ≤ D * z) :
    P.real {ω | Missing (path W ω) s A ε} ≤ K δ D * √ε := by
  let J := {ω | |jump (path W ω) s| < √ε}
  let U := fun σ => low (path W) s A σ (√ε/2)
  have hsub : {ω | Missing (path W ω) s A ε} ⊆ J ∪ (U 1 ∪ U (-1)) := by
    rintro ω (hj|⟨σ,hσ,ht⟩)
    · exact .inl hj
    rcases hσ with rfl | rfl
    · exact .inr (.inl ht)
    · exact .inr (.inr ht)
  obtain ⟨m,v,hv,hl⟩ := jump_law hw hd ha s
  have hj : P.real J ≤ 2*√ε * densityBound (2/(26*δ)) :=
    gaussian_small hl (by positivity) hv (sqrt_nonneg _)
  have hm (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      P.real (U σ) ≤ D * (√ε/2) :=
    h σ hσ _ (by positivity)
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add hj ((measureReal_union_le _ _).trans
    (add_le_add (hm 1 (.inl rfl)) (hm (-1) (.inr rfl))))).trans
  unfold K
  linarith [sqrt_nonneg ε]

end OracleCount.Knot.ListGap
