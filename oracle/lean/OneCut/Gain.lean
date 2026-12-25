module
public import OneCut.Fixed
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic

/-! # The best price as a function of the price of information

`rate Q θ` is the best price on a long interval, per unit of length. The best price on one interval
is a least value of functions that are affine in 1/θ, so it is concave in 1/θ. That survives the
limit, so `rate Q` is continuous (`rate_cont`). It lies between 0 and `fixedRate Q`. -/
open MeasureTheory Set Filter Real InformationTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk Information

variable {Q : Pattern} {θ x : ℝ}

/-- Best price on a long interval, per unit of length. -/
def rate (Q : Pattern) (θ : ℝ) : ℝ := fixedRate Q-gainRate Q θ

/-- Best price on an interval of length exp x, per unit of length. -/
def least (Q : Pattern) (θ x : ℝ) : ℝ := fixedCost Q x-nodeSum Q (source Q θ) x

theorem least_limit (hd : DenseCut Q) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) :
    Tendsto (least Q θ) atTop (𝓝 (rate Q θ)) :=
  (fixed_limit hd).sub (gain_limit hd hθ hθ')

theorem price_nonneg (hθ : 0 < θ) (x : ℝ) (ρ : Measure ((ℝ → ℝ) × PTree (one Q))) :
    0 ≤ price θ x ρ :=
  add_nonneg (integral_nonneg fun z => rel_nonneg _ _ _)
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg)

theorem least_nonneg (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (x : ℝ) : 0 ≤ least Q θ x := by
  obtain ⟨ρ,_,hρ⟩ := (node_sum h hθ hθ' x).1
  exact (price_nonneg hθ x ρ).trans_eq hρ

/-- A fixed tree is a rule without information. -/
theorem least_le (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (x : ℝ) : least Q θ x ≤ fixedCost Q x := by
  refine le_ciInf fun T => ?_
  have hp : (pathLaw.prod (Measure.dirac T)).fst = pathLaw := by simp
  have hs : (pathLaw.prod (Measure.dirac T)).snd = Measure.dirac T := by simp
  have hI : mutualInfo (pathLaw.prod (Measure.dirac T)) = 0 := by
    rw [mutualInfo,hp,hs,klDiv_self]
  have hr : Integrable (fun z : (ℝ → ℝ) × PTree (one Q) => rel z.2 x z.1)
      (pathLaw.prod (Measure.dirac T)) := by
    refine ((rel_int T x).comp_fst (Measure.dirac T)).congr ?_
    have qs := Measure.quasiMeasurePreserving_snd (μ := pathLaw) (ν := Measure.dirac T)
    have h0 : ∀ᵐ t ∂Measure.dirac T, t = T := by
      rw [ae_dirac_iff MeasurableSet.of_discrete]
    filter_upwards [qs.ae h0] with z hz
    rw [hz]
  have h := lower hθ hθ' x hp (by rw [hI]; exact ENNReal.zero_ne_top) hr
  refine h.trans_eq ?_
  rw [price,hI,ENNReal.toReal_zero,mul_zero,add_zero,integral_prod _ hr]
  simp

theorem rate_nonneg (hd : DenseCut Q) (h : Sep Q θ) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) :
    0 ≤ rate Q θ :=
  ge_of_tendsto (least_limit hd hθ hθ') (Eventually.of_forall (least_nonneg h hθ hθ'))

theorem gainRate_nonneg (hd : DenseCut Q) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) : 0 ≤ gainRate Q θ := by
  have := le_of_tendsto_of_tendsto (least_limit hd hθ hθ') (fixed_limit hd)
    (Eventually.of_forall (least_le hθ hθ'))
  unfold rate at this; linarith

/-- For one interval the best price is concave in 1/θ. -/
theorem least_concave {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) (hs' : s⁻¹ ≤ 1/8) (ht' : t⁻¹ ≤ 1/8) (hu : 0 < a*s+b*t)
    (hu' : (a*s+b*t)⁻¹ ≤ 1/8) (h : Sep Q (a*s+b*t)⁻¹) (x : ℝ) :
    a*least Q s⁻¹ x+b*least Q t⁻¹ x ≤ least Q (a*s+b*t)⁻¹ x := by
  obtain ⟨ρ,hρ,e⟩ := (node_sum h (inv_pos.mpr hu) hu' x).1
  have := hρ.prob
  have h1 := lower (inv_pos.mpr hs) hs' x hρ.path hρ.info hρ.int
  have h2 := lower (inv_pos.mpr ht) ht' x hρ.path hρ.info hρ.int
  change least Q s⁻¹ x ≤ _ at h1
  change least Q t⁻¹ x ≤ _ at h2
  change _ = least Q (a*s+b*t)⁻¹ x at e
  rw [← e]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)).trans_eq ?_
  simp only [price,div_inv_eq_mul]
  linear_combination (∫ z, rel z.2 x z.1 ∂ρ)*hab

/-- **The best price is continuous in the price of information.** -/
theorem rate_cont (hd : DenseCut Q) {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ 1/8)
    (hs : ∀ θ ≤ θ₀, Sep Q θ) : ContinuousOn (rate Q) (Ioo 0 θ₀) := by
  have small {s : ℝ} (h : s ∈ Ioi θ₀⁻¹) : 0 < s ∧ s⁻¹ ≤ θ₀ := by
    have h2 : 0 < s := (inv_pos.mpr h0).trans h
    exact ⟨h2,(inv_le_comm₀ h2 h0).mpr (le_of_lt h)⟩
  have hc : ConcaveOn ℝ (Ioi θ₀⁻¹) fun s => rate Q s⁻¹ := by
    refine ⟨convex_Ioi _,fun s hs' t ht' a b ha hb hab => ?_⟩
    obtain ⟨s0,s1⟩ := small hs'
    obtain ⟨t0,t1⟩ := small ht'
    obtain ⟨u0,u1⟩ := small (convex_Ioi _ hs' ht' ha hb hab)
    simp only [smul_eq_mul] at u0 u1 ⊢
    exact le_of_tendsto_of_tendsto
      (((least_limit hd (inv_pos.mpr s0) (s1.trans h1)).const_mul a).add
        ((least_limit hd (inv_pos.mpr t0) (t1.trans h1)).const_mul b))
      (least_limit hd (inv_pos.mpr u0) (u1.trans h1))
      (Eventually.of_forall (least_concave s0 t0 ha hb hab (s1.trans h1) (t1.trans h1) u0
        (u1.trans h1) (hs _ u1)))
  have hc' := hc.continuousOn isOpen_Ioi
  have hi : ContinuousOn (fun θ : ℝ => θ⁻¹) (Ioo 0 θ₀) :=
    continuousOn_inv₀.mono fun θ h => h.1.ne'
  refine (hc'.comp hi fun θ h => (inv_lt_inv₀ h0 h.1).mpr h.2).congr fun θ _ => ?_
  simp

end OracleCount.OneCut
