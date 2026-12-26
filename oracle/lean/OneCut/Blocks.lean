module
public import OneCut.Fixed
public import OneCut.Fit
import Mathlib.Tactic

/-! # Many blocks at once

Take disjoint intervals on which the noise is Brownian with constant rates. The noise in different
blocks is independent. So the references of the blocks add up to one reference (`block_ref`), and
the priors multiply to one prior. The price of the best rule for all blocks is therefore the sum
of the prices of the blocks: `block_lower` and `block_upper`. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk Information

variable {Q : Pattern} {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℝ → Ω → ℝ} {A : ℝ → ℝ} {I : E → ℝ × ℝ} {q x : E → ℝ} {Θ : ℝ}

/-- The normalized path in a block. -/
def local' (X : ℝ → Ω → ℝ) (I : E → ℝ × ℝ) (q : E → ℝ) (e : E) (ω : Ω) : ℝ → ℝ :=
  zoom (q e) (I e).1 (I e).2 fun t => X t ω

/-- Disjoint intervals on which the clock has the constant rates q. -/
structure Blocks (μ : Measure Ω) (X : ℝ → Ω → ℝ) (A : ℝ → ℝ) (I : E → ℝ × ℝ) (q : E → ℝ) :
    Prop where
  clock : GaussianClock μ X A
  lt : ∀ e, (I e).1 < (I e).2
  sep : ∀ e f, e ≠ f → (I e).2 ≤ (I f).1 ∨ (I f).2 ≤ (I e).1
  pos : ∀ e, 0 < q e
  lin : ∀ e u v, (I e).1 ≤ u → u ≤ v → v ≤ (I e).2 → A v-A u = q e*(v-u)

namespace Blocks
variable (h : Blocks μ X A I q)
include h

theorem law (e : E) : MeasurePreserving (local' X I q e) μ pathLaw :=
  zoom_law h.clock (h.pos e) (h.lt e) (h.lin e)

theorem indep : iIndepFun (local' X I q) μ := by
  have hd (e : E) (t : ℝ) : (fun ω => local' X I q e ω t) = fun ω => (√(q e*((I e).2-(I e).1)))⁻¹*
      (X (atTime (I e).1 (I e).2 t) ω-X (I e).1 ω) := rfl
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (X := fun e t ω => local' X I q e ω t) ?_ (fun e t => ?_) fun e f hef s t => ?_
  · apply h.clock.gaussian.of_isGaussianProcess
    rintro ⟨e,t⟩
    refine ⟨{(I e).1,atTime (I e).1 (I e).2 t},
      { toFun y := (√(q e*((I e).2-(I e).1)))⁻¹*(y ⟨atTime (I e).1 (I e).2 t,by simp⟩-
          y ⟨(I e).1,by simp⟩)
        map_add' y z := by simp only [Pi.add_apply]; ring
        map_smul' c y := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
      fun ω => rfl⟩
  · exact (measurable_const.mul ((h.clock.measurable _).sub (h.clock.measurable _))).aemeasurable
  · rw [hd,hd,covariance_const_mul_left,covariance_const_mul_right]
    have a := atTime_mem (h.lt e).le s
    have b := atTime_mem (h.lt f).le t
    have key : cov[fun ω => X (atTime (I e).1 (I e).2 s) ω-X (I e).1 ω,
        fun ω => X (atTime (I f).1 (I f).2 t) ω-X (I f).1 ω; μ] = 0 := by
      refine (h.clock.increment_cov _ _ _ _).trans ?_
      rcases h.sep e f hef with h1|h1
      · rw [min_eq_left (a.2.trans (h1.trans b.1)),min_eq_left (a.2.trans h1),
          min_eq_left (a.1.trans (a.2.trans (h1.trans b.1))),min_eq_left (a.1.trans (a.2.trans h1))]
        ring
      · rw [min_eq_right (b.2.trans (h1.trans a.1)),
          min_eq_right (b.1.trans (b.2.trans (h1.trans a.1))),min_eq_right (b.2.trans h1),
          min_eq_right (b.1.trans (b.2.trans h1))]
        ring
    rw [key,mul_zero,mul_zero]

end Blocks

/-- Cost of a tree on a block, in units of the noise rate. -/
def unit (T : PTree (one Q)) (x : ℝ) (w : ℝ → ℝ) : ℝ := extra T x w+w 1^2

theorem unit_meas (T : PTree (one Q)) (x : ℝ) : Measurable (unit T x) :=
  (extra_meas T x).add ((measurable_pi_apply 1).pow_const 2)

theorem unit_int (T : PTree (one Q)) (x : ℝ) : Integrable (unit T x) pathLaw :=
  (extra_int T x).add sq_int

theorem pi_prod [Fintype E] {α : Type*} [MeasurableSpace α] (m : E → Measure α)
    [∀ j, IsProbabilityMeasure (m j)] {f : E → α → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ c, ∏ j, f j (c j) ∂Measure.pi m = ∏ j, ∫⁻ a, f j a ∂m j := by
  have hi : iIndepFun (fun j (c : E → α) => f j (c j)) (Measure.pi m) :=
    iIndepFun_pi (X := f) fun j => (hf j).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    fun j => (hf j).comp (measurable_pi_apply j)]
  exact Finset.prod_congr rfl fun j _ => (measurePreserving_eval m j).lintegral_comp (hf j)

variable [Fintype E]

/-- Cost of a choice of one tree for each block. -/
def total (X : ℝ → Ω → ℝ) (I : E → ℝ × ℝ) (q x : E → ℝ) (c : E → PTree (one Q)) (ω : Ω) : ℝ :=
  ∑ e, q e*unit (c e) (x e) (local' X I q e ω)

/-- The price of a block. -/
def worth (Q : Pattern) (Θ q x : ℝ) : ℝ :=
  q*exp x*(fixedCost Q x-nodeSum Q (source Q (Θ*q)) x)

theorem total_meas (h : Blocks μ X A I q) (c : E → PTree (one Q)) :
    Measurable (total X I q x c) :=
  Finset.measurable_fun_sum _ fun e _ => ((unit_meas _ _).comp (h.law e).measurable).const_mul _

theorem total_int (h : Blocks μ X A I q) (c : E → PTree (one Q)) :
    Integrable (total X I q x c) μ :=
  integrable_finsetSum _ fun e _ =>
    ((h.law e).integrable_comp_of_integrable (unit_int _ _)).const_mul _

/-- **One reference for all blocks.** -/
theorem block_ref (h : Blocks μ X A I q) (hΘ : 0 < Θ) (h8 : ∀ e, Θ*q e ≤ 1/8) (x : E → ℝ) :
    ∃ G : Ω → ℝ, Measurable G ∧ Integrable G μ ∧ ∫ ω, G ω ∂μ = ∑ e, worth Q Θ (q e) (x e) ∧
      (∀ c : E → PTree (one Q),
        ∫⁻ ω, ENNReal.ofReal (exp (-Θ*(total X I q x c ω-G ω))) ∂μ ≤ 1) ∧
      ((∀ e, Sep Q (Θ*q e)) → ∃ ν : Measure (E → PTree (one Q)), IsProbabilityMeasure ν ∧
        (∃ s : Finset (E → PTree (one Q)), ∀ᵐ c ∂ν, c ∈ s) ∧
        ∀ ω, ∫⁻ c, ENNReal.ofReal (exp (-Θ*(total X I q x c ω-G ω))) ∂ν = 1) := by
  classical
  have hp (e : E) : 0 < Θ*q e := mul_pos hΘ (h.pos e)
  have h4 (e : E) : Θ*q e ≤ 1/4 := (h8 e).trans (by norm_num)
  choose u hu hs N hl hv using fun e => value_eq Q (hp e) (h8 e) (x e)
  let R := fun e w => q e*(ref Q (Θ*q e) (N e) (x e) w+w 1^2)
  have Rm (e : E) : Measurable (R e) :=
    ((ref_meas (hp e) (h4 e) _ _).add ((measurable_pi_apply 1).pow_const 2)).const_mul _
  have Ri (e : E) : Integrable (R e) pathLaw :=
    ((ref_int (hp e) (h4 e) _ _).add sq_int).const_mul _
  let G := fun ω => ∑ e, R e (local' X I q e ω)
  have Li (e : E) := (h.law e).integrable_comp_of_integrable (Ri e)
  let g := fun e (T : PTree (one Q)) w =>
    ENNReal.ofReal (exp (loglik Q (Θ*q e) (N e) (x e) T w))
  have gm (e : E) (T : PTree (one Q)) : Measurable (g e T) :=
    (((extra_meas T _).sub (ref_meas (hp e) (h4 e) _ _)).const_mul _).exp.ennreal_ofReal
  have split (c : E → PTree (one Q)) (ω : Ω) :
      ENNReal.ofReal (exp (-Θ*(total X I q x c ω-G ω))) = ∏ e, g e (c e) (local' X I q e ω) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le,← exp_sum]
    congr 2
    simp only [total,G]
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [R,unit,loglik]; ring
  refine ⟨G,Finset.measurable_fun_sum _ fun e _ => (Rm e).comp (h.law e).measurable,
    integrable_finsetSum _ fun e _ => Li e,?_,fun c => ?_,fun hsep => ?_⟩
  · change ∫ ω, ∑ e, (R e ∘ local' X I q e) ω ∂μ = _
    rw [integral_finsetSum _ fun e _ => Li e]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine (mp_integral (h.law e) (Rm e)).trans ?_
    simp only [R]
    rw [integral_const_mul,integral_add (ref_int (hp e) (h4 e) _ _) sq_int,sq_mean,worth,hv]
    have : exp (x e)*exp (-(x e)) = 1 := by rw [← exp_add]; simp
    linear_combination -(q e*(∫ w, ref Q (Θ*q e) (N e) (x e) w ∂pathLaw+1))*this
  · simp only [split]
    have hi := h.indep.comp (fun e => g e (c e)) fun e => gm e (c e)
    change ∫⁻ ω, ∏ e, (g e (c e) ∘ local' X I q e) ω ∂μ ≤ 1
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
      fun e => (gm e (c e)).comp (h.law e).measurable]
    refine Finset.prod_le_one fun e _ => ?_
    refine ((h.law e).lintegral_comp (gm e (c e))).trans_le ?_
    exact ref_test (hp e) (h4 e) (hs e) (N e) (x e) (hl e) (c e)
  · have := fun e => prior_prob (Q := Q) (hp e) (h4 e) (N e) (x e)
    choose s hs' using fun e => prior_finite (Q := Q) (hp e) (h4 e) (N e) (x e)
    refine ⟨Measure.pi fun e => prior Q (Θ*q e) (N e) (x e),inferInstance,
      ⟨Fintype.piFinset s,?_⟩,fun ω => ?_⟩
    · simp only [Fintype.mem_piFinset]
      exact ae_all_iff.mpr fun e =>
        (measurePreserving_eval (fun e => prior Q (Θ*q e) (N e) (x e)) e).quasiMeasurePreserving.ae
          (hs' e)
    · simp only [split]
      rw [pi_prod (fun e => prior Q (Θ*q e) (N e) (x e))
        (f := fun e T => g e T (local' X I q e ω)) fun e => Measurable.of_discrete]
      exact Finset.prod_eq_one fun e _ => prior_mean (hsep e) (hp e) (h8 e) _ _ _

/-- No rule beats the sum of the blocks. The cost may contain more than the blocks. -/
theorem block_lower [IsProbabilityMeasure μ] {U : Type*} [MeasurableSpace U] [Countable U]
    [MeasurableSingletonClass U] {ℓ : U → Ω → ℝ} {B L : ℝ} (hℓ : ∀ t, Measurable (ℓ t))
    (h : Blocks μ X A I q) (hΘ : 0 < Θ) (h8 : ∀ e, Θ*q e ≤ 1/8)
    (hd : ∀ t, ∃ c : E → PTree (one Q), ∀ ω, total X I q x c ω ≤ ℓ t ω) (hf : Fit μ ℓ B L) :
    ∑ e, worth Q Θ (q e) (x e) ≤ L+B/Θ := by
  obtain ⟨G,g1,g2,g3,g4,-⟩ := block_ref (Q := Q) h hΘ h8 x
  rw [← g3]
  refine hf.price_ge hΘ hℓ g1 g2 fun t => ?_
  obtain ⟨c,hc⟩ := hd t
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans (g4 c)
  nlinarith [hc ω]

/-- A rule that attains the sum of the blocks. -/
theorem block_upper [IsProbabilityMeasure μ] (h : Blocks μ X A I q) (hΘ : 0 < Θ)
    (h8 : ∀ e, Θ*q e ≤ 1/8) (hs : ∀ e, Sep Q (Θ*q e)) (x : E → ℝ) :
    ∃ B L, Fit μ (total (Q := Q) X I q x) B L ∧ L+B/Θ = ∑ e, worth Q Θ (q e) (x e) := by
  obtain ⟨G,g1,g2,g3,g4,g5⟩ := block_ref (Q := Q) h hΘ h8 x
  obtain ⟨ν,n1,n2,n3⟩ := g5 hs
  have : DiscreteMeasurableSpace (E → PTree (one Q)) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  rw [← g3]
  exact fit_of_prior hΘ (total_meas h) (total_int h) g1 g2 n2 (Eventually.of_forall g4) n3

end OracleCount.OneCut
