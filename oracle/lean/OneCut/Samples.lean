module
public import OneCut.Move
public import OneCut.Limit
public import OneCut.Curve
public import OneCut.Example
import Mathlib.Tactic

/-! # What a little information about a sample is worth to a tree with one pattern

n independent draws come from a density f with a square-integrable derivative. The rule knows f and
picks a finite tree, and its histogram has empirical heights. `treeRisk Q f r` is the least limit of
n^(2/3) times the expected integrated squared error when the tree may depend on the sample through
at most r n^(1/3) nats.

* `risk_zero`: without information the risk is 3(k-1)/(2 μ t⋆) ∫ (f |f'|)^(2/3).
* `risk_rate`: the first nats lower it by 3 ((k-1) J₂ / (72 μ t⋆))^(1/3) r^(2/3), up to a smaller
  error, where J₂ = ∫ f^(8/3) |f'|^(2/3). This is Theorem 2 of oracle/notes/menu-rate.md. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk SharpRisk GeneralPilot HaarRisk.NodalGrid Information

variable {Q : Pattern} {f : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I L θ₁ M : ℝ}

theorem Fit.risk_nonneg {T : Type*} [MeasurableSpace T] {ℓ : T → Ω → ℝ} (h : Fit P ℓ I L)
    (h0 : ∀ t ω, 0 ≤ ℓ t ω) : 0 ≤ L := by
  obtain ⟨ρ,_,_,_,_,_,h6⟩ := h
  exact (integral_nonneg fun z => h0 _ _).trans h6

/-- Some of the trees are options too. -/
theorem Fit.trees [IsProbabilityMeasure P] {U : Type*} [MeasurableSpace U] [Countable U]
    [DiscreteMeasurableSpace U] {ℓ : PTree (one Q) → Ω → ℝ} (χ : U → PTree (one Q))
    (hm : ∀ T, Measurable (ℓ T)) (h0 : ∀ T ω, 0 ≤ ℓ T ω) (h : Fit P (fun c => ℓ (χ c)) I L) :
    Fit P ℓ I L := by
  have hL := h.risk_nonneg fun _ => h0 _
  have := Fit.carry (MeasurePreserving.id P) (MeasurePreserving.id P) (b := ℓ) χ hm
    (fun _ => h0 _) h0 (E := fun _ => 0) (integrable_const _) (fun _ => le_rfl)
    (fun t => Eventually.of_forall fun ω => by rw [sqrt_zero,add_zero]) h
  refine this.mono le_rfl (le_of_eq ?_)
  rw [integral_zero,sqrt_zero,add_zero,sq_sqrt hL]

/-- Two small moves of a bounded risk. -/
theorem small_move (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∀ L, 0 ≤ L → L ≤ R → (√((√L+√e)^2)+√e)^2 ≤ L+ε := by
  have hc : Continuous fun e : ℝ => 4*√R*√e+4*e := by fun_prop
  have h : Tendsto (fun e : ℝ => 4*√R*√e+4*e) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto 0
    simp only [sqrt_zero,mul_zero,add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨e,h1,h2⟩ := ((h.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have h3 : (0:ℝ) < e := h2
  refine ⟨e,h3,fun L hL hL' => ?_⟩
  rw [sqrt_sq (by positivity)]
  nlinarith [sq_sqrt hL,sq_sqrt h3.le,mul_le_mul_of_nonneg_right (sqrt_le_sqrt hL') (sqrt_nonneg e)]

/-- Trees chosen from n samples with at most B nats, and normalized risk at most L. -/
def treePlan (Q : Pattern) (f : ℝ → ℝ) : Plan := fun n B L =>
  Fit (sampleLaw f n) (sampleLoss (Q := Q) f n) B L

/-- Least limiting risk at the rate r. -/
def treeRisk (Q : Pattern) (f : ℝ → ℝ) (r : ℝ) : ℝ := profile (treePlan Q f) r

omit [MeasurableSpace Ω] in
theorem treeLoss_nonneg {X : ℝ → Ω → ℝ} {F : ℝ → ℝ} {m : ℝ} (T : PTree (one Q)) (ω : Ω) :
    0 ≤ treeLoss F X m T ω := cost_nonneg _ _ _ T zero_lt_one

/-- The conditions of `nodal_lower` and `nodal_upper`. -/
theorem level_small (hs : Small Q θ₁) (hf : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M) {θ : ℝ} (hθ : 0 < θ) (h : θ*M ≤ θ₁) (J : ℕ) :
    (∀ i < J, θ*level2 J f i ≤ 1/8) ∧ ∀ i < J, Sep Q (θ*level2 J f i) := by
  have key i (hi : i < J) : θ*level2 J f i ≤ θ₁ :=
    (mul_le_mul_of_nonneg_left (level2_le hf hM hi) hθ.le).trans h
  exact ⟨fun i hi => (key i hi).trans hs.le,fun i hi => hs.sep _ (key i hi)⟩

/-- No rule for trees beats the best price. -/
theorem sample_lower (hd : DenseCut Q) (hs : Small Q θ₁) (hf : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M) {θ : ℝ} (hθ : 0 < θ) (h : θ*M ≤ θ₁) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ B L, treePlan Q f n B L →
      fixedRate Q*J f-densityGain Q θ f-ε ≤ L+B/(θ*widthScale n) := by
  have hg := densityGain_nonneg hd hs hf hM hθ h
  set R := max (fixedRate Q*J f) 0
  obtain ⟨e,he,hmove⟩ := small_move R (show 0 < ε/3 by positivity)
  obtain ⟨K,hK,hnod⟩ := nodal_moves Q hf he
  have hw := (worth_limit' hd hs hf hM hθ h).eventually
    (lt_mem_nhds (sub_lt_self _ (show 0 < ε/3 by positivity)))
  obtain ⟨j,hj,hj1,hj0⟩ := (hnod.and (hw.and (eventually_gt_atTop 0))).exists
  obtain ⟨β,hβ,hlow⟩ := nodal_lower hd hj0 hθ (level_small hs hf hM hθ h j).1
    (show 0 < ε/3 by positivity)
  filter_upwards [sample_moves Q hf he,scale_top.eventually hlow,
    scale_top.eventually (eventually_ge_atTop 1),scale_top.eventually (eventually_ge_atTop (K/β))]
    with n hn hl hm hm' B L hfit
  have hm0 : 0 < widthScale n := by linarith
  have hL0 := hfit.risk_nonneg (sampleLoss_nonneg hf)
  have hB : 0 ≤ B/(θ*widthScale n) := div_nonneg hfit.info_nonneg (by positivity)
  rcases le_or_gt L R with hLR|hLR
  · obtain ⟨Φ,_,h1⟩ := hn.1
    obtain ⟨Ψ,g1,h2⟩ := (hj _ hm).1
    have f1 := h1 (PTree (one Q)) id B L hfit
    have f2 := h2 (PTree (one Q)) (Φ ∘ id) _ _ f1
    have f3 := hl (PTree (one Q)) (fun T => nodalLoss j f (widthScale n) (Ψ (Φ T))) _ _
      (fun T => cost_measurable _ _ 0 1 (nodal_clock j f _ hm).measurable _)
      (fun T => ⟨_,fun e he => (g1 (Φ T) e he).trans (by
        rw [div_le_iff₀ hm0]; rwa [div_le_iff₀ hβ,mul_comm] at hm'),fun ω => le_rfl⟩) f2
    have f4 := hmove L hL0 hLR
    unfold densityGain
    linarith
  · have := le_max_left (fixedRate Q*J f) 0
    linarith

/-- Some rule for trees attains the best price. -/
theorem sample_upper (hd : DenseCut Q) (hs : Small Q θ₁) (hf : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M) {θ : ℝ} (hθ : 0 < θ) (h : θ*M ≤ θ₁) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ B L, treePlan Q f n B L ∧
      L+B/(θ*widthScale n) ≤ fixedRate Q*J f-densityGain Q θ f+ε := by
  have := hf.prob
  set R := max (densityWorth Q θ f+ε) 0
  obtain ⟨e,he,hmove⟩ := small_move R (show 0 < ε/3 by positivity)
  obtain ⟨K,hK,hnod⟩ := nodal_moves Q hf he
  have hw := (worth_limit' hd hs hf hM hθ h).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (show 0 < ε/3 by positivity)))
  obtain ⟨j,hj,hj1,hj0⟩ := (hnod.and (hw.and (eventually_gt_atTop 0))).exists
  obtain ⟨hb,hS⟩ := level_small hs hf hM hθ h j
  obtain ⟨E,_,hup⟩ := nodal_upper hd hj0 hθ hb hS (show 0 < ε/3 by positivity)
  filter_upwards [sample_moves Q hf he,scale_top.eventually hup,
    scale_top.eventually (eventually_ge_atTop 1)] with n hn ⟨φ,B,L,hfit,hu⟩ hm
  have hm0 : 0 < widthScale n := by linarith
  have hL0 := hfit.risk_nonneg fun _ _ => cost_nonneg _ _ _ _ zero_lt_one
  have hB : 0 ≤ B/(θ*widthScale n) := div_nonneg hfit.info_nonneg (by positivity)
  obtain ⟨Φ,_,h1⟩ := (hj _ hm).2
  obtain ⟨Ψ,_,h2⟩ := hn.2
  have f1 := h1 (E → PTree (one Q)) φ B L hfit
  have f2 := h2 (E → PTree (one Q)) (Φ ∘ φ) _ _ f1
  refine ⟨B,_,Fit.trees (fun c => Ψ (Φ (φ c))) (sampleLoss_meas hf n) (sampleLoss_nonneg hf) f2,?_⟩
  have f4 := hmove L hL0 ((by linarith : L ≤ densityWorth Q θ f+ε).trans (le_max_left _ _))
  unfold densityGain
  linarith

/-- The prices of samples. -/
theorem sample_priced (hd : DenseCut Q) (hf : H1Density f) : ∃ θ₂, Priced (treePlan Q f)
    (fixedRate Q*J f) (fun θ => densityGain Q θ f) θ₂ (dof Q/(18*mu Q*tie Q)*J2 f) := by
  obtain ⟨θ₁,hs⟩ := exists_small hd
  obtain ⟨M,hM0,hM⟩ := exists_top hf
  have le {θ : ℝ} (h : θ ≤ θ₁/M) : θ*M ≤ θ₁ := (le_div_iff₀ hM0).mp h
  refine ⟨θ₁/M,div_pos hs.pos hM0,fun h h1 h2 => h.mono h1 h2,fun h => h.info_nonneg,
    fun θ h1 h2 ε hε => sample_lower hd hs hf hM h1 (le h2) hε,
    fun θ h1 h2 ε hε => sample_upper hd hs hf hM h1 (le h2) hε,
    fun θ h1 h2 => densityGain_nonneg hd hs hf hM h1 (le h2),?_,worth_small hd hs hf⟩
  have := mu_pos Q
  have : 0 < tie Q := by rw [tie_eq]; positivity
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_)
  have : 0 ≤ f x := by rw [← ext_eq (f := f) hx]; exact hf.dens.nonneg x
  positivity

/-- **The risk of a tree that does not depend on the sample.** -/
theorem risk_zero (hd : DenseCut Q) (hf : H1Density f) :
    treeRisk Q f 0 = 3*dof Q/(2*mu Q*tie Q)*∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ) := by
  obtain ⟨θ₂,h⟩ := sample_priced hd hf
  exact h.zero

/-- **What the first nats are worth.** -/
theorem risk_rate (hd : DenseCut Q) (hf : H1Density f) :
    Tendsto (fun r => (treeRisk Q f 0-treeRisk Q f r)/r^(2/3:ℝ)) (𝓝[>] 0) (𝓝 (3*(dof Q*
      (∫ x in (0:ℝ)..1, (f x)^(8/3:ℝ)*|deriv f x|^(2/3:ℝ))/(72*mu Q*tie Q))^(1/3:ℝ))) := by
  obtain ⟨θ₂,h⟩ := sample_priced hd hf
  have h0 : treeRisk Q f 0 = fixedRate Q*J f := h.zero
  have e : dof Q*J2 f/(72*mu Q*tie Q) = dof Q/(18*mu Q*tie Q)*J2 f/4 := by ring
  rw [h0]
  change Tendsto _ _ (𝓝 (3*(dof Q*J2 f/(72*mu Q*tie Q))^(1/3:ℝ)))
  rw [e]
  exact h.rate

theorem J2_pos (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : 0 < J2 f := by
  have h0 (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 ≤ f x := by
    rw [← ext_eq (f := f) (Ioc_subset_Icc_self hx)]; exact hf.dens.nonneg x
  have e : ∀ x ∈ Ioc (0:ℝ) 1, (f x)^(8/3:ℝ)*|deriv f x|^(2/3:ℝ) =
      weight (deriv f x) (ext f x)*ext f x^2 := fun x hx => by
    rw [weight,ext_eq (Ioc_subset_Icc_self hx),mul_rpow (abs_nonneg _) (h0 x hx),
      show (8/3:ℝ) = 2/3+(2:ℕ) by norm_num,rpow_add_natCast' (h0 x hx) (by norm_num)]
    ring
  have hi : IntervalIntegrable (fun x => weight (deriv f x) (ext f x)*ext f x^2) volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (weight_int hf)).mul_continuousOn (hf.dens.cont.pow 2).continuousOn
  have hw (x : ℝ) : 0 ≤ weight (deriv f x) (ext f x)*ext f x^2 :=
    mul_nonneg (weight_nonneg _ (hf.dens.nonneg _)) (sq_nonneg _)
  rw [J2,intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_fun measurableSet_Ioc e]
  refine (integral_nonneg hw).lt_of_ne fun h => (J_pos hf hne).ne' ?_
  have hz := (integral_eq_zero_iff_of_nonneg hw hi.1).mp h.symm
  change J f = 0
  rw [weight_total]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with x hx
  rcases mul_eq_zero.mp hx with h|h
  · exact h
  · rw [pow_eq_zero_iff two_ne_zero |>.mp h,weight_zero]; rfl

/-- If f is not uniform, the constant in `risk_rate` is positive. -/
theorem rate_pos (Q : Pattern) (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    0 < 3*(dof Q*(∫ x in (0:ℝ)..1, (f x)^(8/3:ℝ)*|deriv f x|^(2/3:ℝ))/
      (72*mu Q*tie Q))^(1/3:ℝ) := by
  have h1 := mu_pos Q
  have h2 : 0 < tie Q := by rw [tie_eq]; positivity
  have h3 : (0:ℝ) < dof Q := Nat.cast_pos.mpr (dof_pos Q)
  have h4 : 0 < ∫ x in (0:ℝ)..1, (f x)^(8/3:ℝ)*|deriv f x|^(2/3:ℝ) := J2_pos hf hne
  positivity

/-- Cutting always at 40 percent: a positive multiple of r^(2/3). -/
theorem forty_rate (hf : H1Density f) :
    Tendsto (fun r => (treeRisk forty f 0-treeRisk forty f r)/r^(2/3:ℝ)) (𝓝[>] 0)
      (𝓝 (3*(dof forty*(∫ x in (0:ℝ)..1, (f x)^(8/3:ℝ)*|deriv f x|^(2/3:ℝ))/
        (72*mu forty*tie forty))^(1/3:ℝ))) := risk_rate forty_dense hf

end OracleCount.OneCut
