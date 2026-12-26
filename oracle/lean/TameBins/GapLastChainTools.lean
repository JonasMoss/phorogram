module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib

/-!
# Analytic functions: primitives and solutions of equations

`analyticAt_primitive`: a primitive of a real analytic function is analytic. `solve`: the solution
`a` of `Ψ(a,x) = e` is analytic in `(e,x)`. `up_pos`: a function that crosses zero only upwards stays
positive.
-/

open Set Filter
open scoped Topology
@[expose] public section
namespace TameBins.Last.Chain

/-- A primitive of an analytic function is analytic. -/
theorem analyticAt_primitive {f F : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (hF : ∀ᶠ y in 𝓝 x, HasDerivAt F (f y) y) : AnalyticAt ℝ F x := by
  obtain ⟨p, r, hp⟩ := hf
  let c : ℕ → ℝ := fun n => p.coeff (n - 1) / n
  let q : FormalMultilinearSeries ℝ ℝ ℝ := .ofScalars ℝ c
  have hc (n : ℕ) : q.coeff n = c n := by simp [q]
  obtain ⟨ρ, h0, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ : 0 < ρ := by exact_mod_cast h0
  obtain ⟨C, hC, hb⟩ := p.norm_mul_pow_le_of_lt_radius (h1.trans_le hp.r_le)
  have hq : (ρ : ENNReal) ≤ q.radius := by
    refine q.le_radius_of_bound (C * ρ) fun n => ?_
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, hc]
    rcases n with - | n
    · simp only [c, Nat.cast_zero, div_zero, norm_zero, zero_mul]; positivity
    · have h2 := hb n
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef] at h2
      have h3 : ‖c (n + 1)‖ ≤ ‖p.coeff n‖ := by
        simp only [c, Nat.add_sub_cancel, norm_div]
        refine div_le_self (norm_nonneg _) ?_
        rw [Real.norm_natCast]; push_cast; linarith [n.cast_nonneg (α := ℝ)]
      calc ‖c (n + 1)‖ * (ρ : ℝ) ^ (n + 1) ≤ ‖p.coeff n‖ * (ρ : ℝ) ^ (n + 1) := by gcongr
        _ = ‖p.coeff n‖ * (ρ : ℝ) ^ n * ρ := by ring
        _ ≤ _ := by gcongr
  have hq0 : 0 < q.radius := lt_of_lt_of_le h0 hq
  have hG : AnalyticAt ℝ (fun y => q.sum (y - x)) x := by
    have : AnalyticAt ℝ q.sum (x - x) := by
      rw [sub_self]; exact (q.hasFPowerSeriesOnBall hq0).analyticAt
    exact this.comp (f := fun y => y - x) (analyticAt_id.sub analyticAt_const)
  have hd : ∀ᶠ y in 𝓝 x, HasDerivAt (fun y => q.sum (y - x)) (f y) y := by
    have hx0 : Tendsto (fun y : ℝ => ‖y - x‖ₑ) (𝓝 x) (𝓝 0) := by
      have : Continuous fun y : ℝ => ‖y - x‖ₑ := by fun_prop
      simpa using this.tendsto x
    filter_upwards [hx0.eventually (gt_mem_nhds h0)] with y hy'
    have h2 := (q.hasDerivAt_sum (hy'.trans_le hq)).comp_sub_const y x
    have h3 := hp.hasSum (y := y - x) (by simpa [edist_zero_right] using hy'.trans h1)
    refine h2.congr_deriv ?_
    rw [add_sub_cancel] at h3
    rw [← h3.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [hc, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp only [c, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (hF.and hd)
  have he : EqOn (fun y => F y - F x) (fun y => q.sum (y - x) - q.sum (x - x)) (Metric.ball x ε) :=
    Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball x ε).isPreconnected
      (fun y hy => ((h y hy).1.sub_const _).differentiableAt.differentiableWithinAt)
      (fun y hy => ((h y hy).2.sub_const _).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [((h y hy).1.sub_const _).deriv, ((h y hy).2.sub_const _).deriv])
      (Metric.mem_ball_self hε) (by simp)
  have hG' : AnalyticAt ℝ (fun y => q.sum (y - x) + (F x - q.sum (x - x))) x :=
    hG.add analyticAt_const
  refine hG'.congr ?_
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have := he hy
  simp only at this
  linarith

/-- **Solving an equation.** `g` gives the solution `a` of `Ψ(a,x) = e` as a function of `(e,x)`. -/
theorem solve {Ψ : ℝ × ℝ → ℝ} {a x d : ℝ} (h : AnalyticAt ℝ Ψ (a, x))
    (hd : HasDerivAt (fun t => Ψ (t, x)) d a) (h0 : d ≠ 0) :
    ∃ g : ℝ × ℝ → ℝ, AnalyticAt ℝ g (Ψ (a, x), x) ∧ g (Ψ (a, x), x) = a ∧
      ∀ᶠ z in 𝓝 (Ψ (a, x), x), Ψ (g z, z.2) = z.1 := by
  let M : ℝ × ℝ → ℝ × ℝ := fun z => (Ψ z, z.2)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (fderiv ℝ Ψ (a, x)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hM : AnalyticAt ℝ M (a, x) := h.prod analyticAt_snd
  have hL : HasFDerivAt M L (a, x) := h.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  have e1 : fderiv ℝ Ψ (a, x) (1, 0) = d := by
    have h1 : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : ℝ)) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a x)
    exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt a h1).unique hd
  have hinj : Function.Injective (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨u, v⟩ huv => ?_
    have h2 : (fderiv ℝ Ψ (a, x) (u, v), v) = (0 : ℝ × ℝ) := huv
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have h4 : v = 0 := h4
    subst h4
    have h5 : ((u, 0) : ℝ × ℝ) = u • ((1, 0) : ℝ × ℝ) := by simp
    rw [h5, map_smul, e1, smul_eq_mul] at h3
    have : u = 0 := (mul_eq_zero.1 h3).resolve_right h0
    simp [this]
  let L' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hinj).toContinuousLinearEquiv
  have hL' : HasFDerivAt M (L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a, x) := by
    have : (L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L := by ext <;> rfl
    rwa [this]
  have hc : ContDiffAt ℝ ⊤ M (a, x) := hM.contDiffAt
  have ht : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := hc.to_localInverse hL' ht
  have h6 : ∀ᶠ z in 𝓝 (M (a, x)), M (hc.localInverse hL' ht z) = z :=
    (hc.hasStrictFDerivAt hL' ht).eventually_right_inverse
  refine ⟨fun z => (hc.localInverse hL' ht z).1, (analyticAt_fst.comp hi.analyticAt),
    by change (hc.localInverse hL' ht (M (a, x))).1 = a
       rw [hc.localInverse_apply_image hL' ht], ?_⟩
  filter_upwards [h6] with z hz
  have e2 : (hc.localInverse hL' ht z).2 = z.2 := (Prod.ext_iff.1 hz).2
  have e3 : Ψ (hc.localInverse hL' ht z) = z.1 := (Prod.ext_iff.1 hz).1
  rw [← e2]
  exact e3

/-- A function that crosses zero only upwards stays positive. -/
theorem up_pos {N N' : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hN : ∀ x ∈ Icc s t, HasDerivAt N (N' x) x)
    (h : ∀ x ∈ Icc s t, N x = 0 → 0 < N' x) (h0 : 0 ≤ N s) : 0 < N t := by
  have h1 : ∀ x ∈ Icc s t, 0 ≤ N x := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => 0) (f' := fun _ => 0)
      continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) h0
      (fun x hx => (hN x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hN x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      fun x hx he => h x (Ico_subset_Icc_self hx) he.symm
  refine (h1 t (right_mem_Icc.2 hst.le)).lt_of_ne' fun he => ?_
  have ht := right_mem_Icc.2 hst.le
  have h2 := h t ht he
  have h3 := (hN t ht).tendsto_slope
  have h4 : ∀ᶠ y in 𝓝[<] t, 0 < slope N t y :=
    (h3.mono_left (nhdsWithin_mono t (s := Iio t) (t := {t}ᶜ) fun y hy => ne_of_lt hy)).eventually (lt_mem_nhds h2)
  obtain ⟨y, hy, hy1, hy2⟩ := (h4.and (Ioo_mem_nhdsLT hst)).exists
  rw [slope_def_field, he, sub_zero] at hy
  have := h1 y ⟨hy1.le, hy2.le⟩
  exact absurd hy (not_lt.2 (div_nonpos_of_nonneg_of_nonpos this (sub_nonpos.2 hy2.le)))

end TameBins.Last.Chain
