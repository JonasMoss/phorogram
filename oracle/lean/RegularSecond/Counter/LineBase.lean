module
public import RegularSecond.Counter.LineDefs

/-! # A smooth starting density and zero-mass increments on its affine patch -/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineValues

private theorem smooth_of_deriv {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hc : ContDiff ℝ ∞ g') (hz : ∀ x ∉ Icc (0:ℝ) 1, g x = 0) : Smooth g g' := by
  have h0 := LineValues.deriv_zero hd hz
  have hk : HasCompactSupport g' := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun x hx => by
      by_contra h
      exact hx (h0 x h)
  obtain ⟨L,hL⟩ := hc.lipschitzWith_of_hasCompactSupport hk (by simp)
  refine ⟨hd, ⟨L, L.2, fun x y => ?_⟩, 1, one_pos, fun x hx => h0 x ?_⟩
  · have := hL.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq] at this
  · exact fun h => (not_le.mpr hx) ((abs_of_nonneg h.1).trans_le h.2)

/-- Normalize a cut-off linear function without changing its slope-to-height
ratio on the interval that contains all the perturbations. -/
theorem exists_base : ∃ (g g' : ℝ → ℝ) (A : ℝ), Smooth g g' ∧ 0 < A ∧
    (∀ x ∈ Icc (1/4:ℝ) (1/2), g' x = -A ∧ A ≤ g x) ∧ (∀ x, 0 ≤ g x) ∧
    (∀ x ∉ Icc (0:ℝ) 1, g x = 0) ∧ (∫ x, g x) = 1 := by
  let b : ContDiffBump (1/2:ℝ) := ⟨1/3, 1/2, by norm_num, by norm_num⟩
  let u (x : ℝ) := (2-x)*b x
  have hc : ContDiff ℝ ∞ u :=
    (contDiff_const.sub contDiff_id).mul b.contDiff
  have hz (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : u x = 0 := by
    have h : b x = 0 := by
      apply b.zero_of_le_dist
      change 1/2 ≤ _
      rw [Real.dist_eq]
      by_contra he
      obtain ⟨h₁,h₂⟩ := abs_lt.mp (not_le.mp he)
      exact hx ⟨by linarith, by linarith⟩
    simp [u, h]
  have hu (x : ℝ) : 0 ≤ u x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact mul_nonneg (by linarith [hx.2]) b.nonneg
    · exact (hz x hx).ge
  have hs : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun x hx => by
      by_contra h
      exact hx (hz x h)
  have hi : 0 < ∫ x, u x := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1/2) hc.continuous hs hu
    have h : b (1/2) = 1 := b.eventuallyEq_one.eq_of_nhds
    norm_num [u, h]
  let A := (∫ x, u x)⁻¹
  have ha : 0 < A := inv_pos.mpr hi
  let g (x : ℝ) := A * u x
  have cg : ContDiff ℝ ∞ g := contDiff_const.mul hc
  have zg (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : g x = 0 := by simp [g, hz x hx]
  refine ⟨g, deriv g, A, smooth_of_deriv (fun x => (cg.differentiable (by simp) x).hasDerivAt)
    (contDiff_infty_iff_deriv.mp cg).2 zg, ha, ?_, fun x => mul_nonneg ha.le (hu x), zg, ?_⟩
  · intro x hx
    have he : (b : ℝ → ℝ) =ᶠ[𝓝 x] 1 := by
      apply b.eventuallyEq_one_of_mem_ball
      rw [Metric.mem_ball, Real.dist_eq]
      change |x - 1/2| < 1/3
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hd : HasDerivAt g (-A) x := by
      have h : HasDerivAt (fun y : ℝ => A * (2-y)) (-A) x := by
        simpa using ((hasDerivAt_id x).const_sub 2).const_mul A
      apply h.congr_of_eventuallyEq
      filter_upwards [he] with y hy
      change b y = 1 at hy
      simp [g, u, hy]
    refine ⟨hd.deriv, ?_⟩
    have h : b x = 1 := he.eq_of_nhds
    rw [show g x = A * (2-x) by simp [g,u,h]]
    exact le_mul_of_one_le_right ha.le (by linarith [hx.2])
  · rw [show g = fun x => A * u x from rfl, integral_const_mul]
    exact inv_mul_cancel₀ hi.ne'

theorem exists_bump : ∃ ψ : ℝ → ℝ, Bump ψ := by
  obtain ⟨ψ,hψ,hz,hp⟩ := LineValues.exists_bump (show (0:ℝ) < 1 from one_pos)
  refine ⟨fun x => ψ x ^ 2, hψ.pow 2, ?_, fun x => sq_nonneg _, hp⟩
  exact fun x hx => by rw [hz x hx]; norm_num

/-- The wave is the derivative of a compactly supported primitive, even at
frequency zero. This ensures that each stage preserves total mass. -/
theorem Bump.facts {ψ : ℝ → ℝ} (hb : Bump ψ) (N : ℕ) :
    Smooth (inc ψ N) (incD ψ N) ∧ (∫ x, inc ψ N x) = 0 ∧
    ∀ x ∉ Icc (1/4:ℝ) (1/2), inc ψ N x = 0 ∧ incD ψ N x = 0 := by
  have c0 := hb.smooth
  have c1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp c0).2
  have c2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp c1).2
  have d0 (x : ℝ) : HasDerivAt ψ (deriv ψ x) x := (c0.differentiable (by simp) x).hasDerivAt
  have d1 (x : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x :=
    (c1.differentiable (by simp) x).hasDerivAt
  have z1 := LineValues.deriv_zero d0 hb.supp
  have hi (x : ℝ) (hx : x ∉ Icc (1/4:ℝ) (1/2)) : inc ψ N x = 0 := by
    simp [inc, waveR, hb.supp x hx, z1 x hx]
  have hsub : Icc (1/4:ℝ) (1/2) ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  let w := π * ↑(2*N)
  have e1 (x : ℝ) : HasDerivAt (fun x : ℝ => w * x) w x := by
    simpa using (hasDerivAt_id x).const_mul w
  have dp (x : ℝ) : HasDerivAt (wave (coeff N) ψ (2*N)) (inc ψ N x) x := by
    exact (((d0 x).const_mul (coeff N)).mul (e1 x).cos).congr_deriv
      (by unfold inc waveR w; ring)
  have di (x : ℝ) : HasDerivAt (inc ψ N) (incD ψ N x) x := by
    exact ((((d1 x).mul (e1 x).cos).sub (((d0 x).mul (e1 x).sin).const_mul w)).const_mul
      (coeff N)).congr_deriv (by unfold incD waveR' w; ring)
  have hs := smooth_of_deriv di (by unfold incD waveR'; fun_prop)
    (fun x hx => hi x (fun h => hx (hsub h)))
  have far (x : ℝ) (hx : 1 < |x|) : x ∉ Icc (1/4:ℝ) (1/2) := fun h =>
    (not_le.mpr hx) ((abs_of_nonneg (hsub h).1).trans_le (hsub h).2)
  exact ⟨hs, mean_zero dp hs.cont
    (fun x hx => by simp [wave, hb.supp x (far x hx)]) (fun x hx => hi x (far x hx)),
    fun x hx => ⟨hi x hx, LineValues.deriv_zero di hi x hx⟩⟩

end OracleCount.RegularSecond.Counter
