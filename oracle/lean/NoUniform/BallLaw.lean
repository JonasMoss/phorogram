module

public import NoUniform.BallFamily
import Mathlib.Tactic

/-! # The product laws over a base density

Each member of the family has a density with respect to the base law. It lies between 1/2 and 2,
also where the base density vanishes. So the two signs at one place have common mass on every
event that is likely for one of them. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open GeneralPilot

variable {M n : ℕ} {f₁ : ℝ → ℝ} {lo r k A D b l t : ℝ} {σ : Fin M → Bool} {j : Fin M}

/-- The density of a member with respect to the base law. -/
def rel (f₁ : ℝ → ℝ) (lo r A D b l : ℝ) (σ : Fin M → Bool) (t : ℝ) : ℝ :=
  1 + bumps (lo+r) A D b l σ t / f₁ t

theorem Fits.rel_mul (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) (t : ℝ) :
    f₁ t * rel f₁ lo r A D b l σ t = ball f₁ lo r A D b l σ t := by
  unfold rel ball
  by_cases h : bumps (lo+r) A D b l σ t = 0
  · rw [h]; ring
  · have := F.low t (G.bumps_ne F h)
    have : f₁ t ≠ 0 := by positivity
    field_simp

theorem Fits.rel_mem (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) (t : ℝ) :
    1/2 ≤ rel f₁ lo r A D b l σ t ∧ rel f₁ lo r A D b l σ t ≤ 2 := by
  unfold rel
  by_cases h : bumps (lo+r) A D b l σ t = 0
  · rw [h, zero_div]; norm_num
  · have h1 := F.low t (G.bumps_ne F h)
    have h2 := abs_le.mp (G.bumps_abs (lo+r) σ t)
    have h3 := G.good.l1
    have h4 : |bumps (lo+r) A D b l σ t / f₁ t| ≤ 1/2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < f₁ t), div_le_iff₀ (by linarith), abs_le]
      constructor <;> linarith
    have := abs_le.mp h4
    constructor <;> linarith

theorem Fits.rel_meas (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    Measurable (rel f₁ lo r A D b l σ) :=
  ((G.bumps_lip (lo+r) σ).continuous.measurable.div F.dens.cont.measurable).const_add 1

/-- The law of a member. -/
theorem Fits.law (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    densLaw (ball f₁ lo r A D b l σ) =
      (densLaw f₁).withDensity fun x => ENNReal.ofReal (rel f₁ lo r A D b l σ x) := by
  rw [densLaw, densLaw, ← withDensity_mul _ F.dens.cont.measurable.ennreal_ofReal
    (G.rel_meas F σ).ennreal_ofReal]
  congr 1; funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (F.dens.nonneg x), G.rel_mul F]

/-- Integrals under the base law. -/
theorem Flat.integral (F : Flat f₁ lo r b k) (g : ℝ → ℝ) :
    ∫ x, g x ∂densLaw f₁ = ∫ x in (0:ℝ)..1, f₁ x * g x := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul
    F.dens.cont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one]
  simp only [ENNReal.toReal_ofReal (F.dens.nonneg _), smul_eq_mul]

theorem Fits.rel_int (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    ∫ x, rel f₁ lo r A D b l σ x ∂densLaw f₁ = 1 := by
  rw [F.integral]; simp only [G.rel_mul F]; exact (G.ball_h1 F σ).1.mass

/-- The product density of a member with respect to the base law. -/
def wt (f₁ : ℝ → ℝ) (lo r A D b l : ℝ) (σ : Fin M → Bool) (X : Fin n → ℝ) : ℝ :=
  NoUniform.dens (rel f₁ lo r A D b l σ) X

theorem Fits.wt_meas (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    Measurable (wt (n := n) f₁ lo r A D b l σ) := dens_meas (G.rel_meas F σ)

theorem Fits.wt_pos (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool)
    (X : Fin n → ℝ) : 0 < wt f₁ lo r A D b l σ X :=
  dens_pos (fun x => by linarith [(G.rel_mem F σ x).1]) X

theorem Fits.wt_int (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    Integrable (wt f₁ lo r A D b l σ) (sampleLaw f₁ n) := by
  have := F.dens.prob
  exact dens_int (G.rel_meas F σ) (fun x => by linarith [(G.rel_mem F σ x).1])
    fun x => (G.rel_mem F σ x).2

theorem Fits.law_wt (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    sampleLaw (ball f₁ lo r A D b l σ) n =
      (sampleLaw f₁ n).withDensity fun X => ENNReal.ofReal (wt f₁ lo r A D b l σ X) := by
  have := F.dens.prob
  rw [sampleLaw, G.law F]
  exact iid_density (G.rel_meas F σ) (fun x => by linarith [(G.rel_mem F σ x).1])
    fun x => (G.rel_mem F σ x).2

theorem Fits.ae_law (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool)
    {p : (Fin n → ℝ) → Prop} :
    (∀ᵐ X ∂sampleLaw (ball f₁ lo r A D b l σ) n, p X) ↔ ∀ᵐ X ∂sampleLaw f₁ n, p X := by
  rw [G.law_wt F, ae_withDensity_iff (G.wt_meas F σ).ennreal_ofReal]
  refine eventually_congr (Eventually.of_forall fun X => ?_)
  simp [G.wt_pos F σ X]

theorem Fits.integral_law (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool)
    (g : (Fin n → ℝ) → ℝ) : ∫ X, g X ∂sampleLaw (ball f₁ lo r A D b l σ) n =
      ∫ X, wt f₁ lo r A D b l σ X * g X ∂sampleLaw f₁ n := by
  rw [G.law_wt F, integral_withDensity_eq_integral_toReal_smul (G.wt_meas F σ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (G.wt_pos F σ _).le, smul_eq_mul]

theorem Fits.integrable_law (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool)
    {g : (Fin n → ℝ) → ℝ} : Integrable g (sampleLaw (ball f₁ lo r A D b l σ) n) ↔
      Integrable (fun X => wt f₁ lo r A D b l σ X * g X) (sampleLaw f₁ n) := by
  rw [G.law_wt F, integrable_withDensity_iff_integrable_smul' (G.wt_meas F σ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (G.wt_pos F σ _).le, smul_eq_mul]

/-- The squared distance of two members that differ in one sign, under the base law. -/
theorem Fits.flip_dist (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool)
    (j : Fin M) : ∫ x, (rel f₁ lo r A D b l σ x - rel f₁ lo r A D b l (flip j σ) x)^2 ∂densLaw f₁ ≤
      2*(48/5*A^2*(b^2*l^3)) := by
  have hl := G.good.l0
  set x := lo + r + pt D l j with hxd
  let g (u : ℝ) : ℝ := 4*A^2*b^2*l^2*bump u^2
  have h1 (t : ℝ) : (bumps (lo+r) A D b l σ t - bumps (lo+r) A D b l (flip j σ) t)^2 =
      g ((t - x)/l) := by
    have e : signed bump D l σ (t-(lo+r)) - signed bump D l (flip j σ) (t-(lo+r)) =
        2*sg (σ j)*bump ((t - x)/l) := by
      rw [signed, signed, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · rw [flip_same, sg_flip, sub_sub]; ring
      · intro i _ hi; rw [flip_ne hi, sub_self]
      · simp
    have e2 : sg (σ j)^2 = 1 := by rw [← sq_abs, sg_abs, one_pow]
    rw [bumps, bumps, ← mul_sub, e]
    linear_combination (4*A^2*b^2*l^2*bump ((t - x)/l)^2)*e2
  have hg : Continuous g := by unfold g; fun_prop
  have hb (σ : Fin M → Bool) := (G.bumps_lip (lo+r) σ).continuous
  have h2 : ∫ t in (0:ℝ)..1, g ((t-x)/l) = 48/5*A^2*(b^2*l^3) := by
    have h2 := int_scale g hl x (-x/l) ((1 - x)/l)
    have hx := pt_nonneg G.good.D0 hl j
    have hx1 := G.pt_le j
    have hx2 := mul_le_mul_of_nonneg_right G.good.D2 hl.le
    have hx3 := F.lo0
    have hx4 := F.r0
    have hx5 := F.hi1
    rw [show x + -x/l*l = 0 by field_simp; ring, show x + (1 - x)/l*l = 1 by field_simp; ring,
      intervalIntegral.integral_const_mul (a := -x/l), int_bump_out
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)
        ((le_div_iff₀ hl).mpr (by linarith))] at h2
    rw [h2]; ring
  have key (t : ℝ) : f₁ t * (rel f₁ lo r A D b l σ t - rel f₁ lo r A D b l (flip j σ) t)^2 ≤
      2*g ((t-x)/l) := by
    rw [← h1, rel, rel, add_sub_add_left_eq_sub, ← sub_div]
    by_cases h : bumps (lo+r) A D b l σ t - bumps (lo+r) A D b l (flip j σ) t = 0
    · rw [h]; simp
    · have h3 : t ∈ Icc lo (lo+4*r) := by
        by_contra h4
        refine h ?_
        rw [not_not.mp fun h => h4 (G.bumps_ne F h), not_not.mp fun h => h4 (G.bumps_ne F h),
          sub_self]
      have h5 := F.low t h3
      have h6 : 0 < f₁ t := by linarith
      rw [div_pow, show ∀ u : ℝ, f₁ t * (u/f₁ t^2) = u/f₁ t from fun u => by field_simp,
        div_le_iff₀ h6]
      nlinarith [sq_nonneg (bumps (lo+r) A D b l σ t - bumps (lo+r) A D b l (flip j σ) t)]
  rw [F.integral, ← h2, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (F.dens.nonneg t)
    (sq_nonneg _)) ?_ (ae_of_all _ key)
  exact ((Continuous.intervalIntegrable (u := fun t => 2*g ((t-x)/l)) (by fun_prop) 0 1).1)

/-- Common mass of the two signs on an event that is likely for one of them. -/
theorem Fits.likely (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (hn : n*(b^2*l^3) = 1)
    (σ : Fin M → Bool) (j : Fin M) {H : Set (Fin n → ℝ)} (hm : MeasurableSet H)
    (hH : 1/2 ≤ (sampleLaw (ball f₁ lo r A D b l σ) n).real H) :
    1/(4*(1+Real.exp (2*(96/5*A^2)))) ≤
      ∫ X in H, min (wt f₁ lo r A D b l σ X) (wt f₁ lo r A D b l (flip j σ) X)
        ∂sampleLaw f₁ n := by
  have := F.dens.prob
  refine overlap (μ := densLaw f₁) (G.rel_meas F _) (G.rel_meas F _)
    (fun x => (G.rel_mem F _ x).1) (fun x => (G.rel_mem F _ x).2) (fun x => (G.rel_mem F _ x).1)
    (fun x => (G.rel_mem F _ x).2) (G.rel_int F _) (G.rel_int F _) ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (G.flip_dist F σ j) (Nat.cast_nonneg n)).trans_eq ?_
    linear_combination (96/5*A^2)*hn
  · refine hH.trans_eq ?_
    rw [measureReal_def, G.law_wt F, withDensity_apply _ hm,
      ← ofReal_integral_eq_lintegral_ofReal (G.wt_int F σ).integrableOn
        (ae_of_all _ fun X => (G.wt_pos F σ X).le),
      ENNReal.toReal_ofReal (integral_nonneg fun X => (G.wt_pos F σ X).le)]
    rfl

end OracleCount.NoUniform
