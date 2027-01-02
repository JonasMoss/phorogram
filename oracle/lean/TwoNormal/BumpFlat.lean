module

public import TwoNormal.BumpScale
import TameBins.GapPieces
import Mathlib.Tactic

/-!
# The density with bumps

For large `n` each bump lies inside of its flat interval (`Ready`). So the density with bumps is `h`
off the bumps, and a constant times one plus a bump in each flat interval (`on_flat`). It is a twin
of `h` (`Ready.twin`).
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal.Bump
open TameBins CantorBins

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {x : ℝ}

/-- A flat interval of a continuous density: the density is constant up to the ends. -/
theorem flat_level (hh : Level h) (hJ : Flats h J) (k : Fin K) : sInf (J k) < sSup (J k) ∧
    J k = Ioo (sInf (J k)) (sSup (J k)) ∧ ∀ x ∈ shut (J k), x ∈ Icc (0 : ℝ) 1 ∧
      h x = h (mid (J k)) := by
  obtain ⟨-, -, h1, h2, -⟩ := (hJ.flat k).shape hh.shape.density
  obtain ⟨c, hc, hE⟩ := (hJ.flat k).const
  have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ h ⁻¹' {c}) :=
    hh.cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have h3 : J k ⊆ Icc (0 : ℝ) 1 ∩ h ⁻¹' {c} := by
    intro x hx
    rw [← hcl.closure_eq, mem_closure_iff_nhds]
    intro t ht
    obtain ⟨y, hy, hy'⟩ := ((infinite_of_mem_nhds x (Filter.inter_mem ht
      ((hJ.flat k).isOpen.mem_nhds hx))).sdiff hE).nonempty
    have h4 : h y = c := by
      by_contra h4
      exact hy' ⟨hy.2, h4⟩
    refine ⟨y, hy.1, ?_, h4⟩
    by_contra h5
    exact hc.ne' (h4 ▸ hh.domain.support y h5)
  have h4 : shut (J k) ⊆ Icc (0 : ℝ) 1 ∩ h ⁻¹' {c} := by
    have := closure_minimal h3 hcl
    rwa [h2, closure_Ioo h1.ne] at this
  have h5 : mid (J k) ∈ shut (J k) := by
    unfold mid shut; constructor <;> linarith
  exact ⟨h1, h2, fun x hx => ⟨(h4 hx).1, (h4 hx).2.trans (h4 h5).2.symm⟩⟩

/-- The height of a flat interval. -/
theorem height (hh : Level h) (hJ : Flats h J) (k : Fin K) : 1 / 2 ≤ h (mid (J k)) := by
  obtain ⟨h1, -, h3⟩ := flat_level hh hJ k
  exact hh.low _ (h3 _ ⟨by unfold mid; linarith, by unfold mid; linarith⟩).1

theorem real_int {f : ℝ → ℝ} (hf : Density f) {S : Set ℝ} (hS : MeasurableSet S) :
    (law f).real S = ∫ x in S, f x := hf.real_eq hS

/-- The probability of a flat interval. -/
theorem mass (hh : Level h) (hJ : Flats h J) (k : Fin K) :
    (law h).real (J k) = h (mid (J k)) * (sSup (J k) - sInf (J k)) := by
  obtain ⟨h1, h2, h3⟩ := flat_level hh hJ k
  rw [real_int hh.shape.density (hJ.flat k).isOpen.measurableSet,
    setIntegral_congr_fun (g := fun _ => h (mid (J k))) (hJ.flat k).isOpen.measurableSet
      fun x hx => (h3 x (by rw [h2] at hx; exact Ioo_subset_Icc_self hx)).2]
  have h4 : volume.real (J k) = sSup (J k) - sInf (J k) := by
    conv_lhs => rw [h2]
    exact Real.volume_real_Ioo_of_le h1.le
  rw [setIntegral_const, h4, smul_eq_mul, mul_comm]

/-- The closure of the bump in `J k`. -/
def spot (h : ℝ → ℝ) (J : Fin K → Set ℝ) (n : ℕ) (k : Fin K) : Set ℝ :=
  Icc (mid (J k)) (mid (J k) + 1 / (h (mid (J k)) / θ n))

/-- `n` is large: the bumps lie in the flat intervals and are low. -/
structure Ready (h : ℝ → ℝ) (J : Fin K → Set ℝ) (n : ℕ) : Prop where
  one : 1 < n
  θ_pos : 0 < θ n
  room : ∀ k, mid (J k) + 1 / (h (mid (J k)) / θ n) < sSup (J k)
  small : ∀ x, |bumpSum h J n x| ≤ 1 / 4

theorem ready (hh : Level h) (hJ : Flats h J) : ∀ᶠ n in atTop, Ready h J n := by
  have h1 : Tendsto (fun n : ℕ => θ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (h1.inv_tendsto_atTop).congr fun n => (one_div _).symm
  have h2 : ∀ᶠ n in atTop, ∀ k, mid (J k) + 1 / (h (mid (J k)) / θ n) < sSup (J k) :=
    eventually_all.2 fun k => by
      have h2 : Tendsto (fun n : ℕ => mid (J k) + 1 / (h (mid (J k)) / θ n)) atTop
          (𝓝 (mid (J k))) := by
        simp only [one_div_div]
        simpa using (h1.div_const (h (mid (J k)))).const_add (mid (J k))
      refine h2.eventually_lt_const ?_
      have := (flat_level hh hJ k).1
      unfold mid; linarith
  filter_upwards [h2, bumpSum_small h J 0 (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_gt_atTop 1] with n h2 h3 h4
  have h5 : 0 < Real.log n := Real.log_pos (by exact_mod_cast h4)
  exact ⟨h4, by unfold θ; positivity, h2, fun x => by simpa using h3 x⟩

namespace Ready

theorem rate_pos (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K) :
    0 < h (mid (J k)) / θ n :=
  div_pos (by linarith [height hh hJ k]) R.θ_pos

theorem spot_sub (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K) :
    spot h J n k ⊆ J k := by
  obtain ⟨h1, h2, -⟩ := flat_level hh hJ k
  intro x hx
  rw [h2]
  have := hx.1
  exact ⟨by unfold mid at this; linarith, hx.2.trans_lt (R.room k)⟩

theorem term_zero (R : Ready h J n) (hh : Level h) (hJ : Flats h J) {k : Fin K}
    (hx : x ∉ spot h J n k) : at' (mid (J k)) (h (mid (J k)) / θ n) x = 0 :=
  at_zero (R.rate_pos hh hJ k) fun h => hx (Ioo_subset_Icc_self h)

/-- Off the bumps nothing changes. -/
theorem off (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (hx : ∀ k, x ∉ spot h J n k) :
    bumped h J n x = h x := by
  rw [bumped, bumpSum_eq, Finset.sum_eq_zero fun k _ => by rw [R.term_zero hh hJ (hx k), mul_zero],
    add_zero]

theorem sum_on (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K)
    (hx : x ∈ shut (J k)) : bumpSum h J n x =
      h (mid (J k)) / √(n * θ n) * at' (mid (J k)) (h (mid (J k)) / θ n) x := by
  rw [bumpSum_eq, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)]
  rw [R.term_zero hh hJ fun h1 => ?_, mul_zero]
  exact disjoint_left.1 (Agree.flat_apart hh.shape.density hJ hj) (R.spot_sub hh hJ j h1) hx

/-- **In a flat interval** the density is a constant times one plus a bump. -/
theorem on_flat (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K)
    (hx : x ∈ shut (J k)) : bumped h J n x = h (mid (J k)) *
      (1 + at' (mid (J k)) (h (mid (J k)) / θ n) x / √(n * θ n)) := by
  rw [bumped, R.sum_on hh hJ k hx, ((flat_level hh hJ k).2.2 x hx).2]
  ring

theorem integrable_sum (R : Ready h J n) (hh : Level h) (hJ : Flats h J) :
    Integrable (bumpSum h J n) := by
  refine (bumpSum_smooth h J n).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc (K := Icc 0 1) fun x hx => ?_)
  have h1 := R.off hh hJ (x := x) fun k hk => hx ((flat_level hh hJ k).2.2 x (by
    have := R.spot_sub hh hJ k hk
    rw [(flat_level hh hJ k).2.1] at this
    exact Ioo_subset_Icc_self this)).1
  rw [bumped] at h1
  linarith

/-- The bumps have the integral 0. -/
theorem integral_sum (R : Ready h J n) (hh : Level h) (hJ : Flats h J) :
    ∫ x, bumpSum h J n x = 0 := by
  have hc (k : Fin K) : Integrable fun x =>
      h (mid (J k)) / √(n * θ n) * at' (mid (J k)) (h (mid (J k)) / θ n) x := by
    refine (((smooth_at _ _).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := spot h J n k) isCompact_Icc fun x hx =>
        R.term_zero hh hJ hx))).const_mul _
  simp only [bumpSum_eq]
  rw [integral_finsetSum _ fun k _ => hc k]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, ← setIntegral_univ, at_integral (R.rate_pos hh hJ k) (subset_univ _),
    mul_zero]

theorem pos (R : Ready h J n) (hh : Level h) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 / 4 ≤ bumped h J n x := by
  have := hh.low x hx
  have := abs_le.1 (R.small x)
  unfold bumped; linarith

theorem outside (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (hx : x ∉ Icc (0 : ℝ) 1) :
    bumped h J n x = 0 := by
  rw [R.off hh hJ fun k hk => hx ((flat_level hh hJ k).2.2 x (by
    have := R.spot_sub hh hJ k hk
    rw [(flat_level hh hJ k).2.1] at this
    exact Ioo_subset_Icc_self this)).1]
  exact hh.domain.support x hx

/-- **The density with bumps is a twin of `h`.** -/
theorem twin (R : Ready h J n) (hh : Level h) (hJ : Flats h J) : Twin h J (bumped h J n) := by
  have hd := hh.shape.density
  have hi := R.integrable_sum hh hJ
  have hD : Density (bumped h J n) := by
    refine ⟨hd.meas.add (bumpSum_smooth h J n).continuous.measurable, fun x => ?_,
      hd.integrable.add hi, ?_⟩
    · by_cases hx : x ∈ Icc (0 : ℝ) 1
      · linarith [R.pos (J := J) hh hx]
      · exact (R.outside hh hJ hx).ge
    · simp only [bumped]
      rw [integral_add hd.integrable hi, R.integral_sum hh hJ, hd.total, add_zero]
  refine ⟨hD, ⟨hh.domain.closed, hh.domain.interval, fun x => R.outside hh hJ⟩, fun x hx =>
    R.off hh hJ fun k hk => hx k (R.spot_sub hh hJ k hk), fun k => ?_⟩
  have hm := (hJ.flat k).isOpen.measurableSet
  rw [real_int hD hm, real_int hd hm]
  simp only [bumped]
  rw [integral_add hd.integrable.integrableOn hi.integrableOn,
    setIntegral_congr_fun hm fun x hx => R.sum_on hh hJ k (by
      rw [(flat_level hh hJ k).2.1] at hx; exact Ioo_subset_Icc_self hx),
    integral_const_mul, at_integral (R.rate_pos hh hJ k)
      (Ioo_subset_Icc_self.trans (R.spot_sub hh hJ k)), mul_zero, add_zero]

end Ready

end TwoNormal.Bump
