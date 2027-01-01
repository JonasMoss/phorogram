module

public import TwoNormal.BumpFlat
import TameBins.ExampleCriteria
import TameBins.FlatWindow
import Mathlib.Tactic

/-!
# The bumps are harmless

`bumped_all` is the statement `TwoNormal.Bumped`. The density with bumps is `h` near each point off
the bumps, and it is positive and smooth near the other points. So its order has the same limits.
The pieces of `h`, cut at the ends of the flat intervals and of the bumps, and at the places where
one of the first two derivatives of a bump is zero, are the pieces of the density with bumps. Their
number does not depend on `n`.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open TameBins.FlatPiece (Restricts)
open OracleCount (uniformLaw)
namespace Bump

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {x : ℝ}

theorem shut_mem (hh : Level h) (hJ : Flats h J) {k : Fin K} (hx : x ∈ J k) : x ∈ shut (J k) := by
  rw [(flat_level hh hJ k).2.1] at hx; exact Ioo_subset_Icc_self hx

namespace Ready

theorem root_pos (R : Ready h J n) : 0 < √(n * θ n) := by
  have : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans R.one)
  have := R.θ_pos
  positivity

/-- In a flat interval the density is positive and smooth. -/
theorem smooth (R : Ready h J n) (hh : Level h) (hJ : Flats h J) {k : Fin K} (hx : x ∈ J k) :
    ContDiffAt ℝ 2 (bumped h J n) x := by
  have h1 : ContDiffAt ℝ 2 (fun x => h (mid (J k)) *
      (1 + at' (mid (J k)) (h (mid (J k)) / θ n) x / √(n * θ n))) x :=
    (contDiff_const.mul (contDiff_const.add (((smooth_at _ _).of_le
      (WithTop.coe_le_coe.2 le_top)).div_const _))).contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(hJ.flat k).isOpen.mem_nhds hx] with y hy
    using R.on_flat hh hJ k (shut_mem hh hJ hy)

/-- Near each point the density is `h`, or it is positive and smooth. -/
theorem near (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (z : ℝ) :
    bumped h J n =ᶠ[𝓝 z] h ∨ ContDiffAt ℝ 2 (bumped h J n) z ∧ 0 < bumped h J n z := by
  by_cases hz : ∃ k, z ∈ spot h J n k
  · obtain ⟨k, hk⟩ := hz
    have h1 := R.spot_sub hh hJ k hk
    refine .inr ⟨R.smooth hh hJ h1, ?_⟩
    linarith [R.pos (J := J) hh ((flat_level hh hJ k).2.2 z (shut_mem hh hJ h1)).1]
  · push Not at hz
    have hc : IsClosed (⋃ k, spot h J n k) := isClosed_iUnion_of_finite fun k => isClosed_Icc
    refine .inl ?_
    filter_upwards [hc.isOpen_compl.mem_nhds (by simpa using hz)] with y hy
    exact R.off hh hJ (by simpa using hy)

theorem order_lim (R : Ready h J n) (hh : Level h) (hJ : Flats h J) {l : Filter ℝ} {t : ℝ → ℝ}
    (hl : IsEnd l t) :
    ∃ L : EReal, Tendsto (fun x => (order (bumped h J n) t x : EReal)) l (𝓝 L) := by
  have same (H : ∀ᶠ x in l, bumped h J n =ᶠ[𝓝 x] h) :
      ∃ L : EReal, Tendsto (fun x => (order (bumped h J n) t x : EReal)) l (𝓝 L) := by
    obtain ⟨L, hL⟩ := hh.shape.order_lim l t hl
    refine ⟨L, hL.congr' (H.mono fun x hx => ?_)⟩
    simp only [order]
    rw [hx.deriv_eq, hx.eq_of_nhds]
  have far (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : bumped h J n =ᶠ[𝓝 x] h := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    rw [R.outside hh hJ hy, hh.domain.support y hy]
  rcases hl with ⟨hl, rfl⟩ | ⟨z, hl, rfl⟩
  · refine same ?_
    rcases hl with rfl | rfl
    · exact (eventually_gt_atTop 1).mono fun x hx => far x fun h => h.2.not_gt hx
    · exact (eventually_lt_atBot 0).mono fun x hx => far x fun h => h.1.not_gt hx
  · rcases R.near hh hJ z with h1 | ⟨h1, h2⟩
    · have h2 : l ≤ 𝓝 z := by rcases hl with rfl | rfl <;> exact nhdsWithin_le_nhds
      exact same (h2 h1.eventually_nhds)
    · exact (GoodEnd.of_smooth hl (h1.of_le (by norm_num)) h2).order_lim

/-- Where both derivatives of the bump are not 0, the density is bent. -/
theorem bent (R : Ready h J n) (hh : Level h) (hJ : Flats h J) {k : Fin K} (hx : x ∈ J k)
    (h1 : deriv Bumps.bump ((x - mid (J k)) * (h (mid (J k)) / θ n)) ≠ 0)
    (h2 : deriv (deriv Bumps.bump) ((x - mid (J k)) * (h (mid (J k)) / θ n)) ≠ 0) :
    Bent (bumped h J n) x := by
  set c := h (mid (J k))
  set r := c / θ n
  set m := mid (J k)
  have hr : 0 < r := R.rate_pos hh hJ k
  have hc : 0 < c := by linarith [height hh hJ k]
  have hq := R.root_pos
  have near : ∀ y ∈ J k, bumped h J n =ᶠ[𝓝 y] fun y => c * (1 + at' m r y / √(n * θ n)) :=
    fun y hy => by
      filter_upwards [(hJ.flat k).isOpen.mem_nhds hy] with z hz
        using R.on_flat hh hJ k (shut_mem hh hJ hz)
  have lin (y : ℝ) : HasDerivAt (fun y => (y - m) * r) (1 * r) y :=
    ((hasDerivAt_id y).sub_const m).mul_const r
  have e1 (y : ℝ) (hy : y ∈ J k) : deriv (bumped h J n) y =
      c * (deriv Bumps.bump ((y - m) * r) * (1 * r) / √(n * θ n)) := by
    rw [(near y hy).deriv_eq]
    have hb := ((Bumps.bump_smooth.differentiable (by simp)) ((y - m) * r)).hasDerivAt
    exact (((HasDerivAt.comp y hb (lin y)).div_const _ |>.const_add 1).const_mul c).deriv
  refine ⟨?_, R.smooth hh hJ hx, ?_, .inl ?_⟩
  · linarith [R.pos (J := J) hh ((flat_level hh hJ k).2.2 x (shut_mem hh hJ hx)).1]
  · rw [e1 x hx]
    exact mul_ne_zero hc.ne' (div_ne_zero (mul_ne_zero h1 (by simpa using hr.ne')) hq.ne')
  · have near2 : deriv (bumped h J n) =ᶠ[𝓝 x]
        fun y => c * (deriv Bumps.bump ((y - m) * r) * (1 * r) / √(n * θ n)) :=
      Filter.eventually_of_mem ((hJ.flat k).isOpen.mem_nhds hx) e1
    have hb := (((contDiff_infty_iff_deriv.1 Bumps.bump_smooth).2.differentiable (by simp))
      ((x - m) * r)).hasDerivAt
    have hd : deriv (fun y => c * (deriv Bumps.bump ((y - m) * r) * (1 * r) / √(n * θ n))) x = _ :=
      (((HasDerivAt.comp x hb (lin x)).mul_const (1 * r)).div_const _ |>.const_mul c).deriv
    rw [near2.deriv_eq, hd]
    have h3 : (1 : ℝ) * r ≠ 0 := by simpa using hr.ne'
    exact mul_ne_zero hc.ne' (div_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h3) hq.ne')

/-- **The sample in a flat interval.** -/
theorem restricts (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K) :
    IsProbabilityMeasure (flatLaw n ((law h).real (J k))) ∧
      Restricts n (law (bumped h J n)) (flatLaw n ((law h).real (J k)))
        (Ico (sInf (J k)) (sSup (J k))) (sInf (J k)) (sSup (J k) - sInf (J k)) := by
  obtain ⟨h1, h2, h3⟩ := flat_level hh hJ k
  have hD := (R.twin hh hJ).density
  have hc : 0 < h (mid (J k)) := by linarith [height hh hJ k]
  have hq := R.root_pos
  have hr := R.rate_pos hh hJ k
  set a := sInf (J k)
  set b := sSup (J k)
  set c := h (mid (J k))
  set p := (law h).real (J k)
  have hp : p = c * (b - a) := mass hh hJ k
  have hL : 0 < b - a := sub_pos.2 h1
  have hm : mid (J k) = a + (b - a) / 2 := by simp only [mid]; ring
  have hp0 : 0 < p := by rw [hp]; positivity
  have hθ := R.θ_pos
  set φ : ℝ → ℝ := fun t => 1 + Bumps.bump ((t - 1 / 2) * p / θ n) / √(n * θ n)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add ((Bumps.bump_smooth.comp
    (((contDiff_id.sub contDiff_const).mul contDiff_const).div_const _)).div_const _)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hat (t : ℝ) : Bumps.bump ((t - 1 / 2) * p / θ n) = at' (1 / 2) (p / θ n) t := by
    rw [at', mul_div_assoc]
  have hroom : (1 / 2 : ℝ) + 1 / (p / θ n) < 1 := by
    have : mid (J k) + 1 / (c / θ n) < b := R.room k
    rw [hm] at this
    have e : 1 / (p / θ n) = 1 / (c / θ n) / (b - a) := by rw [hp]; field_simp
    have h4 : 1 / (c / θ n) / (b - a) < 1 / 2 := by
      rw [div_lt_iff₀ hL]; linarith
    linarith
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, bumped h J n (a + (b - a) * t) = p / (b - a) * φ t := by
    intro t ht
    have hx : a + (b - a) * t ∈ shut (J k) := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    rw [R.on_flat hh hJ k hx]
    have e1 : p / (b - a) = c := by rw [hp]; field_simp
    have e2 : at' (mid (J k)) (c / θ n) (a + (b - a) * t) = at' (1 / 2) (p / θ n) t := by
      simp only [at', hm, hp]; congr 1; ring
    simp only [φ, hat]
    rw [e1, ← e2]
  have hint (l r : ℝ) : IntervalIntegrable (deriv φ) volume l r :=
    (hφ1.continuous_deriv le_rfl).intervalIntegrable _ _
  have hmem : Ioo (1 / 2 : ℝ) (1 / 2 + 1 / (p / θ n)) ⊆ Ioc 0 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdens : OracleCount.Dens φ (deriv φ) := by
    refine ⟨hφ.continuous, fun t => ?_, hint, fun l r =>
      ((hφ1.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _, fun l r =>
      (intervalIntegral.integral_deriv_eq_sub (fun x _ => (hφ1.differentiable (by simp)) x)
        (hint l r)).symm, ?_⟩
    · by_cases ht : t ∈ Icc (0 : ℝ) 1
      · have h4 := heq t ht
        have h5 := hD.nonneg (a + (b - a) * t)
        rw [h4] at h5
        exact nonneg_of_mul_nonneg_right h5 (by positivity)
      · simp only [φ, hat]
        rw [at_zero (by positivity) fun h4 => ht ⟨by linarith [h4.1], by linarith [h4.2]⟩]
        simp
    · simp only [φ, hat]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_add (by simp)
        ((((smooth_at _ _).continuous.integrableOn_Icc (a := 0) (b := 1)).mono_set
          Ioc_subset_Icc_self).div_const _), integral_div, at_integral (by positivity) hmem]
      simp
  have e : OracleCount.densLaw φ = flatLaw n p := by
    rw [OracleCount.densLaw, flatLaw, uniformLaw,
      Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))]
  have hP : OracleCount.Piece (bumped h J n) a (b - a) p φ (deriv φ) := ⟨hL, hp0, hdens, heq⟩
  refine ⟨e ▸ hdens.prob, fun A => ?_⟩
  have h4 := sub_law (n := n) hP hD A
  rw [e, add_sub_cancel] at h4
  exact h4

end Ready

/-- The pieces, with a bounded number of cuts. -/
theorem pieces (hh : Level h) (hJ : Flats h J) : ∃ C : ℕ, ∀ n, Ready h J n →
    ∃ Z : Finset ℝ, Z.card ≤ C ∧ ∀ a b, a < b → (∀ z ∈ Z, z ∉ Ioo a b) →
      (∀ x ∈ Ioo a b, bumped h J n x = 0) ∨
      (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, bumped h J n x = c) ∨ Curved (bumped h J n) a b := by
  classical
  obtain ⟨Z₀, hZ₀⟩ := hh.shape.pieces
  obtain ⟨B, hB⟩ := Bumps.bump_bent
  let r (n : ℕ) (k : Fin K) : ℝ := h (mid (J k)) / θ n
  let cuts (n : ℕ) (k : Fin K) : Finset ℝ := {sInf (J k), sSup (J k), mid (J k),
    mid (J k) + 1 / r n k} ∪ B.image fun c => mid (J k) + c / r n k
  refine ⟨Z₀.card + ∑ _k : Fin K, (4 + B.card), fun n R => ⟨Z₀ ∪ Finset.univ.biUnion (cuts n), ?_,
    fun a b hab hZ => ?_⟩⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add le_rfl (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun k _ => (Finset.card_union_le _ _).trans (add_le_add ?_
        Finset.card_image_le))))
    exact Finset.card_le_four
  have hcut (k : Fin K) (z : ℝ) (hz : z ∈ cuts n k) : z ∉ Ioo a b := hZ z
    (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hz⟩))
  by_cases hin : ∃ k, (Ioo a b ∩ J k).Nonempty
  swap
  · have e : ∀ x ∈ Ioo a b, bumped h J n x = h x := fun x hx =>
      R.off hh hJ fun k hk => hin ⟨k, x, hx, R.spot_sub hh hJ k hk⟩
    refine (hZ₀ a b hab fun z hz => hZ z (Finset.mem_union_left _ hz)).imp
      (fun k x hx => (e x hx).trans (k x hx)) (Or.imp (fun ⟨c, hc, k⟩ => ⟨c, hc, fun x hx =>
        (e x hx).trans (k x hx)⟩) fun k => ?_)
    refine ⟨fun x hx => e x hx ▸ k.pos x hx, k.smooth.congr e, fun x hx => ?_,
      k.convex.imp (·.congr fun x hx => (e x hx).symm) (·.congr fun x hx => (e x hx).symm)⟩
    have e' : bumped h J n =ᶠ[𝓝 x] h := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) e
    rw [e'.deriv_eq]
    exact k.slope x hx
  -- the interval lies in one flat interval
  obtain ⟨k, y, hy, hyJ⟩ := hin
  obtain ⟨-, h2, -⟩ := flat_level hh hJ k
  have hr : 0 < r n k := R.rate_pos hh hJ k
  have hc : 0 < h (mid (J k)) := by linarith [height hh hJ k]
  have side {z : ℝ} (hz : z ∈ cuts n k) : z ≤ a ∨ b ≤ z := by
    by_contra h3
    push Not at h3
    exact hcut k z hz h3
  have hsub : Ioo a b ⊆ J k := by
    rw [h2] at hyJ ⊢
    have h3 := (side (z := sInf (J k)) (by simp [cuts])).resolve_right fun h4 => by
      linarith [hy.2, hyJ.1]
    have h4 := (side (z := sSup (J k)) (by simp [cuts])).resolve_left fun h4 => by
      linarith [hy.1, hyJ.2]
    exact Ioo_subset_Ioo h3 h4
  have flat (h3 : ∀ x ∈ Ioo a b, x ∉ Ioo (mid (J k)) (mid (J k) + 1 / r n k)) :
      ∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, bumped h J n x = c := ⟨h (mid (J k)), hc, fun x hx => by
    rw [R.on_flat hh hJ k (shut_mem hh hJ (hsub hx)), at_zero hr (h3 x hx)]; simp⟩
  refine .inr ?_
  rcases side (z := mid (J k)) (by simp [cuts]) with h3 | h3
  swap
  · exact .inl (flat fun x hx h4 => by linarith [hx.2, h4.1])
  rcases side (z := mid (J k) + 1 / r n k) (by simp [cuts]) with h4 | h4
  · exact .inl (flat fun x hx h5 => by linarith [hx.1, h5.2])
  refine .inr (curved_of_bent fun x hx => ?_)
  have h5 : (x - mid (J k)) * r n k ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by linarith [hx.1]) hr, (lt_div_iff₀ hr).1 (by linarith [hx.2])⟩
  obtain ⟨h6, h7⟩ := hB _ h5 fun h6 => by
    refine hcut k x (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h6, ?_⟩)) hx
    field_simp; ring
  exact R.bent hh hJ (hsub hx) h6 h7

end Bump
open Bump

/-- **The bumps are harmless.** -/
theorem bumped_all : Bumped := by
  intro h K J hh hJ
  obtain ⟨C, hC⟩ := pieces hh hJ
  refine ⟨bumpSum_smooth h J, fun i ε hε => bumpSum_small h J i hε, C, ?_⟩
  filter_upwards [ready hh hJ] with n R
  obtain ⟨Z, hZ, hp⟩ := hC n R
  have hT := R.twin hh hJ
  refine ⟨⟨hT.density, ⟨Z, hp⟩, fun l t hl => R.order_lim hh hJ hl⟩, hT, ⟨Z, hZ, ?_⟩,
    R.restricts hh hJ⟩
  intro a b h0 hab h1 hz
  refine (hp a b hab hz).resolve_left fun h2 => ?_
  have h3 : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have := R.pos (J := J) hh (x := (a + b) / 2) ⟨by linarith, by linarith⟩
  rw [h2 _ h3] at this
  norm_num at this

end TwoNormal
