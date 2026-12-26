module

public import UniqueKnots.Interface
public import UniqueKnots.ObsCut
import Mathlib.Tactic

/-!
# A knot at an observation

An interval in which `f` is steep contains about n^(1/3) blocks. Up to a probability of
C exp(-c n^(1/6)) one of them has a cut at an observation (`small_noObsCut`). All best histograms
have this cut as a knot. So all best histograms share a knot at an observation
(`shared_observation`). This is more than `KnotAtObservation` asks for.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace UniqueKnots
open FreeCuts Rigid
open OracleCount (densLaw iidLaw draw poissonSample Batch H1Density countIn)
open OracleCount.CLT (SteepOn KinkedAt Bounds exists_row row_length row_mono exists_bounds
  lipOn_of h1_of_lip)

variable {g : ℝ → ℝ} {u v : ℝ}

/-- No block in [u,v] has a cut at an observation. -/
def NoObsCut (g : ℝ → ℝ) (n : ℕ) (u v : ℝ) (w : Batch) : Prop :=
  ¬ ∃ c d, u ≤ c ∧ d ≤ v ∧ ObsCut g n c d w

/-- **A steep interval has a cut at an observation**, up to a probability of C exp(-c n^(1/6)). -/
theorem small_noObsCut {lo hi S κ Λ : ℝ} (hg : Continuous g) (hd : H1Density g)
    (hB : Bounds g lo hi S) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hK : KinkedAt g κ Λ (Icc u v)) (hs : SteepOn Λ g u v) :
    Small fun n => (iidLaw (densLaw g) n).real {X | NoObsCut g n u v (draw n X)} := by
  have := hd.prob
  obtain ⟨b, C, c, hb, hC, hc, hcut⟩ := exists_obs_cuts hB hg hd hκ hΛ hK hs
  obtain ⟨A, hA, htr⟩ := outer_transfer (densLaw g)
  have hL : 0 < v - u := sub_pos.2 huv
  set ρ := √((v - u) / (2 * b)) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨q, hq, hq'⟩ := small_sqrt (A * C) (mul_pos hc hρ0)
  refine hq.of_eventually (fun n => measureReal_le_one) ?_
  have hT := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (b / (v - u))
  filter_upwards [hcut, hq', hT, eventually_gt_atTop 0] with n hcut h1 h2 hn
  simp only [Function.comp] at h2
  rw [div_le_iff₀ hL] at h2
  obtain ⟨N, y, y0, y1, hy⟩ := exists_row (n := n) hb hn hu hv (.inr h2)
  have hlen := (row_length hy (Nat.zero_le N) le_rfl).2
  rw [y0, y1, Nat.cast_zero, sub_zero] at hlen
  -- the number of blocks
  have hN : ρ * (n : ℝ) ^ (1/6 : ℝ) ≤ √(N : ℝ) := by
    have e : (n : ℝ) ^ (1/6 : ℝ) = √((n : ℝ) ^ (1/3 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n.cast_nonneg]; norm_num
    rw [e, hρ, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hin {i : ℕ} (hi : i ≤ N) : u ≤ y i ∧ y i ≤ v :=
    ⟨y0 ▸ row_mono hy hb (Nat.zero_le i) hi, y1 ▸ row_mono hy hb hi le_rfl⟩
  have hp := hcut N y hy fun j hj => ⟨(hin hj.le).1, (hin hj).2⟩
  have hsub : {w | NoObsCut g n u v w} ⊆ {w | ∀ j < N, ¬ ObsCut g n (y j) (y (j+1)) w} :=
    fun w hw j hj h => hw ⟨_, _, (hin hj.le).1, (hin hj).2, h⟩
  calc _ ≤ A * √n * (poissonSample (densLaw g) n).real {w | NoObsCut g n u v w} := htr n hn _
    _ ≤ A * √n * (C * Real.exp (-(c * √N))) := by
        gcongr; exact (measureReal_mono hsub).trans hp
    _ ≤ A * √n * (C * Real.exp (-(c * ρ * (n : ℝ) ^ (1/6 : ℝ)))) := by
        rw [mul_assoc c]; gcongr
    _ = A * C * √n * Real.exp (-(c * ρ * (n : ℝ) ^ (1/6 : ℝ))) := by ring
    _ ≤ _ := h1

/-- **A shared knot at an observation.** Let `f' x ≠ 0` for some `x` in the interval (u,v). Up to a
probability of C exp(-c n^(1/6)) there is an observation in [u,v] that is a knot of all best
histograms, with its left count. -/
theorem shared_observation {f f' f'' : ℝ → ℝ} (hf : Smooth2 f f' f'') (hu : 0 ≤ u) (hv : v ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo u v) (h0 : f' x ≠ 0) :
    Small fun n => (sampleLaw f n).real {X | ¬ ∃ i, X i ∈ Icc u v ∧
      ∀ s, IsOptimal f X s → (X i, below X (X i)) ∈ s} := by
  -- a steep interval
  obtain ⟨a, b, κ, Λ, ua, ab, bv, hκ, hΛ, hK⟩ := exists_steep_near hf hu hx hv h0
  obtain ⟨p, q, ap, qb, hpq, hs⟩ := hK a b (hu.trans ua) ab (bv.trans hv) ⟨a, ⟨le_rfl, ab.le⟩,
    le_rfl, ab.le⟩
  have pq : p < q := sub_pos.1 ((mul_pos hκ (sub_pos.2 ab)).trans_le hpq)
  have hK' : KinkedAt f κ Λ (Icc p q) := fun l r h1 h2 h3 ⟨z, hz, h⟩ =>
    hK l r h1 h2 h3 ⟨z, Icc_subset_Icc ap qb hz, h⟩
  have hp0 := hu.trans (ua.trans ap)
  have hq1 := qb.trans (bv.trans hv)
  -- a continuous target with the same law
  obtain ⟨S, -, hlip⟩ := hf.lip
  obtain ⟨K, hL⟩ := lipOn_of hf.lip
  obtain ⟨g, hg', he⟩ := hL.extend_real
  have hg := hg'.continuous
  have hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x := fun x hx => (he hx).symm
  have hl : densLaw g = densLaw f := OracleCount.densLaw_congr hgf
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < g x := fun x hx => by rw [hgf x hx]; exact hf.pos x hx
  have hd : H1Density g := by
    refine h1_of_lip hpos (hg'.lipschitzOnWith (s := Icc 0 1)) (Eq.trans ?_ hf.density.total)
    refine intervalIntegral.integral_congr fun x hx => hgf x ?_
    rwa [uIcc_of_le zero_le_one] at hx
  have := hd.prob
  obtain ⟨lo, hi, Λ', hB⟩ := exists_bounds hg hpos
    ⟨S, fun x y hx hxy hy => by
      rw [hgf x ⟨hx, hxy.trans hy⟩, hgf y ⟨hx.trans hxy, hy⟩]; exact hlip x y hx hxy hy⟩
  refine (small_noObsCut hg hd hB hκ hΛ hp0 pq hq1 (hK'.congr hgf) (hs.congr fun x hx =>
    hgf x ⟨hp0.trans hx.1, hx.2.trans hq1⟩)).of_le fun n => ?_
  have h1 := ae_injective f n
  have h2 := hf.density.sample_ae n
  rw [sampleLaw_eq hf.density, ← hl] at h1 h2 ⊢
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h1, h2] with X hX hX' (hbad : ¬ _)
  by_contra hgood
  obtain ⟨c, d, pc, dq, x, hx1, hcut⟩ := not_not.1 hgood
  obtain ⟨i, rfl⟩ : ∃ i, X i = x := by
    by_contra! h
    simp [countIn, draw, h] at hx1
  exact hbad ⟨i, ⟨by linarith [hcut.1.1], by linarith [hcut.1.2]⟩, fun s hs =>
    mem_of_splits hg hgf hX hX'.1 hs (hp0.trans pc) (dq.trans hq1) hcut⟩

/-- **A knot at an observation.** -/
theorem knot_at_observation : KnotAtObservation := by
  intro f f' f'' hf u v hu huv hv h0
  obtain ⟨x, hx⟩ := exists_between huv
  obtain ⟨C, c, hc, h⟩ := shared_observation hf hu.le hv.le hx (h0 x (Ioo_subset_Icc_self hx))
  refine ⟨C, c, hc, fun n => ?_⟩
  have hP : IsProbabilityMeasure (sampleLaw f n) := sampleLaw_prob hf.density n
  refine (measureReal_mono ?_).trans (h n)
  rintro X ⟨s, hs, h1⟩ ⟨i, hi, h2⟩
  exact h1 _ (h2 s hs) hi i rfl

end UniqueKnots
