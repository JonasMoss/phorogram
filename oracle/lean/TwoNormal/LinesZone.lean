module

public import TwoNormal.BumpFlat
public import TwoNormal.LinesHalf
import Mathlib.Tactic

/-!
# The zone around a bump

The zone around the middle of the flat interval `J k` has the half width `θ^(1/4)` divided by the
height of the density there (`zone_eq`). It tends to 0 (`zone_small`). For large `n` it contains the
bump, so that the density has the same mean between any two places of the flat interval that are not
in the zone (`gate`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Lines
open TameBins CantorBins
open Bump (Ready spot)

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {x y : ℝ} {k : Fin K}

theorem tendsto_θ : Tendsto θ atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (h1.inv_tendsto_atTop).congr fun n => (one_div _).symm

/-- The half width of the zone. -/
def half (h : ℝ → ℝ) (J : Fin K → Set ℝ) (n : ℕ) (k : Fin K) : ℝ :=
  θ n ^ (1 / 4 : ℝ) / h (mid (J k))

theorem zone_eq (hh : Level h) (hJ : Flats h J) (n : ℕ) (k : Fin K) :
    zoneL (J k) n ((law h).real (J k)) = mid (J k) - half h J n k ∧
      zoneR (J k) n ((law h).real (J k)) = mid (J k) + half h J n k := by
  obtain ⟨h1, -, -⟩ := Bump.flat_level hh hJ k
  have h2 := Bump.height hh hJ k
  have h3 := (sub_pos.2 h1).ne'
  have h4 : h (mid (J k)) ≠ 0 := by linarith
  simp only [zoneL, zoneR, reach, Bump.mass hh hJ k, half]
  generalize h (mid (J k)) = c at *
  unfold mid
  constructor <;> field_simp <;> ring

theorem tendsto_half (h : ℝ → ℝ) (J : Fin K → Set ℝ) (k : Fin K) :
    Tendsto (fun n => half h J n k) atTop (𝓝 0) := by
  have := (tendsto_θ.rpow_const (p := 1 / 4) (.inr (by norm_num))).div_const (h (mid (J k)))
  simpa [half, Real.zero_rpow] using this

theorem half_pos (hR : Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K) :
    0 < half h J n k := by
  have := hR.θ_pos
  have := Bump.height hh hJ k
  have : 0 < h (mid (J k)) := by linarith
  unfold half; positivity

/-- **The zone is small.** -/
theorem zone_small (h : ℝ → ℝ) (J : Fin K → Set ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ k, half h J n k ≤ δ :=
  eventually_all.2 fun k => (tendsto_half h J k).eventually_le_const hδ

/-- The bump lies in the zone. -/
theorem spot_half (hR : Ready h J n) (hθ : θ n ≤ 1) (hh : Level h) (hJ : Flats h J) (k : Fin K) :
    1 / (h (mid (J k)) / θ n) ≤ half h J n k := by
  have := Bump.height hh hJ k
  have h1 : θ n ≤ θ n ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (θ n)]
    exact Real.rpow_le_rpow_of_exponent_ge hR.θ_pos hθ (by norm_num)
  rw [one_div_div, half]
  gcongr

/-- A density with bumps is at most 2. -/
theorem le_two (hR : Ready h J n) (hh : Level h) (hJ : Flats h J) (x : ℝ) : bumped h J n x ≤ 2 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have := hh.high x hx
    have := (abs_le.1 (hR.small x)).2
    unfold bumped; linarith
  · rw [hR.outside hh hJ hx]; norm_num

/-- The density with bumps is close to `h`. -/
theorem close (h : ℝ → ℝ) (J : Fin K → Set ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x, |bumped h J n x - h x| ≤ δ := by
  filter_upwards [Bump.bumpSum_small h J 0 hδ] with n hn x
  simpa [bumped] using hn x

/-- **The mean between two places** in the flat interval on the same side of the bump, or on
different sides. -/
theorem mean_flat (hR : Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K)
    (hx : x ∈ shut (J k)) (hy : y ∈ shut (J k)) (hxy : x < y)
    (H : y ≤ mid (J k) ∨ mid (J k) + 1 / (h (mid (J k)) / θ n) ≤ x ∨
      x ≤ mid (J k) ∧ mid (J k) + 1 / (h (mid (J k)) / θ n) ≤ y) :
    ∫ t in x..y, bumped h J n t = h (mid (J k)) * (y - x) := by
  set c := h (mid (J k))
  have hr := hR.rate_pos hh hJ k
  have h0 : ∫ t in x..y, Bump.at' (mid (J k)) (c / θ n) t = 0 := by
    rw [intervalIntegral.integral_of_le hxy.le]
    rcases H with H | H | ⟨H, H'⟩
    · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => Bump.at_zero hr fun k => ?_
      linarith [k.1, ht.2]
    · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => Bump.at_zero hr fun k => ?_
      linarith [k.2, ht.1]
    · exact Bump.at_integral hr fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hi : IntervalIntegrable (Bump.at' (mid (J k)) (c / θ n)) volume x y :=
    (Bump.smooth_at _ _).continuous.intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (g := fun t =>
    c + c / √(n * θ n) * Bump.at' (mid (J k)) (c / θ n) t) fun t ht => ?_]
  · rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
      intervalIntegral.integral_const_mul, h0, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [uIcc_of_le hxy.le] at ht
    simp only
    rw [hR.on_flat hh hJ k ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩]
    ring

/-- What holds for the zone of each flat interval if `n` is large. -/
theorem gate (hh : Level h) (hJ : Flats h J) : ∀ᶠ n in atTop, ∀ k, Gate (bumped h J n)
    (sInf (J k)) (sSup (J k)) (zoneL (J k) n ((law h).real (J k)))
      (zoneR (J k) n ((law h).real (J k))) (h (mid (J k))) := by
  have h2 : ∀ᶠ n in atTop, ∀ k, half h J n k < (sSup (J k) - sInf (J k)) / 2 :=
    eventually_all.2 fun k => (tendsto_half h J k).eventually_lt_const
      (_root_.half_pos (sub_pos.2 (Bump.flat_level hh hJ k).1))
  filter_upwards [h2, Bump.ready hh hJ, tendsto_θ.eventually_le_const one_pos] with n h2 hR hθ k
  obtain ⟨e1, e2⟩ := zone_eq hh hJ n k
  have g1 := h2 k
  have g2 := half_pos hR hh hJ k
  have g3 := spot_half hR hθ hh hJ k
  have g4 := (Bump.flat_level hh hJ k).2.2
  have g5 : (0 : ℝ) < 1 / (h (mid (J k)) / θ n) := one_div_pos.2 (hR.rate_pos hh hJ k)
  rw [e1, e2]
  refine ⟨by unfold mid; linarith, by linarith, by unfold mid; linarith, fun x hx => (g4 x hx).1,
    fun x hx y hy k1 k2 hxy => mean_flat hR hh hJ k hx hy hxy ?_⟩
  simp only [mem_Ioo, not_and_or, not_lt] at k1 k2
  rcases k2 with k2 | k2
  · exact .inl (by linarith)
  rcases k1 with k1 | k1
  · exact .inr (.inr ⟨by linarith, by linarith⟩)
  · exact .inr (.inl (by linarith))

end TwoNormal.Lines
