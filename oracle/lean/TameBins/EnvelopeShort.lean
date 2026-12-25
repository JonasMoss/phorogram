module

public import TameBins.EnvelopeInterface
import Mathlib.Tactic

/-!
# The envelope for one short window

A window of length ℓ with nℓ ≥ 1/lo, on which the density is almost constant: n Λ² ℓ³ ≤ D. All
near-best partitions of subintervals that are not shorter than ℓ/4 have at most Y occupied bins, and
Y is of the order √(nℓ) (`short_at`). The proof is the one of `envelope_at`
for one cell. The unit of the count is √(nℓ) and not n^{1/3}, so the bound gets smaller with ℓ.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount OracleCount.CLT OracleCount.GeneralPilot OracleCount.AlmostSure
open OracleCount.SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {x z T lo hi Λ D ε : ℝ}

theorem momentBound_scale (C A c : ℝ) (k : ℕ) :
    c^k * Tube.momentBound C A k = Tube.momentBound C (c*A) k := by
  unfold Tube.momentBound
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  unfold Tube.momentTerm; rw [mul_pow]; ring

theorem momentBound_eq (C A : ℝ) (k : ℕ) :
    Tube.momentBound C A k = A^k * Tube.momentBound C 1 k := by
  rw [momentBound_scale, mul_one]

theorem momentBound_nonneg {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (k : ℕ) :
    0 ≤ Tube.momentBound C A k :=
  tsum_nonneg fun i => by unfold Tube.momentTerm; positivity

theorem momentBound_mono {C A B : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hAB : A ≤ B) (k : ℕ) :
    Tube.momentBound C A k ≤ Tube.momentBound C B k := by
  rw [momentBound_eq C A, momentBound_eq C B]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hAB k)
    (momentBound_nonneg hC zero_le_one k)

/-- Bounds for the moments of the count in a short window, in units √(nℓ). -/
def shortCell (lo hi D : ℝ) (k : ℕ) : ℝ :=
  2^(k-1) * (√hi^k * windowBound k + 2^(k-1) *
    ((√hi*(30/lo*32))^k * Tube.momentBound 2 (√(2*hi)+√lo) (2*k) +
      (√hi*(30/lo*(D+8*lo)))^k))

/-- **One short window.** -/
theorem short_at (h : Bounds f lo hi Λ) (hf : Continuous f) (hd : H1Density f) (hT : 1 ≤ T)
    (hn : (n:ℝ) = T^3) (hx : 0 ≤ x) (hz : z ≤ 1) (hN : 1 ≤ lo*(n*(z-x)))
    (hD : n*(Λ^2*(z-x)^3) ≤ D)
    (hε : 0 ≤ ε) :
    ∃ Y : Batch → ℝ, Moments (poissonSample (densLaw f) n) Y
        (fun q => √(n*(z-x))^q * shortCell lo hi (D+ε) q) ∧
      ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, x ≤ a → a < c → c ≤ z → z-x ≤ 4*(c-a) →
        ∀ P, NearBest f n w a c ε P → ((occ w P).card : ℝ) ≤ Y w := by
  have := hd.prob
  have hT0 : 0 < T := by linarith
  have hlo := h.lo_pos
  have hhi : 0 < hi := hlo.trans_le ((h.low 0 (by simp)).trans (h.high 0 (by simp)))
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hNp : 0 < n*(z-x) := pos_of_mul_pos_right (zero_lt_one.trans_le hN) hlo.le
  have hxz : x < z := sub_pos.mp (pos_of_mul_pos_right hNp hn'.le)
  set R := √(n*(z-x)) with hR
  have hR0 : 0 < R := Real.sqrt_pos.mpr hNp
  have hR2 : R^2 = n*(z-x) := Real.sq_sqrt hNp.le
  have hRlo : 1 ≤ √lo*R := by
    rw [hR, ← Real.sqrt_mul hlo.le]; exact Real.one_le_sqrt.mpr hN
  have hS := h.slope hf hd
  have hmass := h.mass hf hx hxz.le hz
  -- the up-crossings
  obtain ⟨V, hV, hVw⟩ := poisson_window_cdf (densLaw f) n (x := x) (y := z) (by
    rw [densLaw_mass hd hx hxz.le hz, NNReal.coe_natCast]
    calc (1:ℝ) ≤ n*(lo*(z-x)) := by linarith
      _ ≤ _ := by gcongr; exact hmass.1)
  have hroot : √(((n:ℝ≥0):ℝ) * (densLaw f).real (Ico x z)) ≤ √hi*R := by
    rw [densLaw_mass hd hx hxz.le hz, NNReal.coe_natCast, hR, ← Real.sqrt_mul hhi.le]
    refine Real.sqrt_le_sqrt ?_
    calc _ ≤ n*(hi*(z-x)) := by gcongr; exact hmass.2
      _ = _ := by ring
  -- the noise
  obtain ⟨U, hU, hUw⟩ := exists_noise_small (densLaw f) hT hn (hS.lt hx hxz hz) le_rfl
  rw [densLaw_time hd hx hxz.le hz] at hU
  have hW : Moments (poissonSample (densLaw f) n) (fun w => T/R * U w)
      (Tube.momentBound 2 (√(2*hi)+√lo)) := by
    refine (hU.const_mul (by positivity)).weaken fun k => ?_
    rw [momentBound_scale]
    refine momentBound_mono zero_le_two (by positivity) ?_ k
    have h1 : T*√(2*(T*∫ x in x..z, f x)) ≤ √(2*hi)*R := by
      rw [hR, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hT0.le,
        ← Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
      refine Real.sqrt_le_sqrt ?_
      calc _ = 2*(n*∫ x in x..z, f x) := by rw [hn]; ring
        _ ≤ 2*(n*(hi*(z-x))) := by gcongr; exact hmass.2
        _ = _ := by ring
    calc T/R*(√(2*(T*∫ x in x..z, f x)) + 1/T)
        = (T*√(2*(T*∫ x in x..z, f x)) + 1)/R := by field_simp
      _ ≤ (√(2*hi)*R + √lo*R)/R := by gcongr
      _ = _ := by field_simp
  have hD0 : 0 ≤ D := le_trans (by have := sub_pos.mpr hxz; positivity) hD
  refine ⟨fun w => R*(√hi * V w + (√hi*(30/lo*32) * (T/R * U w)^2 + √hi*(30/lo*(D+ε+8*lo)))),
    ((hV.const_mul (Real.sqrt_nonneg _)).add ((hW.sq.const_mul (by positivity)).add
      (Moments.const (by positivity)))).const_mul hR0.le, ?_⟩
  filter_upwards [hVw, hUw] with w hV1 hU1 a c hxa hac hcz hlen P hP
  let σ : ℝ → Bool := fun _ => false
  set W := T/R * U w with hWdef
  have hW0 : 0 ≤ W := mul_nonneg (by positivity) (hU.nonneg w)
  have hca : 0 ≤ a := hx.trans hxa
  have hc1 : c ≤ 1 := hcz.trans hz
  -- the cost of one bin
  have hcost : markCost f n w σ P ≤ D + ε + 8*lo + 32*W^2 := by
    rw [markCost_false]
    refine (hP.best _ (PartOn.single hac)).trans ?_
    rw [winCost, Finset.sum_singleton, binCost_eq hf hn0 w hac, prim_sub hf]
    have h1 : freeCost f n a c ≤ D := by
      refine (h.free_le hf hca hac.le hc1).trans (le_trans ?_ hD)
      have := sub_pos.mpr hac
      gcongr
    have h2 := hU1 a c hxa hac.le hcz
    rw [densLaw_time hd hca hac.le hc1] at h2
    have h3 : 2*T*U w + 1 ≤ R*(2*W+√lo) := by
      have : R*(2*W) = 2*T*U w := by rw [hWdef]; field_simp
      linarith
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (h2.trans h3) 2
    rw [sq_abs, mul_pow, hR2] at h4
    have h5 : (2*W+√lo)^2 ≤ 8*W^2 + 2*lo := by
      have := Real.sq_sqrt hlo.le
      nlinarith [sq_nonneg (2*W-√lo)]
    have h6 : 0 < c-a := sub_pos.mpr hac
    have h7 : ((cnt w a c : ℝ) - n * ∫ x in a..c, f x)^2 / (n*(c-a)) ≤ 8*lo + 32*W^2 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ n*(z-x)*(2*W+√lo)^2 := h4
        _ ≤ n*(4*(c-a))*(8*W^2+2*lo) := by gcongr
        _ = _ := by ring
    linarith
  obtain ⟨s, k, C, hs, hsI, -, hU2⟩ := exists_upSet hf hn0 hS
    (fun x y hx hxy hy => densLaw_time hd hx hxy hy) hP.part (σ := σ) rfl hca hc1
  have h1 := hV1 _ s k C _ (timeCurve_energy hS (continuous_lawTime _).continuousOn
      (markErr_int hf) (markErr_sq_int hf hP.part) hx hxz.le hz) (hU2 _)
      fun t ht => Ico_subset_Ico hxa hcz (hsI t ht)
  have h2 := (markErr_cost (n := n) (w := w) (σ := σ) hf hP.part hxz.le).trans hcost
  have hocc : markOcc w σ P = occ w P :=
    Finset.filter_congr fun e _ => by rw [markCnt, markSet_false rfl rfl]; rfl
  rw [← hocc, ← hs]
  have hV0 := hV.nonneg w
  have h3 : 0 ≤ V w + 30*(1/lo*(n*∫ x in x..z, markErr f n w σ P x ^ 2)) := by
    have : 0 ≤ ∫ x in x..z, markErr f n w σ P x ^ 2 :=
      intervalIntegral.integral_nonneg hxz.le fun _ _ => sq_nonneg _
    positivity
  calc (s.card:ℝ) ≤ _ := h1
    _ ≤ √hi*R*(V w + 30*(1/lo*(D + ε + 8*lo + 32*W^2))) := by gcongr
    _ = _ := by ring

end TameBins.Envelope
