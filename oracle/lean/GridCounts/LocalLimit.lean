module
public import GridCounts.LocalGaussian
public import GridCounts.LocalErrorLimit
import Mathlib.Tactic

/-! # Uniform independence for cutoff Gaussian pilot slopes

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Only b → 0 and
T b → ∞ are needed for the comparison after cutting off the slope.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Real

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ} {ζ R ε : ℝ}

/-- The bandwidth condition for uniform slopes implies that the smoothing
interval is wider than any fixed multiple of a window. -/
theorem local_bandwidth (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop) :
    Tendsto (fun n => cubeTime n * b n) atTop atTop := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := hnb.atTop_mul_atTop₀ hl
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (a^3)),hl.eventually_gt_atTop 0] with n h hn
  rw [div_mul_cancel₀ _ hn.ne'] at h
  by_contra! h'
  have hc := (show Odd (3:ℕ) by decide).strictMono_pow h'
  dsimp only at hc
  rw [mul_pow,cubeTime_cube] at hc
  exact (not_lt_of_ge h.le) hc

/-- For each tolerance one threshold works for all eligible window pairs,
cutoffs and measurable events in the records and scores. -/
theorem gaussian_local_windows (hf : ContinuousOn f (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hb : Tendsto b atTop (𝓝[>] 0)) (htb : Tendsto (fun n => cubeTime n * b n) atTop atTop)
    (hz : 0 < ζ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {x y : ℝ} {A B : Set ℝ} {χ ψ : ℝ → ℝ},
      SeparatedWindows ζ (R/cubeTime n) x y A B → LocalCutoff ζ x χ → LocalCutoff ζ y ψ →
      idealGap (densLaw f) n A B (cutSlopes χ ψ (b n) x y) ε := by
  obtain ⟨D,c,d,hD,hc,hd,h⟩ := gaussian_local_bound hf hp
  have hpos : ∀ᶠ n in atTop, 0 < b n := hb.eventually self_mem_nhdsWithin
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hmass : Tendsto (fun n => 4*D*R/cubeTime n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have herr := localError_tendsto (C := 4*D*R) (R := R) (D := 2*D) hc hd hpos htb
  filter_upwards [eventually_gt_atTop 0,hpos,ht.eventually_gt_atTop 0,
    (hb.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity : 0 < ζ/4)),
    htb.eventually_gt_atTop (4*R),hmass.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    herr.eventually (gt_mem_nhds he)] with n hn hb' ht' hs hr hm he'
  intro x y A B χ ψ w hx hy E hE
  have hsmall : R/cubeTime n < b n/4 := by
    rw [div_lt_iff₀ ht']
    linarith
  exact (h hn hR ht' hb' hs hsmall hm.le w hx hy E hE).trans he'.le

end OracleCount.GridCone
