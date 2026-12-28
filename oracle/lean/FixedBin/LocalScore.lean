module

public import FixedBin.Tangent
public import FixedBin.Bounds
import Mathlib.Tactic

/-! Uniform local score approximation for oracle/note/fixed-bin/README.md,
“Different orders at the winning cut”. On a fixed window in probability time,
replace the empirical fluctuation by the Brownian increment, freeze its coefficient
at the center, and replace the deterministic loss by its leading power. -/

open Real Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

private theorem add_errors {x y z S D E b ε : ℝ} (hS : 0 < S)
    (h₁ : |x + y - D*z| ≤ S*(ε/3))
    (h₂ : |(D-E)*z| ≤ S*(ε/3))
    (h₃ : |y/S - b| ≤ ε/3) :
    |x/S - (E*(z/S) - b)| ≤ ε := by
  have hh (w : ℝ) (h : |w| ≤ S*(ε/3)) : |w/S| ≤ ε/3 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS, mul_comm]
    exact h
  rw [show x/S - (E*(z/S)-b) = ((x+y-D*z)/S + (D-E)*z/S) - (y/S-b) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hh _ h₁, hh _ h₂, h₃]

private theorem freeze {s t D K R r ε : ℝ} {W : ℝ≥0 → ℝ}
    (hs : s ∈ cuts) (ht : t ∈ cuts) (hD : 0 < D) (hR : 0 < R)
    (hr : 0 < r) (hW : ∀ v : ℝ≥0, (v:ℝ) ≤ 1 → |W v| ≤ K)
    (hl : |slope t-slope s| ≤ D*|F t-F s|)
    (hw : |F t-F s| ≤ r*R) (he : 2*K*D*R*√r ≤ ε/3) :
    |(slope t-slope s) * (W (F t).toNNReal - W (F s).toNNReal)| ≤ √r * (ε/3) := by
  have hb (v : ℝ) (hv : v ∈ cuts) : |W (F v).toNNReal| ≤ K :=
    hW _ (by rw [Real.coe_toNNReal _ (F_mem hv).1]; exact (F_mem hv).2)
  have hd : |W (F t).toNNReal - W (F s).toNNReal| ≤ 2*K := by
    refine (abs_sub _ _).trans ?_
    linarith only [hb t ht, hb s hs]
  rw [abs_mul]
  calc
    _ ≤ D*(r*R)*(2*K) := mul_le_mul (hl.trans (by gcongr)) hd (abs_nonneg _) (by positivity)
    _ = √r * (2*K*D*R*√r) := by
      linear_combination -2*K*D*R * sq_sqrt hr.le
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sqrt_nonneg _)

/-- On every fixed clock window the normalized score and all three reported
coordinates have a common vanishing approximation error. The threshold is uniform
in the sample, path and window constants a and L. -/
theorem local_score {s : ℝ} (hs : s = first ∨ s = second)
    {A K R ε : ℝ} (hA : 0 < A) (hK : 0 < K) (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {a L : ℝ} {X : Fin n → ℝ} {W : ℝ≥0 → ℝ},
      Good A K a L X W → ∀ t ∈ cuts, ∀ u : ℝ, |u| ≤ R → F t - F s = radius n s * u →
      |(J X t - noise W s) / √(radius n s) -
        (slope s * ((W (F t).toNNReal - W (F s).toNNReal) / √(radius n s)) -
          drift s * u ^ order s)| ≤ ε ∧
      dist (scaled n s (leftCDF X t) t) (tangent s u) ≤ ε := by
  obtain ⟨D, hD, hlip⟩ := slope_lip
  let b := (ε/3)/(1+R)
  have hb : 0 < b := by unfold b; positivity
  have he : 0 < ε/3 := by positivity
  have hz : Tendsto (fun n => radius n s) atTop (𝓝 0) := scale_zero (order_ge s)
  have hlim : Tendsto (fun n => 2*K*D*R*√(radius n s)) atTop (𝓝 0) := by
    simpa using hz.sqrt.const_mul (2*K*D*R)
  filter_upwards [eventually_ge_atTop 1, small_log (order_ge s) A 0 zero_lt_one,
    hz.eventually_lt_const zero_lt_one, hlim.eventually_lt_const he, expansion hA hK hb,
    local_tangent hs hR (by positivity : 0 < 2*K+1) he]
    with n hn hlog hr' hsmall hex htan a L X W h t ht u hu hf
  have hr : 0 < radius n s := scale_pos hn _
  have hU : A * log n ≤ √(n:ℝ) := by
    have h' : A * log n ≤ radius n s * √(n:ℝ) := by simpa [radius] using hlog
    exact h'.trans (mul_le_of_le_one_left (sqrt_nonneg _) hr'.le)
  have hm := kmt_mass_bound hn h.bounded ht (h.kmt t ht) hU
  obtain ⟨hd, htang⟩ := htan t ht _ hm u hu hf
  have hw : |F t-F s| ≤ radius n s * R := by
    rw [hf, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hu hr.le
  have hfreeze := freeze (center_mem hs) ht hD hR hr h.bounded
    (hlip s (center_mem hs) t ht) hw hsmall.le
  refine ⟨add_errors (sqrt_pos.mpr hr) ?_ hfreeze hd, htang.trans (by linarith)⟩
  refine (hex X W h.bounded h.kmt s hs t ht).2.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  have hdist : |F t-F s| / radius n s ≤ R := (div_le_iff₀ hr).mpr (by rwa [mul_comm])
  calc
    _ ≤ b + b*R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist hb.le)
    _ = b * (1+R) := by ring
    _ = ε/3 := div_mul_cancel₀ _ (by positivity)

end OracleCount.FixedBin
