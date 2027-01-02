import ShortBins.Main
import H1Counts.Upper
import Mathlib.Tactic

/-! # Equal bins beat every fitted number of bins

At least widths far below n^(-1/3), hindsight over the number of fitted bins loses to n^(1/3) equal
bins by a factor that tends to infinity. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {κ : ℝ} {w τ : ℕ → ℝ}
  {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}

/-- The mean loss of k equal bins is at most the squared bias plus k/n. -/
theorem even_loss (h : H1Density f) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    0 ≤ ∫ X, histLoss f X (cutBins (evenCuts k)) ∂sampleLaw f n ∧
    ∫ X, histLoss f X (cutBins (evenCuts k)) ∂sampleLaw f n ≤
      stepLoss f (evenCuts k) (avg f (evenCuts k)) + k/n := by
  have := sampleLaw_prob h n
  have hD := h.dens
  have hC := evenCuts_cuts hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨integral_nonneg fun X => histLoss_nonneg _ _ _, ?_⟩
  simp_rw [loss_split h hC]
  have hv (i : Fin k) := hD.mass_var (n := n) hn (hC.mem i.castSucc).1 (hC.lt i).le (hC.mem i.succ).2
  have e (i : Fin k) (X : Fin n → ℝ) : massErr f X (evenCuts k i.castSucc) (evenCuts k i.succ)^2/
      (evenCuts k i.succ - evenCuts k i.castSucc) =
      k*massErr (ext f) X (evenCuts k i.castSucc) (evenCuts k i.succ)^2 := by
    rw [evenCuts_len hk, massErr, massErr, CountCurve.prim_ext (hC.mem _), CountCurve.prim_ext (hC.mem _)]
    field_simp
  simp_rw [e]
  have hi (i : Fin k) : Integrable (fun X => k*massErr (ext f) X (evenCuts k i.castSucc) (evenCuts k i.succ)^2)
      (sampleLaw f n) := by
    have := (hv i).1.const_mul (k:ℝ); rw [h.law_ext] at this; exact this
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr
  have h1 (i : Fin k) : ∫ X, k*massErr (ext f) X (evenCuts k i.castSucc) (evenCuts k i.succ)^2 ∂sampleLaw f n ≤
      k/n*(prim (ext f) (evenCuts k i.succ) - prim (ext f) (evenCuts k i.castSucc)) := by
    have h2 := (hv i).2
    rw [h.law_ext] at h2
    rw [integral_const_mul]
    calc _ ≤ (k:ℝ)*((prim (ext f) (evenCuts k i.succ) - prim (ext f) (evenCuts k i.castSucc))/n) := by
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ i : Fin k, (prim (ext f) (evenCuts k i.succ) - prim (ext f) (evenCuts k i.castSucc)) = 1 := by
    have h4 (i : Fin k) : prim (ext f) (evenCuts k i.succ) - prim (ext f) (evenCuts k i.castSucc) =
        (fun j : ℕ => prim (ext f) ((j:ℝ)/k)) (i+1) - (fun j : ℕ => prim (ext f) ((j:ℝ)/k)) i := by
      simp [evenCuts]
    simp_rw [h4]
    rw [Fin.sum_univ_eq_sum_range (fun i => (fun j : ℕ => prim (ext f) ((j:ℝ)/k)) (i+1) -
      (fun j : ℕ => prim (ext f) ((j:ℝ)/k)) i), Finset.sum_range_sub (fun j : ℕ => prim (ext f) ((j:ℝ)/k))]
    simp only [Nat.cast_zero, zero_div, div_self hk'.ne']
    rw [CountCurve.prim_ext (by simp), CountCurve.prim_ext (by simp)]
    simp [prim, h.mass]
  rw [h3, mul_one]

/-- The mean loss of ⌊n^(1/3)⌋ equal bins is at most of order n^(-2/3). -/
theorem even_rate (h : H1Density f) : ∃ C > 0, ∀ᶠ n : ℕ in atTop,
    ∫ X, histLoss f X (cutBins (evenCuts ⌊(n:ℝ)^(1/3:ℝ)⌋₊)) ∂sampleLaw f n ≤ C*(n:ℝ)^(-(2/3):ℝ) := by
  set B := (∫ x in (0:ℝ)..1, (deriv f x)^2)/12 with hB
  have hB0 : 0 ≤ B := div_nonneg (intervalIntegral.integral_nonneg_of_forall zero_le_one
    fun _ => sq_nonneg _) (by norm_num)
  have ht : Tendsto (fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  refine ⟨4*(B+1)+1, by positivity, ?_⟩
  filter_upwards [((even_bias_limit h).comp ht).eventually (gt_mem_nhds (lt_add_one B)),
    ht.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp] at h1
  have hp : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have f1 := Nat.floor_le hp
  have f2 := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
  have h3 := (even_loss h hn h2).2
  set k := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h2
  set t := (n:ℝ)^(1/3:ℝ) with ht'
  have ht0 : 0 < t := by positivity
  have e1 : (n:ℝ)^(-(2/3):ℝ) = 1/t^2 := by
    rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, one_div, ← Real.rpow_neg hn'.le]; norm_num
  have e2 : t^3 = n := by rw [ht', ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have g1 : stepLoss f (evenCuts k) (avg f (evenCuts k)) ≤ (B+1)*(4*(1/t^2)) := by
    have a1 : stepLoss f (evenCuts k) (avg f (evenCuts k)) ≤ (B+1)*(1/k^2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    refine a1.trans ?_
    gcongr
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : t ≤ 2*k := by linarith
    nlinarith
  have g2 : (k:ℝ)/n ≤ 1/t^2 := by
    rw [← e2, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (k:ℝ)*t^2 ≤ t*t^2 := by gcongr
      _ = _ := by ring
  rw [e1]; linarith

/-- **Equal bins beat hindsight over the number of fitted bins.** Let f, w and the fits be as in
`perfect_short`. The mean loss of ⌊n^(1/3)⌋ equal bins, divided by the mean of the least loss over k,
tends to zero. -/
theorem equal_beat (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hκ : 0 < κ)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n ∧ n^2*w n ≤ (n:ℝ)^(3/5-κ))
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) :
    Tendsto (fun n : ℕ => (∫ X, histLoss f X (cutBins (evenCuts ⌊(n:ℝ)^(1/3:ℝ)⌋₊)) ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 0) := by
  have hg : Good f := ⟨h, hpos, hne⟩
  have hr : InRange κ w := ⟨hκ, hw⟩
  have h2 := lower hg hr hτ hc (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨C, hC, hrate⟩ := even_rate h
  have q1 := (hr.unit_small hg.cst (q := fun n : ℕ => C*(n:ℝ)^(-(2/3):ℝ)) (by
    have := (hr.power (a := 2/3) (b := 2/3) (by norm_num) (by norm_num)).const_mul C
    rw [mul_zero] at this
    exact this.congr fun n => by ring)).const_mul 2
  rw [mul_zero] at q1
  refine squeeze_zero' ?_ ?_ q1
  · filter_upwards [hg.scale hr, h2] with n ⟨_, hR⟩ h3
    rw [le_div_iff₀ hR] at h3
    exact div_nonneg (integral_nonneg fun X => histLoss_nonneg _ _ _)
      ((by positivity : 0 ≤ (1-1/2)*rr f w n).trans h3)
  · filter_upwards [hg.scale hr, hrate, h2] with n ⟨_, hR⟩ h4 h3
    rw [le_div_iff₀ hR] at h3
    change _ ≤ 2*(C*(n:ℝ)^(-(2/3):ℝ)/rr f w n)
    calc _ ≤ C*(n:ℝ)^(-(2/3):ℝ)/((1-1/2)*rr f w n) := by gcongr
      _ = _ := by field_simp; norm_num

end OracleCount.ShortBins
