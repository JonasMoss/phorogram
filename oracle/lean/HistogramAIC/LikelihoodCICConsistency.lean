module
public import HistogramAIC.LikelihoodSpacingTail
public import HistogramAIC.LikelihoodShortDerivative
import Mathlib.Tactic
/-! Uniform consistency in mean of the one-sample likelihood CIC correction.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing

open Broad Growth
local notation "S₀" => Rule.Change.slope

theorem ordinary_rate : Bound ordinaryCost (17/200) 0 := by
  have hu := (Growth.sample.scale (2*S₀)).div floor_inv
  have ha : Bound (fun n => sharp n (S₀*n)) (-(1/3)) 100 := by
    simp only [sharp,rate,mul_zero,zero_add]
    have hw := (Growth.sample.scale S₀).add (hu.fit (by norm_num))
    have hp := inc.mul hw
    exact (((((Growth.const 18).fit (by norm_num)).add hp).div floor_inv).fit (by norm_num))
  have hb : Bound (fun n => sharp n 0) (-(2/3)) 100 := by
    simp only [sharp,rate,mul_zero,zero_add]
    exact ((((Growth.const 18).add ((inc.mul hu).fit (by norm_num))).div floor_inv).fit
      (by norm_num))
  have hh := ((Growth.group.scale 2).mul hb.sq).fit (r:=-(2/3)) (s:=200) (by norm_num)
  exact (Growth.cap.mul (((ha.sq.fit (by norm_num)).add hh).add
    ((amp.scale 2).sq.fit (by norm_num)))).fit (by norm_num)

theorem rough_rate : Bound roughCost (11/5) 0 := by
  have hu := (Growth.sample.scale (2*S₀)).div floor_inv
  have he := ((Growth.sample.scale (4*S₀^2)).div floor_inv).scale 8
  have hv := ((Growth.const 2).div block_lower)
  have hq := (((Growth.const 8).fit (by norm_num)).add hv).scale 2
  have ha := he.add (hq.fit (by norm_num))
  have hb := ((Growth.sample.scale S₀).add (hu.fit (by norm_num))).scale 8
  have hh : Bound crude (1/3) 100 := (((ha.fit (by norm_num)).add hb).div floor_inv).fit
    (by norm_num)
  have hc := (Growth.cap.add ((Growth.const 1).fit (by norm_num))).scale 2
  have hm := hc.mul hh.sq
  exact (Growth.cap.mul (((hh.sq.fit (by norm_num)).add hm).add
    ((Growth.const ((2*4)^2)).fit (by norm_num)))).fit (by norm_num)

theorem failure_rate (C : ℝ) : Bound (errorProb C) (-(5/2)) 0 := by
  have hi (a : ℝ) : Bound (fun n => a/(n:ℝ)^4) (-4) 0 := by
    apply ((monoBound (-4) 0).scale a).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,rpow_neg hn.1.le,div_eq_mul_inv]
  exact ((hi 2).fit (by norm_num)).add ((Growth.sample.mul
    ((((Growth.sample.sqrt.scale C).mul (Growth.const (exp 2))).mul (hi 4)))).fit (by norm_num))

theorem comparison (C : ℝ) : ∀ᶠ n : ℕ in atTop, cutoff n < n ∧
    ordinaryCost n + errorProb C n * roughCost n ≤ (n:ℝ)^(9/100:ℝ)/4 := by
  have hh := ordinary_rate.add (((failure_rate C).mul rough_rate).fit (by norm_num))
  have hr : Bound (fun n : ℕ => ((n:ℝ)^(9/100:ℝ))⁻¹) (-(9/100)) 0 := by
    apply (monoBound (-(9/100)) 0).rewrite
    filter_upwards [Growth.pos] with n hn
    simp [mon,rpow_neg hn.1.le]
  have hlim := (hh.div hr).vanish (by norm_num)
  have hcut := (Growth.cap.div invSample).vanish (by norm_num)
  filter_upwards [Growth.pos,hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hcut.eventually (gt_mem_nhds zero_lt_one)] with n hn h hc
  exact ⟨Nat.cast_lt (α:=ℝ) |>.mp ((div_lt_one hn.1).mp hc),
    by linarith [(div_le_iff₀ (rpow_pos_of_pos hn.1 (9/100))).mp h]⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

open MeasureTheory Segment.Variation.Width.Short.ScorePair
open Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing

variable {c M : ℝ}

theorem broad_trace (T : Tuning c M) : T.BroadTrace := by
  obtain ⟨C,hC⟩ := exception
  filter_upwards [comparison C,hC] with n hn he
  intro inst h ne i s
  exact (poisson_energy (config h T.D T.C T.P ne) i hn.1 (he i) s).trans hn.2

/-- At minimum width 1/n, the one-sample correction divided by the perfect
correction tends uniformly to one in mean on the growing count window. -/
theorem cic_consistency (hc : 0 < c) (hcM : c ≤ M) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) := by
  obtain ⟨T⟩ := Tuning.choose hc (hc.trans_le hcM)
  exact T.of_broad_trace hc hcM (broad_trace T)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
