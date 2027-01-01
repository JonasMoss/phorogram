import Survey.ClosePairs
import ShortBins.Example

/-! The hypotheses of `Survey.close_pairs` hold for f = ½ + x and w = (n+1)^(-3/2), and the axioms. The limit is then
3^(-1/3). Run with `lake env lean oracle/lean/Survey/ClosePairsCheck.lean`. -/

open MeasureTheory Set Filter Survey OracleCount
open scoped Topology

example : ∃ c : ∀ n : ℕ, Survey.Fits (((n:ℝ)+1)^(-(3/2):ℝ)) n,
    (∀ (n : ℕ) k, Fit (((n:ℝ)+1)^(-(3/2):ℝ)) (1/((n:ℝ)+1)) (c n k)) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2 * ((n:ℝ)+1)^(-(3/2):ℝ))^(2/3:ℝ) *
      ∫ X, Survey.hindsight line (c n) X ∂samples line n) atTop (𝓝 (3^(-1/3:ℝ))) := by
  have hw (n : ℕ) : 0 < ((n:ℝ)+1)^(-(3/2):ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have fits (n : ℕ) : ∃ c : Survey.Fits (((n:ℝ)+1)^(-(3/2):ℝ)) n,
      ∀ k, Fit (((n:ℝ)+1)^(-(3/2):ℝ)) (1/((n:ℝ)+1)) (c k) := by
    choose c h1 h2 using fun k : Survey.Numbers (((n:ℝ)+1)^(-(3/2):ℝ)) =>
      BinNumber.exists_nearBest n (hw n) k.2.1 k.2.2 (τ := 1/((n:ℝ)+1)) (by positivity)
    exact ⟨c, fun k => fit_iff.mpr ⟨h1 k, h2 k⟩⟩
  choose c hc using fits
  refine ⟨c, hc, ?_⟩
  have hr : ShortBins.InRange (1/20) fun n : ℕ => ((n:ℝ)+1)^(-(3/2):ℝ) :=
    ⟨by norm_num, ShortBins.width_example⟩
  have h := close_pairs line_density line_notUniform (fun x hx => by unfold line; linarith [hx.1])
    (show (0:ℝ) < 1/20 by norm_num) ShortBins.width_example (τ := fun n => 1/((n:ℝ)+1)) ?_ hc
  · have e : deriv line = fun _ => 1 := by funext x; unfold line; simp
    simpa [e] using h
  refine squeeze_zero' (Eventually.of_forall fun n => by have := hw n; positivity) ?_
    (hr.power (a := 2/3) (b := 1) (by norm_num) (by norm_num))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have := hw n
  unfold ShortBins.uu
  rw [Real.rpow_neg_one, one_div]; gcongr; linarith

#print axioms close_pairs
