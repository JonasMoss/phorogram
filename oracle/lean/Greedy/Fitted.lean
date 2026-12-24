import Greedy.Theorem
import Greedy.Slope
import Greedy.PilotPath
import Greedy.PilotWindows
import Greedy.Drift

/-! # Recovery after fitting the slope and growing the trees on the same data

The slope drift is controlled by an envelope on the full support.
For u ≤ T its cost in a local window is proportional to u/T. For
larger windows it suffices to use its full cost.
-/

open Filter MeasureTheory OracleCount OracleCount.GeneralPilot GreedyLimits GreedyGeometry
  GreedyAffine GreedyCoverage GreedyDisplacement GreedySufficiency GreedyBridge GreedyEmpirical
open scoped Topology
noncomputable section
namespace GreedyMany

structure Fitted (b : ℝ) (js : ℕ → List ℕ) (F : Trees) : Prop where
  grows : ∀ᶠ n in atTop, Grows n (js n) (F n)
  graph : ∀ᶠ n in atTop, PilotGraph b n (F n)
  except : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n, X ∈ (F n).bad → clippedSlope X ≤ b/2

variable {b : ℝ} {js : ℕ → List ℕ} {F : Trees}

theorem Fitted.windows (h : Fitted b js F) (hb : 0 < b) (hb' : b ≤ 2) :
    TreeWindows (sampleLaw (line b)) js F := by
  have hf := GreedyAffine.density hb.le hb'
  obtain ⟨M,hM,hm⟩ := fixed_windows hf 6
  obtain ⟨W,hW,hw⟩ := fixed_windows hf 1
  let D := 36/b
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨h.grows,(2*D)^32*(M+W),W/(b/24)^32,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,h.graph,h.except] with n hn hg he
  have hn' : 0 < n := by omega
  obtain ⟨S,hs,hj,hS,hc⟩ := full_window hf hn hw
  have hbnd := hc.mono (fun _ hx => slope_bound hb.le hb' hn' hx.1 hx.2)
  refine ⟨?_,rare_slope hb hb' hn hs hj hS hbnd he⟩
  unfold WindowMoments
  simp only [show (4:ℕ)*8 = 32 by decide, show (2:ℕ)*8 = 16 by decide]
  intro x u hu
  have hu' : 0 < u := by linarith
  have ht : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast hn') (by norm_num)
  obtain ⟨p,q,hwin,ho⟩ := pilot_osc hb hb' hn' hg x u hu
  obtain ⟨R,hr,hi,hR,ha⟩ := hm n hn _ _ _ hu'
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) (by linarith)) hwin
  obtain ⟨Z,hz,hdom,hint,hmean⟩ :=
    drift_envelope (scale_pos hn') hu' hW hd hr hs hi hj hR hS

  classical
  let ok := fun X => X ∉ (F n).bad → Osc ((F n).rule X) (x-u) (x+2*u) (Z X)
  have good : ∀ᵐ X ∂sampleLaw (line b) n, ok X := by
    filter_upwards [ha,hbnd] with X hc' hs'
    intro hX v w hv hw' hv1 hv2 hw1 hw2
    exact (ho X hX _ _ (hr X) (hs X) hc' hs' v w hv hw' hv1 hv2 hw1 hw2).trans (hdom X)
  have fallback (X) : ∃ B : ℝ, 0 ≤ B ∧
      (X ∉ (F n).bad → Osc ((F n).rule X) (x-u) (x+2*u) B) := by
    by_cases hx : X ∈ (F n).bad
    · exact ⟨0,le_rfl,fun h' => (h' hx).elim⟩
    obtain ⟨B,hB,ho⟩ := pilot_bounded hb hb' hn' hg X hx
    exact ⟨B,hB,fun _ => ho _ _⟩
  choose B hB h' using fallback
  let O := fun X => if ok X then Z X else B X
  have heq : (fun X => O X ^ 32) =ᵐ[sampleLaw (line b) n] (fun X => Z X^32) := by
    filter_upwards [good] with X hx
    simp only [O,ite_eq_left hx]
  refine ⟨O,?_,?_,hint.congr heq.symm,(integral_congr_ae heq).trans_le hmean⟩
  · intro X
    unfold O
    split
    · exact hz X
    · exact hB X
  · intro X hx
    unfold O
    split
    · next hX => exact hX hx
    · exact h' X hx


/-- The trees and the refit both use the clipped estimate from this
sample. The comparison histogram P is a true-target pool minimizer. -/
theorem sharp_fitted {P H : Estimator} (hb : 0 < b) (hb' : b ≤ 2)
    (hs : Small js) (hd : Diverse js) (h1 : ∀ᶠ n in atTop, 1 ∈ js n)
    (ht : Fitted b js F)
    (hg : Representation b F (lossAt (line b) P) (grid b))
    (ha : Admissible (line b) (lossAt (line b) P))
    (hcmp : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n,
      MemLp (P n X) 2 unitVol ∧ MemLp (H n X) 2 unitVol ∧
      sqDist (H n X) (clippedPilot n X) ≤ sqDist (P n X) (clippedPilot n X) ∧
      oracleLoss (line b) X ≤ sqDist (H n X) (line b))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (lossAt (line b) H n) (sampleLaw (line b) n)) :
    Conclusion (line b) (lossAt (line b) H) (coefficient b) :=
  clipped hb hb' (affine_laws hb.le hb') hs hd h1 (ht.windows hb hb') hg ha hcmp hm

end GreedyMany
