module
public import HaarRisk.Transfer
import Mathlib.Tactic

/-! Reconstruction of a keep/kill Haar estimator and equality between its
integrated squared error and the coordinate loss in the information bound. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

variable {n : ℕ} {f : ℝ → ℝ} {η l r t : ℝ} {T : Tree}

/-- A retained split adds child empirical mean minus parent empirical mean
to the current level. Boundary point values use the left limit. -/
def Tree.synth (X : Fin n → ℝ) (keep : ℝ → ℝ → ℝ → Bool)
    (l r c : ℝ) : Tree → ℝ → ℝ
  | .leaf, _ => c
  | .split t L R, x =>
    if x ≤ t then L.synth X keep l t
      (if keep l t r then sampleHeight X l t + (c - sampleHeight X l r) else c) x
    else R.synth X keep t r
      (if keep l t r then sampleHeight X t r + (c - sampleHeight X l r) else c) x

def Tree.reconstruct (X : Fin n → ℝ) (keep : ℝ → ℝ → ℝ → Bool)
    (l r : ℝ) (T : Tree) := T.synth X keep l r (sampleHeight X l r)

private theorem offset (hf : Continuous f) (X : Fin n → ℝ) (hw : l < r) (d : ℝ) :
    (∫ x in l..r, (f x - (sampleHeight X l r + d))^2) - bias f l r =
      massErr f X l r ^2/(r-l) + 2*d*massErr f X l r + (r-l)*d^2 := by
  have h := loss_centered hf (X := X) hw (sampleHeight X l r + d)
  rw [binLossOf_bias hf X hw, sampleHeight, add_mul,
    div_mul_cancel₀ _ (sub_pos.mpr hw).ne',
    show prim f r - prim f l - (sampleMass X l r + d*(r-l)) =
      -(massErr f X l r + d*(r-l)) by unfold massErr; ring, neg_sq] at h
  have hh : (massErr f X l r + d*(r-l))^2/(r-l) =
      massErr f X l r ^2/(r-l) + 2*d*massErr f X l r + (r-l)*d^2 := by
    have := sub_pos.mpr hw
    field_simp
    ring
  rw [← hh, sampleHeight]
  linarith

private theorem synth_loss (hf : Continuous f) (hv : T.Valid η l r) (hn : 0 < n)
    (X : Fin n → ℝ) (keep : ℝ → ℝ → ℝ → Bool) (c : ℝ) :
    IntervalIntegrable (fun x => (f x - T.synth X keep l r c x)^2) volume l r ∧
    (∫ x in l..r, (f x - T.synth X keep l r c x)^2) =
      (∫ x in l..r, (f x - c)^2) - bias f l r +
      T.fold (fun u t v => (if keep u t v then noiseEnergy f X u t v
        else trueEnergy f n u t v) / n) (bias f) l r := by
  induction T generalizing l r c with
  | leaf =>
    simp only [Tree.synth, Tree.fold, sub_add_cancel]
    exact ⟨((hf.sub continuous_const).pow 2).intervalIntegrable _ _, trivial⟩
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    let d := c - sampleHeight X l r
    let u := if keep l t r then sampleHeight X l t + d else c
    let v := if keep l t r then sampleHeight X t r + d else c
    let F := fun x => (f x - (Tree.split t L R).synth X keep l r c x)^2
    have eL : EqOn (fun x => (f x - L.synth X keep l t u x)^2) F (uIoc l t) := by
      rw [uIoc_of_le hl.le]
      intro x hx
      simp only [F, Tree.synth, ite_eq_left hx.2]; rfl
    have eR : EqOn (fun x => (f x - R.synth X keep t r v x)^2) F (uIoc t r) := by
      rw [uIoc_of_le hr.le]
      intro x hx
      simp only [F, Tree.synth, ite_eq_right (not_le.mpr hx.1)]; rfl
    obtain ⟨iL,qL⟩ := ih hL u
    obtain ⟨iR,qR⟩ := jh hR v
    have jL := IntervalIntegrable.congr eL iL
    have jR := IntervalIntegrable.congr eR iR
    refine ⟨jL.trans jR, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals jL jR,
      intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hx => eL.symm hx),
      intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hx => eR.symm hx), qL, qR, Tree.fold]
    unfold u v
    split_ifs
    · have hp := offset hf X (hl.trans hr) d
      rw [show sampleHeight X l r + d = c by unfold d; ring] at hp
      have he : massErr f X l r = massErr f X l t + massErr f X t r := by
        unfold massErr; rw [← sampleMass_split X hl.le hr.le]; ring
      rw [noiseEnergy, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
      linarith only [hp, offset hf X hl d, offset hf X hr d, congrArg (fun a => 2*d*a) he]
    · have hc : Continuous (fun x => (f x - c)^2) := by fun_prop
      rw [trueEnergy, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable l t) (hc.intervalIntegrable t r)]
      ring

theorem contrastLoss_eq (hf : Continuous f) (hv : T.Valid η l r) (hn : 0 < n)
    (X : Fin n → ℝ) (keep : ℝ → ℝ → ℝ → Bool) :
    T.contrastLoss f X keep l r = ∫ x in l..r, (f x - T.reconstruct X keep l r x)^2 := by
  rw [Tree.reconstruct, (synth_loss hf hv hn X keep _).2, Tree.contrastLoss,
    ← binLossOf, binLossOf_bias hf X hv.lt]
  ring

end OracleCount.HaarRisk
