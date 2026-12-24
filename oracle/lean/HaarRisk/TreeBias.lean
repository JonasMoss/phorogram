module
public import HaarRisk.Tree
import Mathlib.Tactic

/-! Deterministic truncation of a tree. The increment function B may
already include the empirical or Gaussian noise normalization. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk GeneralPilot

def treeCost (f B : ℝ → ℝ) (m l r : ℝ) :=
  m^2 * bias f l r + (B r-B l)^2/(r-l)

def treeEnergy (g : ℝ → ℝ) (m d l r : ℝ) :=
  m^2*d^2 * ∫ x in l..r, g x^2

variable {f g : ℝ → ℝ} {m d η l t r : ℝ} {T : Tree}

theorem treeEnergy_add (hD : Dens f g) (l t r : ℝ) :
    treeEnergy g m d l t + treeEnergy g m d t r = treeEnergy g m d l r := by
  unfold treeEnergy
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (hD.sq l t) (hD.sq t r)]

theorem treeEnergy_nonneg (hlr : l ≤ r) : 0 ≤ treeEnergy g m d l r :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _)

theorem bias_split_le (hf : Continuous f) (hl : l < t) (hr : t < r) :
    bias f l t + bias f t r ≤ bias f l r := by
  have h := trueEnergy_nonneg hf 1 hl hr
  simp only [trueEnergy,Nat.cast_one,one_mul] at h
  linarith

theorem increment_split_le (B : ℝ → ℝ) (hl : l < t) (hr : t < r) :
    (B r-B l)^2/(r-l) ≤ (B t-B l)^2/(t-l) + (B r-B t)^2/(r-t) := by
  have h1 := sub_pos.mpr hl
  have h2 := sub_pos.mpr hr
  have h3 := sub_pos.mpr (hl.trans hr)
  have he : (B t-B l)^2/(t-l) + (B r-B t)^2/(r-t) - (B r-B l)^2/(r-l) =
      ((r-t)*(B t-B l)-(t-l)*(B r-B t))^2/((t-l)*(r-t)*(r-l)) := by
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

theorem increment_le_fold (B : ℝ → ℝ) (hv : T.Valid η l r) :
    (B r-B l)^2/(r-l) ≤ T.fold (fun _ _ _ => 0) (treeCost f B m) l r := by
  induction T generalizing l r with
  | leaf =>
    rw [Tree.fold,treeCost]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (SharpRisk.bias_nonneg hv.lt.le))
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    rw [Tree.fold,zero_add]
    exact (increment_split_le B hl hr).trans (add_le_add (ih hL) (jh hR))

/-- Stopping at any node of width at most d costs at most its local
derivative energy multiplied by (m d)², uniformly in the increments. -/
theorem treeCost_short (hD : Dens f g) (B : ℝ → ℝ) (hv : T.Valid η l r) (hd : r-l ≤ d) :
    treeCost f B m l r ≤ T.fold (fun _ _ _ => 0) (treeCost f B m) l r + treeEnergy g m d l r := by
  rw [treeCost,add_comm]
  refine add_le_add (increment_le_fold B hv) ?_
  rw [treeEnergy,mul_assoc]
  have he : 0 ≤ ∫ x in l..r, g x^2 :=
    intervalIntegral.integral_nonneg_of_forall hv.lt.le fun _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_left ((bias_le_energy hD hv.lt.le).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hv.lt.le) hd 2) he))
    (sq_nonneg _)

end OracleCount.HaarRisk
