module
public import GridCounts.StableRampChain
public import GridCounts.StableRampChord
import Mathlib.Tactic

/-! # Comparing interpolated heights throughout a cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
To pass from the nested grids to arbitrary times, each fixed path has
a finite Lipschitz constant. No uniform slope bound is needed.
-/

open Finset
open Set (Icc)
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {r : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

private theorem Route.rampHeight_lip (hx : Route S 0 r x j) (W : ℝ → ℝ) :
    ∃ B > (0:ℝ), ∀ p q : ℝ, 0 ≤ p → p ≤ q →
      |rampHeight W x j q - rampHeight W x j p| ≤ B*(q-p) := by
  let B := ∑ i ∈ range j, |edgeSlope W (x i) (x (i+1))|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B+1,by positivity,?_⟩
  intro p q hp hpq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show B ≤ B+1 by linarith) (sub_nonneg.mpr hpq))
  rw [hx.rampHeight_diff W hp hpq, rampLin, mul_comm B]
  unfold B
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hl := (ramp_step (a:=p) (b:=q) (hx.inc i (mem_range.mp hi)).le).1
  rw [abs_mul,abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_right (ramp_step_le hpq) (abs_nonneg _)

theorem Route.rampHeight_chain (hx : Route S 0 r x j) (hy : Route S 0 r y m) (W : ℝ → ℝ)
    {d H : ℝ} (hd : 0 < d) (hH : 0 < H) (i : ℕ)
    (hgrid : ∀ n l : ℕ, i*256^n ≤ l → l < (i+1)*256^n →
      let e := d/256^n
      |rampLin W (l*e) (((l:ℝ)+1)*e) x j - rampLin W (l*e) (((l:ℝ)+1)*e) y m| ≤ H/2^n)
    {z : ℝ} (hz : z ∈ Icc (i*d) (((i:ℝ)+1)*d)) :
    |(rampHeight W x j z - rampHeight W y m z) -
      (rampHeight W x j (i*d) - rampHeight W y m (i*d))| ≤ 512*H := by
  let f := fun v => rampHeight W x j v - rampHeight W y m v
  have he (p q : ℝ) : f q - f p =
      (rampHeight W x j q - rampHeight W x j p) -
        (rampHeight W y m q - rampHeight W y m p) := by unfold f; ring
  obtain ⟨B,hB,hx'⟩ := hx.rampHeight_lip W
  obtain ⟨C,hC,hy'⟩ := hy.rampHeight_lip W
  have hab : i*d < ((i:ℝ)+1)*d := by linarith only [hd]
  refine ramp_chain (f:=f) hab hH (add_pos hB hC) ?_ ?_ hz
  · intro p hp q _ hpq
    have hp' : 0 ≤ p := le_trans (by positivity) hp.1
    rw [he,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hx' p q hp' hpq) (hy' p q hp' hpq))
  intro n k hk
  let l := i*256^n+k
  let e := d/256^n
  have hl : l < (i+1)*256^n := by rw [add_mul,one_mul]; exact Nat.add_lt_add_left hk _
  have he' : 0 < e := by unfold e; positivity
  have h₁ : i*d+(k:ℝ)*((((i:ℝ)+1)*d-i*d)/256^n) = l*e := by
    unfold l e
    push_cast
    field_simp
    ring
  have h₂ : i*d+((k:ℝ)+1)*((((i:ℝ)+1)*d-i*d)/256^n) = ((l:ℝ)+1)*e := by
    unfold l e
    push_cast
    field_simp
    ring
  have hp : 0 ≤ l*e := by positivity
  have hpq : l*e ≤ ((l:ℝ)+1)*e := by linarith only [he']
  rw [h₁,h₂,he,hx.rampHeight_diff W hp hpq,hy.rampHeight_diff W hp hpq]
  exact hgrid n l (Nat.le_add_right _ _) hl

end OracleCount.GridCone
