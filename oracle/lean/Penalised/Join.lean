module
public import Penalised.Local
import Mathlib.Tactic

/-! The cross term uses increments: an affine recentering of the observation
at a deterministic boundary leaves the local optimisation problem unchanged. -/
open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.Penalised.Local

def translate (m : ℕ) (e : Bin) : Bin := (e.1 + m,e.2 + m)

theorem Tiles.translate_right {a b : ℝ} {l : List Bin} (h : Tiles a b l) (m : ℕ) :
    Tiles (a+m) (b+m) (l.map (translate m)) := by
  induction h with
  | nil => exact .nil _
  | cons hab _ ih => exact .cons (by linarith) ih

theorem Tiles.join {a b c : ℝ} {l k : List Bin} (h : Tiles a b l) (hk : Tiles b c k) :
    Tiles a c (l ++ k) := by
  induction h with
  | nil => exact hk
  | cons hab _ ih => exact .cons hab (ih hk)

theorem translate_cost (m : ℕ) (W : Path) (θ p q : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cost W θ p q (translate m (a,b)) = cost (shift m W) θ p q (a,b) := by
  have hs : (∫ x in a..b, shift m W x) =
      (∫ x in a+(m:ℝ)..b+m, W x) - (b-a)*W m := by
    calc
      _ = ∫ x in a..b, W (x + m) - W m := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hab] at hx
        simp [shift,max_eq_left (ha.trans hx.1)]
      _ = _ := by
        rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          intervalIntegrable_const, intervalIntegral.integral_comp_add_right,
          intervalIntegral.integral_const,smul_eq_mul]
  simp only [cost,bias,noise,cross,translate,hs]
  simp only [shift,ContinuousMap.coe_mk,max_eq_left ha,max_eq_left (ha.trans hab)]
  rw [show b+(m:ℝ)-(a+m) = b-a by ring]
  ring

theorem Tiles.translate_total {a b : ℝ} {l : List Bin} (h : Tiles a b l) (ha : 0 ≤ a)
    (m : ℕ) (W : Path) (θ p q : ℝ) :
    total (cost W θ p q) (l.map (translate m)) = total (cost (shift m W) θ p q) l := by
  induction h with
  | nil => rfl
  | @cons a b c l hab _ ih =>
    simp only [List.map_cons]
    change cost W θ p q (translate m (a,b)) + total _ _ = cost _ _ _ _ (a,b) + total _ _
    rw [translate_cost m W θ p q ha (by linarith : a ≤ b), ih (by linarith)]

theorem join_cost {m n : ℕ} {l k : List Bin} (hl : Tiles 0 m l) (hk : Tiles 0 n k)
    (W : Path) (θ p q : ℝ) :
    ∃ j, Tiles 0 (↑(m+n) : ℝ) j ∧ total (cost W θ p q) j =
      total (cost W θ p q) l + total (cost (shift m W) θ p q) k := by
  have hs := hk.translate_right m
  rw [zero_add, add_comm, ← Nat.cast_add] at hs
  refine ⟨_,hl.join hs,?_⟩
  rw [← hk.translate_total le_rfl m W]
  simp [total]

end OracleCount.Penalised.Local
