module
public import GridCounts.StableCrossAlgebra
public import GridCounts.PricePsi
import Mathlib.Tactic

/-! # Slope thresholds with a prescribed set of small turns

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Deleting a knot in a signed-price optimum bounds the
slope change by a function of the two adjacent widths. Additional
small turns can be marked before testing the path.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real

def markWidth (t : ℝ) (x : ℕ → ℝ) (i : ℕ) := (x (i+1)-x i)*t^2

def markMass (t z : ℝ) := (1+1/√z)/(t^3*(1+z)^2)

def markBound (t a : ℝ) (P : Finset ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  let z := markWidth t x i
  let y := markWidth t x (i+1)
  if i ∈ P then a/t^2 else (z+y+1/√z+1/√y)/t^2

variable {S : Set ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {P : Finset ℕ}
  {t u β a A B v z y : ℝ} {j i : ℕ}

theorem markWidth_pos (ht : 0 < t) (hx : x i < x (i+1)) : 0 < markWidth t x i :=
  mul_pos (sub_pos.mpr hx) (sq_pos_of_pos ht)

theorem markMass_pos (ht : 0 < t) (hz : 0 < z) : 0 < markMass t z := by
  unfold markMass
  positivity

theorem markBound_pos (ht : 0 < t) (ha : 0 < a) (hx : x i < x (i+1))
    (hy : x (i+1) < x (i+2)) : 0 < markBound t a P x i := by
  have hz := markWidth_pos ht hx
  have hy' := markWidth_pos ht hy
  unfold markBound
  dsimp only
  split <;> positivity

private theorem mark_price (ht : 0 < t) (_hu : 0 < u) (hut : u*t^5 = 1) (hβ : |β| ≤ 1) :
    -(1/t^6) ≤ linePrice u β := by
  have he : (u^3)^((2:ℝ)/5) = 1/t^6 := by
    have hu' : u = 1/t^5 := (eq_div_iff (by positivity)).mpr hut
    rw [hu',one_div,inv_pow,inv_rpow (by positivity),← rpow_natCast_mul (by positivity),
      ← rpow_natCast_mul ht.le,show ((5:ℕ):ℝ)*(↑(3:ℕ)*((2:ℝ)/5)) = ↑(6:ℕ) by norm_num,
      rpow_natCast,one_div]
  rw [linePrice,he,← neg_one_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mp hβ).1 (by positivity)

theorem BestPath.mark_split (hx : BestPath S (fee W id (linePrice u β)) x j)
    (hi : i+2 ≤ j) :
    linePrice u β ≤ splitGain (x (i+1)-x i) (x (i+2)-x (i+1))
      |edgeTurn W (x i) (x (i+1)) (x (i+2))| := by
  let y (k : ℕ) := if k = 0 then x i else x (i+2)
  have hy (k : ℕ) (_ : k ≤ 1) : y k ∈ S := by
    unfold y
    split
    · exact hx.mem i (by omega)
    · exact hx.mem _ hi
  have hinc (k : ℕ) (hk : k < 1) : y k < y (k+1) := by
    rw [show k = 0 by omega]
    exact hx.mono (by omega : i < i+2) hi
  have h := hx.segment (by omega : i ≤ i+2) hi y 1 rfl rfl hy hinc
  rw [← pathCost_add _ _ (Nat.le_succ i) (Nat.le_succ (i+1)),pathCost_single,
    pathCost_single,show pathCost _ y 0 1 = _ from pathCost_single _ y 0] at h
  rw [← fee_splitGain W (hx.inc i (by omega)) (hx.inc _ hi)]
  simp only [fee,y,ite_true,ite_false,Nat.one_ne_zero,Nat.zero_add,add_zero] at h ⊢
  linarith only [h]

private theorem mark_slope_raw (ht : 0 < t) (hA : 0 < A) (hB : 0 < B)
    (h : -(1/t^6) ≤ splitGain A B v) :
    (v*t^2)^2 ≤ (A*t^2+B*t^2)^2/4 + 1/(A*t^2) + 1/(B*t^2) := by
  have he : (A*t^2+B*t^2)^2/4 + 1/(A*t^2) + 1/(B*t^2) - (v*t^2)^2 =
      (splitGain A B v + 1/t^6)*((A+B)/(A*B)*t^4) := by
    unfold splitGain
    field_simp
    ring
  rw [← sub_nonneg,he]
  exact mul_nonneg (by linarith only [h]) (by positivity)

private theorem mark_slope_add (hz : 0 < z) (hy : 0 < y) :
    (z+y)^2/4+1/z+1/y ≤ (z+y+1/√z+1/√y)^2 := by
  have h₁ : 0 ≤ (z+y)*(1/√z) := by positivity
  have h₂ : 0 ≤ (z+y+1/√z)*(1/√y) := by positivity
  have h₃ : (1/√z)^2 = 1/z := by rw [div_pow,sq_sqrt hz.le,one_pow]
  have h₄ : (1/√y)^2 = 1/y := by rw [div_pow,sq_sqrt hy.le,one_pow]
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg (z+y)]

theorem markBound_turn_centered (c : ℕ → ℝ) (hx : BestPath S (fee W id (linePrice u β)) x j)
    (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1) (hβ : |β| ≤ 1)
    (hp : ∀ i ∈ P, |edgeTurn W (x i) (x (i+1)) (x (i+2)) - c i| ≤ a/t^2)
    (i : ℕ) (hi : i ∈ Finset.range (j-1)) :
    |edgeTurn W (x i) (x (i+1)) (x (i+2)) - (if i ∈ P then c i else 0)| ≤ markBound t a P x i := by
  have hij : i+2 ≤ j := by have := Finset.mem_range.mp hi; omega
  have h₁ := hx.inc i (by omega)
  have h₂ := hx.inc _ hij
  unfold markBound
  dsimp only
  split_ifs with hm
  · exact hp i hm
  rw [sub_zero,le_div_iff₀ (by positivity)]
  have hm := mark_slope_raw ht (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    ((mark_price ht hu hut hβ).trans (hx.mark_split hij))
  exact le_of_sq_le_sq (hm.trans (mark_slope_add (markWidth_pos ht h₁)
    (markWidth_pos ht h₂))) (by have := markWidth_pos ht h₁; have := markWidth_pos ht h₂; positivity)

theorem markBound_turn (hx : BestPath S (fee W id (linePrice u β)) x j)
    (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1) (hβ : |β| ≤ 1)
    (hp : ∀ i ∈ P, |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ a/t^2)
    (i : ℕ) (hi : i ∈ Finset.range (j-1)) :
    |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ markBound t a P x i := by
  simpa only [ite_self,sub_zero] using markBound_turn_centered (P := P) (a := a)
    (fun _ => 0) hx ht hu hut hβ (by simpa only [sub_zero] using hp) i hi

end OracleCount.GridCone
