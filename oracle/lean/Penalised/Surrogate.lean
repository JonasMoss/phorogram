module
public import Penalised.Value
import Mathlib.Tactic

/-! Quadratic comparison of the two minimum values, path by path.
The earlier tilt controls the bias of every minimiser, without
any measurable choice of that minimiser. -/

@[expose] public section
noncomputable section
namespace OracleCount.Penalised.Local

theorem Tiles.bias_range {a b : ℝ} {l : List Bin} (h : Tiles a b l) (W : Path) (θ : ℝ) :
    0 ≤ total (bias θ) l ∧ total (bias θ) l ≤ total (risk W θ) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    have hd : 0 < b-a := by linarith
    have hb : 0 ≤ bias θ (a,b) := by simp only [bias]; positivity
    have hn : 0 ≤ noise W (a,b) := by simp only [noise]; positivity
    exact ⟨add_nonneg hb ih.1, add_le_add (le_add_of_nonneg_right hn) ih.2⟩

/-- A left secant controls the realised risk uniformly over minimisers. -/
theorem risk_secant (θ p q t : ℝ) {n : ℕ} (W : Path) {l : List Bin}
    (hl : Tiles 0 n l) (he : value θ p q n W = total (cost W θ p q) l) :
    (q-t) * total (risk W θ) l ≤ value θ p q n W - value θ p t n W := by
  have hv := value_le θ p t W hl
  rw [total_tilt W θ p t] at hv
  rw [he, total_tilt W θ p q]
  linarith

theorem surrogate_bounds (θ p : ℝ) {q : ℝ} (hq : |q| ≤ 1/4) (n : ℕ) (W : Path) :
    0 ≤ (1-q)*value (θ/(1-q)) (p/(1-q)) 0 n W - value θ p q n W ∧
    (1-q)*value (θ/(1-q)) (p/(1-q)) 0 n W - value θ p q n W ≤
      8*q^2 * (value θ p q n W - value θ p (-1/2) n W) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hq
  have hd : 0 < 1-q := by linarith
  have hne : q ≠ 1 := by linarith
  constructor
  · obtain ⟨l,hl,he⟩ := attained (θ/(1-q)) (p/(1-q)) 0 n W
    rw [he, ← total_surrogate_scale W θ p hne, total_surrogate W θ p hne]
    exact sub_nonneg.mpr ((value_le θ p q W hl).trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sq_nonneg _) (hl.bias_range W θ).1) hd.le)))
  · obtain ⟨l,hl,he⟩ := attained θ p q n W
    have hv := mul_le_mul_of_nonneg_left (value_le (θ/(1-q)) (p/(1-q)) 0 W hl) hd.le
    rw [← total_surrogate_scale W θ p hne, total_surrogate W θ p hne, ← he] at hv
    have hs := risk_secant θ p q (-1/2) W hl he
    obtain ⟨hb,hr⟩ := hl.bias_range W θ
    have hb' : total (bias θ) l ≤ 4 * (value θ p q n W - value θ p (-1/2) n W) := by
      linarith [mul_nonneg (show 0 ≤ q - -1/4 by linarith) (hb.trans hr)]
    calc
      _ ≤ q^2 * total (bias θ) l / (1-q) := by linarith
      _ ≤ 2 * (q^2 * total (bias θ) l) := by
        apply (div_le_iff₀ hd).mpr
        linarith [mul_nonneg (mul_nonneg (sq_nonneg q) hb) (show 0 ≤ 1/2-q by linarith)]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg q)]

end OracleCount.Penalised.Local
