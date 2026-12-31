import MenuOrder.Knots

/-! # A block without knots

The optimal chain for the noise g is changed so that it has no knot strictly between l and r. The
extra cost is at most a constant times the length of the block times the ranges at the knots that
are lost (`no_knots`). The new chain also serves for a second noise with the same sums outside the
block. -/

open Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess

variable {α g g' w w' : ℕ → ℝ} {i j k l q r m M : ℕ} {T : ℝ}

/-- Squares about the values a and s, summed over the cells before j. -/
def quad (α g : ℕ → ℝ) (a s : ℝ) (j : ℕ) : ℝ := psum (fun l => (α l - a)^2) j + (2*s*psum g j - s^2*j)

theorem bias_ref (α : ℕ → ℝ) (h : i < j) (a : ℝ) :
    psum (fun l => (α l - a)^2) j - psum (fun l => (α l - a)^2) i =
      (psum (fun l => α l ^ 2) j - psum (fun l => α l ^ 2) i) -
        (psum α j - psum α i)^2 / ((j:ℝ) - i) + ((j:ℝ) - i) * (MeshExcess.slope α i j - a)^2 := by
  have hp := len_pos h
  have e (m : ℕ) : psum (fun l => (α l - a)^2) m =
      psum (fun l => α l ^ 2) m - 2*a*psum α m + a^2*m := by
    induction m with
    | zero => simp [psum_zero]
    | succ m ih => rw [psum_succ, ih, psum_succ, psum_succ]; push_cast; ring
  rw [e, e, MeshExcess.slope]; field_simp; ring

/-- The base cost of a bin against `quad`. -/
theorem base_quad (α g : ℕ → ℝ) (h : i < j) (a s : ℝ) :
    base α g i j = quad α g a s j - quad α g a s i - ((j:ℝ) - i) * (MeshExcess.slope α i j - a)^2 +
      ((j:ℝ) - i) * (MeshExcess.slope g i j - s)^2 := by
  have hp := len_pos h
  have h1 := bias_ref α h a
  have h2 : base α g i j = ((psum (fun l => α l ^ 2) j - psum (fun l => α l ^ 2) i) -
      (psum α j - psum α i)^2 / ((j:ℝ) - i)) + (psum g j - psum g i)^2/((j:ℝ) - i) := by
    unfold base; ring
  rw [h2]
  unfold quad
  have h3 : (psum g j - psum g i)^2/((j:ℝ) - i) = 2*s*(psum g j - psum g i) - s^2*((j:ℝ) - i) +
      ((j:ℝ) - i) * (MeshExcess.slope g i j - s)^2 := by
    rw [MeshExcess.slope]; field_simp; ring
  linarith

theorem base_ge_quad (α g : ℕ → ℝ) (h : i < j) {a s F : ℝ} (ha : |MeshExcess.slope α i j - a| ≤ F) :
    quad α g a s j - quad α g a s i - ((j:ℝ) - i) * F^2 ≤ base α g i j := by
  have hp := len_pos h
  rw [base_quad α g h a s]
  have h1 : (MeshExcess.slope α i j - a)^2 ≤ F^2 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have := mul_le_mul_of_nonneg_left h1 hp.le
  have : 0 ≤ ((j:ℝ) - i) * (MeshExcess.slope g i j - s)^2 := by positivity
  linarith

/-- The bins between two knots of the chain. -/
theorem mid_ge {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → base α g i j ≤ c i j) (hq : On c m q)
    {a s F : ℝ} (ha : ∀ j, On c m j → q < j → |MeshExcess.slope α (prev c j) j - a| ≤ F) :
    opt c q + (quad α g a s m - quad α g a s q - ((m:ℝ) - q) * F^2) ≤ opt c m := by
  let f (j : ℕ) : ℝ := quad α g a s j - j*F^2
  have h1 := binSum_tail c hq
  have h2 := binSum_tail (fun i j => f j - f i) hq
  rw [binSum_telescope, binSum_telescope] at h2
  have h3 : binSum c (fun i j => if q ≤ i then f j - f i else 0) m ≤
      binSum c (fun i j => if q ≤ i then c i j else 0) m := by
    refine binSum_mono_on fun j h4 h5 => ?_
    have h6 := prev_lt c h5
    split_ifs with h7
    · have := base_ge_quad α g h6 (s := s) (ha j h4 (by omega))
      have := hc _ _ h6
      simp only [f]; linarith
    · exact le_rfl
  rw [binSum_self, binSum_self] at h1
  simp only [f] at h2 h3
  linarith

/-- Moving the last knot q of a block to its left end l. The first bin i, …, q₁-1 and the last bin
q, …, j-1 are long. -/
theorem move_knot {u₁ u₂ w₁ w₂ x X G₁ G₂ b F : ℝ} (hT : 1 ≤ T) (hF : 0 < F) (hFT : F ≤ T) (hb : 1 ≤ b)
    (hu1 : 0 ≤ u₁) (hu2 : 0 ≤ u₂) (hu1b : u₁ ≤ b) (hu2b : u₂ ≤ b) (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (h1 : (2*T+1)*b < w₁*F) (h2 : (2*T+1)*b < w₂*F) (hx : |x| ≤ T*b) (hX : |X| ≤ T*b)
    (hs1 : |G₁/w₁| ≤ T) (hs2 : |G₂/w₂| ≤ T) (hs : |G₁/w₁ - G₂/w₂| ≤ F) :
    0 < w₁ - u₁ ∧ 1/(w₁ - u₁) ≤ 2*F ∧
    (G₁-x)^2/(w₁-u₁) + (G₂+X)^2/(w₂+u₂) ≤ G₁^2/w₁ + G₂^2/w₂ +
      (2*(G₂/w₂)*(X-x) - (G₂/w₂)^2*(u₂-u₁)) + 10*T*b*F := by
  have hT0 : 0 < T := by linarith
  have hb0 : 0 < b := by linarith
  have k1 : 2*b < w₁ := by
    refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ h1) hF.le
    nlinarith
  have hw : w₁/2 ≤ w₁ - u₁ := by linarith
  have hp : 0 < w₁ - u₁ := by linarith
  have k2 : 1/(w₁-u₁) ≤ 2*F/((2*T+1)*b) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith
  have k3 : 1/(w₂+u₂) ≤ F/((2*T+1)*b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨hp, k2.trans (div_le_self (by positivity) (by nlinarith)), ?_⟩
  set s := G₁/w₁ with hsd
  set t := G₂/w₂ with htd
  have e1 : (G₁-x)^2/(w₁-u₁) = G₁^2/w₁ - 2*s*x + s^2*u₁ + (x - s*u₁)^2*(1/(w₁-u₁)) := by
    rw [hsd]; field_simp; ring
  have e2 : (G₂+X)^2/(w₂+u₂) = G₂^2/w₂ + 2*t*X - t^2*u₂ + (X - t*u₂)^2*(1/(w₂+u₂)) := by
    rw [htd]; field_simp; ring
  have r {y v z : ℝ} (hy : |y| ≤ T*b) (hv : |v| ≤ T) (hz : 0 ≤ z) (hzb : z ≤ b) :
      (y - v*z)^2 ≤ 4*T^2*b^2 := by
    have h3 : |v*z| ≤ T*b := by
      rw [abs_mul, abs_of_nonneg hz]; exact mul_le_mul hv hzb hz hT0.le
    have h4 : |y - v*z| ≤ 2*(T*b) := (abs_sub _ _).trans (by linarith)
    calc (y - v*z)^2 ≤ (2*(T*b))^2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
      _ = _ := by ring
  have m1 := mul_le_mul (r hx hs1 hu1 hu1b) k2 (by positivity) (by positivity)
  have m2 := mul_le_mul (r hX hs2 hu2 hu2b) k3 (by positivity) (by positivity)
  have q1 : 4*T^2*b^2*(2*F/((2*T+1)*b)) ≤ 4*T*b*F := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 ≤ T*b^2*F := by positivity
    nlinarith
  have q2 : 4*T^2*b^2*(F/((2*T+1)*b)) ≤ 2*T*b*F := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 ≤ T*b^2*F := by positivity
    nlinarith
  have l1 : (s^2 - t^2)*u₁ ≤ 2*T*b*F := by
    have h3 : |(s-t)*(s+t)*u₁| ≤ F*(2*T)*b := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu1]
      have : |s+t| ≤ 2*T := (abs_add_le _ _).trans (by linarith)
      gcongr
    have := le_abs_self ((s-t)*(s+t)*u₁)
    have e : (s^2 - t^2)*u₁ = (s-t)*(s+t)*u₁ := by ring
    linarith
  have l2 : -(2*((s-t)*x)) ≤ 2*T*b*F := by
    have h3 : |(s-t)*x| ≤ F*(T*b) := by rw [abs_mul]; gcongr
    have := neg_abs_le ((s-t)*x)
    linarith
  rw [e1, e2]
  have e : G₁^2/w₁ - 2*s*x + s^2*u₁ + (x - s*u₁)^2*(1/(w₁-u₁)) + (G₂^2/w₂ + 2*t*X - t^2*u₂ +
      (X - t*u₂)^2*(1/(w₂+u₂))) = G₁^2/w₁ + G₂^2/w₂ + (2*t*(X-x) - t^2*(u₂-u₁)) +
      ((s^2 - t^2)*u₁ + -(2*((s-t)*x)) + (x - s*u₁)^2*(1/(w₁-u₁)) + (X - t*u₂)^2*(1/(w₂+u₂))) := by
    ring
  rw [e]
  linarith

end OracleCount.MenuOrder
