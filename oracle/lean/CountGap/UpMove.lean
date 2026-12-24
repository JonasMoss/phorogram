module

public import CountGap.UpChain
public import CountGap.UpTree
import Mathlib.Tactic

/-! # The cost of moving the knots of a good partition, and the bound for one path

`move_cost`: the knots p r of a partition move to t r. If the slopes of the bins change little at
each knot, the first order terms are small. `tree_le`: for one path B with |B x - B y|² ≤ R|x-y| at
the points in use, some tree costs at most the optimum on the mesh plus an error of order ν = √δ
per unit length, up to powers of R and the number of levels. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk HaarRisk

/-- One bin, if its ends move. -/
private theorem cell_move {a Δ ξ d : ℝ} (ha : 0 < a) (hξ : |ξ| ≤ a/2) :
    (a+ξ)^3/12 + (Δ+d)^2/(a+ξ) ≤ a^3/12 + Δ^2/a + (2*(Δ/a)*d - (Δ/a)^2*ξ) +
      4/a*(d^2 + (Δ/a)^2*ξ^2) + a^2/2*|ξ| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hξ
  have h3 : 0 < a+ξ := by linarith
  set s := Δ/a with hs
  have hΔ : Δ = s*a := by rw [hs]; field_simp
  have e1 : Δ^2/a = s^2*a := by rw [hΔ]; field_simp
  have e2 : (Δ+d)^2/(a+ξ) = s^2*a + (2*s*d - s^2*ξ) + (d - s*ξ)^2/(a+ξ) := by
    rw [hΔ]; field_simp; ring
  have h4 : (d - s*ξ)^2/(a+ξ) ≤ 4/a*(d^2+s^2*ξ^2) := by
    rw [div_le_iff₀ h3]
    have h5 : 4/a*(d^2+s^2*ξ^2)*(a/2) = 2*(d^2+s^2*ξ^2) := by field_simp; ring
    have h6 : 4/a*(d^2+s^2*ξ^2)*(a/2) ≤ 4/a*(d^2+s^2*ξ^2)*(a+ξ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [sq_nonneg (d+s*ξ)]
  have h5 : (a+ξ)^3/12 ≤ a^3/12 + a^2/2*|ξ| := by
    have h6 := le_abs_self ξ
    have h7 := abs_nonneg ξ
    have h8 : ξ^2 = |ξ|^2 := (sq_abs ξ).symm
    have h9 : ξ^3 ≤ |ξ|^3 := (le_abs_self _).trans_eq (abs_pow ξ 3)
    have h10 : |ξ|^2 ≤ a/2*|ξ| := by nlinarith
    have h11 : |ξ|^3 ≤ (a/2)^2*|ξ| := by
      have := mul_le_mul_of_nonneg_left h10 h7
      nlinarith [mul_nonneg h7 (by linarith : 0 ≤ a/2 - |ξ|)]
    have h12 : a^2*ξ ≤ a^2*|ξ| := mul_le_mul_of_nonneg_left h6 (sq_nonneg a)
    have h13 : a*ξ^2 ≤ a*(a/2*|ξ|) := by rw [h8]; exact mul_le_mul_of_nonneg_left h10 ha.le
    nlinarith [mul_nonneg (sq_nonneg a) h7]
  rw [e1, e2]
  linarith

/-- Terms at the ends of the bins, sorted by knots. -/
private theorem sum_ends (L X : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ Finset.range n, (L r + X r) =
      L 0 + X (n-1) + ∑ r ∈ Finset.Ioo 0 n, (L r + X (r-1)) := by
  induction n, hn using Nat.le_induction with
  | base => rw [show Finset.Ioo 0 (Nat.succ 0) = ∅ by rfl]; simp
  | succ n h0 ih =>
    have h4 : Finset.Ioo 0 (n+1) = insert n (Finset.Ioo 0 n) := by ext; simp; omega
    rw [Finset.sum_range_succ, ih, h4, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    ring

section
variable {p t e : ℕ → ℝ} {B : ℝ → ℝ} {n : ℕ} {θ H R ν : ℝ}

/-- The error at one knot. -/
private theorem knot_err {a b s s' τ x d : ℝ} (hθ : 0 < θ) (hν : 0 < ν) (hνθ : ν ≤ θ)
    (hθ1 : θ ≤ 1) (hR : 1 ≤ R) (hH : 1 ≤ H) (ha : 0 < a) (hb : 0 < b) (haH : a ≤ H) (hbH : b ≤ H)
    (hab : θ ≤ a*b) (hκ : |s' - s| ≤ (a+b)/2) (hs : s^2 ≤ R*H/θ) (hs' : s'^2 ≤ R*H/θ)
    (hd : 1 ≤ d) (hτ : |τ| ≤ ν^2*d) (hτ' : |τ| ≤ θ/H/4) (hx : x^2 ≤ R*|τ|) :
    (-(2*s'*x) + s'^2*τ + 8/b*(x^2 + R*H/θ*τ^2) + b^2/2*|τ|) +
      (2*s*x - s^2*τ + 8/a*(x^2 + R*H/θ*τ^2) + a^2/2*|τ|) ≤ (a+b)*(13*R*H*ν*d) := by
  set Q := R*H/θ with hQ
  have hν1 : ν ≤ 1 := hνθ.trans hθ1
  have hRH : 1 ≤ R*H := one_le_mul_of_one_le_of_one_le hR hH
  have hQ1 : 1 ≤ Q := (one_le_div hθ).2 (hθ1.trans hRH)
  have h0 := abs_nonneg τ
  have hp : 0 < a+b := by positivity
  have hνd : 0 < ν*d := by positivity
  -- the basic sizes
  have b1 : |x| ≤ R*(ν*d) := by
    refine abs_le_of_sq_le_sq (hx.trans ?_) (by positivity)
    have h1 : R*|τ| ≤ R*(ν^2*d) := mul_le_mul_of_nonneg_left hτ (by linarith)
    have h2 : R*(ν^2*d) ≤ R^2*(ν^2*d^2) := by
      have : ν^2*d ≤ ν^2*d^2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg ν)
      have h3 : R ≤ R^2 := by nlinarith
      have h4 : 0 ≤ ν^2*d := by positivity
      exact mul_le_mul h3 this h4 (by positivity)
    calc _ ≤ _ := h1.trans h2
      _ = _ := by ring
  have b2 : |τ|/θ ≤ ν*d := by
    rw [div_le_iff₀ hθ]
    refine hτ.trans ?_
    have := mul_le_mul_of_nonneg_left hνθ hνd.le
    nlinarith
  have b3 : |τ| ≤ ν*d := by
    refine le_trans ?_ b2
    rw [le_div_iff₀ hθ]; nlinarith
  have b4 : Q*|τ| ≤ R*H*(ν*d) := by
    rw [hQ, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left b2 (by linarith)
  have b5 : x^2/θ ≤ R*(ν*d) := by
    refine (div_le_div_of_nonneg_right hx hθ.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left b2 (by linarith)
  have b6 : Q*τ^2/θ ≤ R*(ν*d)/4 := by
    have h1 : Q*τ^2 ≤ R*|τ|/4 := by
      rw [← sq_abs, pow_two, ← mul_assoc]
      have h2 : Q*|τ| ≤ Q*(θ/H/4) := mul_le_mul_of_nonneg_left hτ' (by linarith)
      have h3 : Q*(θ/H/4) = R/4 := by rw [hQ]; field_simp
      calc _ ≤ R/4*|τ| := mul_le_mul_of_nonneg_right (h2.trans_eq h3) h0
        _ = _ := by ring
    refine (div_le_div_of_nonneg_right h1 hθ.le).trans ?_
    have : R*|τ|/4/θ = R*(|τ|/θ)/4 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ R)
    linarith
  have b7 : 1/a + 1/b ≤ (a+b)/θ := by
    rw [show 1/a+1/b = (a+b)/(a*b) by field_simp; ring]
    exact div_le_div_of_nonneg_left hp.le hθ hab
  -- the four terms
  have c1 : 2*(s-s')*x ≤ (a+b)*(R*(ν*d)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_sub_comm]
    have := mul_le_mul hκ b1 (abs_nonneg x) (by positivity)
    linarith
  have c2 : (s'^2-s^2)*τ ≤ (a+b)*(R*H*(ν*d)) := by
    have h1 {y : ℝ} (hy : y^2 ≤ Q) : |y| ≤ Q :=
      abs_le_of_sq_le_sq (hy.trans (by nlinarith)) (by linarith)
    have h2 : |s'+s| ≤ 2*Q := (abs_add_le _ _).trans (by linarith [h1 hs, h1 hs'])
    have h3 : |s'-s| * |s'+s| ≤ (a+b)/2*(2*Q) := mul_le_mul hκ h2 (abs_nonneg _) (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, show s'^2-s^2 = (s'-s)*(s'+s) by ring, abs_mul]
    calc _ ≤ (a+b)/2*(2*Q)*|τ| := mul_le_mul_of_nonneg_right h3 h0
      _ = (a+b)*(Q*|τ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b4 hp.le
  have c3 : (8/a+8/b)*(x^2 + Q*τ^2) ≤ (a+b)*(10*(R*(ν*d))) := by
    have h1 : 0 ≤ x^2 + Q*τ^2 := by positivity
    calc _ = 8*((1/a+1/b)*(x^2 + Q*τ^2)) := by ring
      _ ≤ 8*((a+b)/θ*(x^2 + Q*τ^2)) := by gcongr
      _ = (a+b)*(8*(x^2/θ + Q*τ^2/θ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hp.le
  have c4 : (a^2+b^2)/2*|τ| ≤ (a+b)*(H*(ν*d)) := by
    have h1 : (a^2+b^2)/2 ≤ (a+b)*H := by nlinarith
    calc _ ≤ (a+b)*H*(ν*d) := mul_le_mul h1 b3 h0 (by positivity)
      _ = _ := by ring
  have d1 : R*(ν*d) ≤ R*H*(ν*d) := by nlinarith [mul_pos (by linarith : 0 < R) hνd]
  have d2 : H*(ν*d) ≤ R*H*(ν*d) := by nlinarith [mul_pos (by linarith : 0 < H) hνd]
  have d3 : R*(ν*d) + R*H*(ν*d) + 10*(R*(ν*d)) + H*(ν*d) ≤ 13*R*H*ν*d := by linarith
  have := mul_le_mul_of_nonneg_left d3 hp.le
  linarith

/-- **Moving the knots.** -/
theorem move_cost (hn : 0 < n) (hθ : 0 < θ) (hν : 0 < ν) (hνθ : ν ≤ θ) (hθ1 : θ ≤ 1) (hR : 1 ≤ R)
    (hH : 1 ≤ H) (hp : ∀ r < n, θ/H ≤ p (r+1) - p r ∧ p (r+1) - p r ≤ H)
    (hB : ∀ r < n, (B (p (r+1)) - B (p r))^2 ≤ R*(p (r+1) - p r))
    (hk : ∀ r, r+2 ≤ n → θ ≤ (p (r+1) - p r)*(p (r+2) - p (r+1)) ∧
      |(B (p (r+2)) - B (p (r+1)))/(p (r+2) - p (r+1)) - (B (p (r+1)) - B (p r))/(p (r+1) - p r)|
        ≤ (p (r+2) - p r)/2)
    (h0 : t 0 = p 0) (h1 : t n = p n)
    (ht : ∀ r, 0 < r → r < n → |t r - p r| ≤ ν^2 * e r ∧ 1 ≤ e r ∧ |t r - p r| ≤ θ/H/4)
    (hBt : ∀ r ≤ n, (B (t r) - B (p r))^2 ≤ R*|t r - p r|) :
    ∑ r ∈ Finset.range n, binCost B (t r) (t (r+1)) ≤
      ∑ r ∈ Finset.range n, binCost B (p r) (p (r+1)) +
        13*R*H*ν * ∑ r ∈ Finset.Ioo 0 n, (p (r+1) - p (r-1)) * e r := by
  have hρ : 0 < θ/H := by positivity
  let a (r : ℕ) := p (r+1) - p r
  let s (r : ℕ) := (B (p (r+1)) - B (p r))/a r
  let τ (r : ℕ) := t r - p r
  let x (r : ℕ) := B (t r) - B (p r)
  let Q := R*H/θ
  have ha (r : ℕ) (hr : r < n) : 0 < a r := hρ.trans_le (hp r hr).1
  have hs (r : ℕ) (hr : r < n) : (s r)^2 ≤ Q := by
    have h2 := ha r hr
    have h3 : (s r)^2 ≤ R/a r := by
      rw [div_pow, div_le_div_iff₀ (by positivity) h2]
      nlinarith [mul_le_mul_of_nonneg_right (hB r hr) h2.le]
    refine h3.trans ?_
    calc R/a r ≤ R/(θ/H) := div_le_div_of_nonneg_left (by linarith) hρ (hp r hr).1
      _ = Q := by simp only [Q]; field_simp
  have hτ0 : τ 0 = 0 := sub_eq_zero.2 h0
  have hτn : τ n = 0 := sub_eq_zero.2 h1
  have hx0 : x 0 = 0 := by simp only [x, h0, sub_self]
  have hxn : x n = 0 := by simp only [x, h1, sub_self]
  have hτ (r : ℕ) (hr : r ≤ n) : |τ r| ≤ θ/H/4 := by
    rcases Nat.eq_zero_or_pos r with rfl | h2
    · rw [hτ0, abs_zero]; positivity
    rcases hr.eq_or_lt with rfl | h3
    · rw [hτn, abs_zero]; positivity
    · exact (ht r h2 h3).2.2
  let L (r : ℕ) := -(2*s r*x r) + (s r)^2*τ r + 8/a r*((x r)^2 + Q*(τ r)^2) + (a r)^2/2*|τ r|
  let X (r : ℕ) := 2*s r*x (r+1) - (s r)^2*τ (r+1) + 8/a r*((x (r+1))^2 + Q*(τ (r+1))^2) +
    (a r)^2/2*|τ (r+1)|
  have key (r : ℕ) (hr : r < n) :
      binCost B (t r) (t (r+1)) ≤ binCost B (p r) (p (r+1)) + (L r + X r) := by
    have h2 := ha r hr
    have h3 : |τ (r+1) - τ r| ≤ a r/2 := by
      refine (abs_sub _ _).trans ?_
      linarith [hτ r hr.le, hτ (r+1) hr, (hp r hr).1, (show a r = p (r+1) - p r from rfl)]
    have h4 := cell_move (Δ := B (p (r+1)) - B (p r)) (d := x (r+1) - x r) h2 h3
    have e1 : a r + (τ (r+1) - τ r) = t (r+1) - t r := by simp only [a, τ]; ring
    have e2 : B (p (r+1)) - B (p r) + (x (r+1) - x r) = B (t (r+1)) - B (t r) := by
      simp only [x]; ring
    rw [e1, e2] at h4
    refine (show binCost B (t r) (t (r+1)) ≤ _ from h4).trans ?_
    change (a r)^3/12 + (B (p (r+1)) - B (p r))^2/a r + (2*s r*(x (r+1) - x r) -
      (s r)^2*(τ (r+1) - τ r)) + 4/a r*((x (r+1) - x r)^2 + (s r)^2*(τ (r+1) - τ r)^2) +
      (a r)^2/2*|τ (r+1) - τ r| ≤ (a r)^3/12 + (B (p (r+1)) - B (p r))^2/a r + (L r + X r)
    have h5 : (x (r+1) - x r)^2 + (s r)^2*(τ (r+1) - τ r)^2 ≤
        2*((x r)^2 + Q*(τ r)^2 + ((x (r+1))^2 + Q*(τ (r+1))^2)) := by
      have h6 := mul_le_mul_of_nonneg_right (hs r hr) (sq_nonneg (τ (r+1) - τ r))
      have hQ : 0 ≤ Q := by positivity
      nlinarith [sq_nonneg (x (r+1) + x r), mul_nonneg hQ (sq_nonneg (τ (r+1) + τ r))]
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4/a r by positivity)
    have h7 := mul_le_mul_of_nonneg_left (abs_sub (τ (r+1)) (τ r))
      (show 0 ≤ (a r)^2/2 by positivity)
    have e3 : 4/a r*(2*((x r)^2 + Q*(τ r)^2 + ((x (r+1))^2 + Q*(τ (r+1))^2))) =
      8/a r*((x r)^2 + Q*(τ r)^2) + 8/a r*((x (r+1))^2 + Q*(τ (r+1))^2) := by ring
    simp only [L, X]
    linarith
  have hL : L 0 = 0 := by simp [L, hτ0, hx0]
  have hX : X (n-1) = 0 := by simp [X, Nat.sub_add_cancel hn, hτn, hxn]
  refine (Finset.sum_le_sum fun r hr => key r (Finset.mem_range.1 hr)).trans ?_
  rw [Finset.sum_add_distrib, sum_ends L X hn, hL, hX, zero_add, zero_add, Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum fun r hr => ?_) _
  obtain ⟨h2, h3⟩ := Finset.mem_Ioo.1 hr
  obtain ⟨q, rfl⟩ : ∃ q, r = q+1 := ⟨r-1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨k1, k2⟩ := hk q (by omega)
  obtain ⟨t1, t2, t3⟩ := ht (q+1) h2 h3
  have h4 := knot_err (a := a q) (b := a (q+1)) (s := s q) (s' := s (q+1)) (τ := τ (q+1))
    (x := x (q+1)) hθ hν hνθ hθ1 hR hH (ha q (by omega)) (ha (q+1) h3) (hp q (by omega)).2
    (hp (q+1) h3).2 k1 (k2.trans_eq (by simp only [a]; ring)) (hs q (by omega)) (hs (q+1) h3) t2 t1 t3
    (hBt (q+1) h3.le)
  refine (show L (q+1) + X q ≤ _ from h4).trans (le_of_eq ?_)
  simp only [a]; ring

end

/-- **The bound for one path.** F is a δ-net of [0,1] in S, the mesh has m cells of width h, and B
satisfies |B x - B y|² ≤ R|x-y| at the points of the mesh and of the trees of depth k+d. -/
theorem tree_le {S F : Finset ℝ} {δ ν θ H R h E : ℝ} {m d k : ℕ} {B : ℝ → ℝ} (hFS : F ⊆ S)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, ∃ s ∈ F, |x - s| ≤ δ) (hδ : 0 ≤ δ) (hν : 0 < ν) (hδν : δ ≤ ν^2)
    (hνθ : ν ≤ θ) (hθ1 : θ ≤ 1) (hR : 1 ≤ R) (hH : 1 ≤ H) (hRH : 150*R ≤ H^3) (hh : 0 < h)
    (hh1 : h ≤ 1) (hT : 1 ≤ m*h) (hE : 16*H ≤ E) (hTE : m*h ≤ E) (hδE : δ*E ≤ θ/H/4)
    (hd : m ≤ 2^d) (hk : m*h ≤ 16*H*(4/3)^k) {G : Finset ℝ}
    (hG1 : ∀ i ≤ m, (i:ℝ)*h ∈ G) (hG2 : treePts F (k+d) 0 (m*h) ⊆ G)
    (hB : ∀ x ∈ G, ∀ y ∈ G, (B x - B y)^2 ≤ R*|x-y|) :
    ∃ T : Shape S, treeCost B T 0 (m*h) ≤ opt (meshCost h fun i => B (i*h)) m +
      (6*θ + θ^2 + 13*R*H^2*(2*k+32)*ν) * (m*h) := by
  have hθ : 0 < θ := hν.trans_le hνθ
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · norm_num at hT
    · exact h
  set W := fun i : ℕ => B (i*h) with hW
  obtain ⟨n, a, hn, h0, h1, h2, h3, h4, h5⟩ := exists_chain (paidCost θ h W) m hm
  let p (r : ℕ) : ℝ := a r * h
  have hp0 : p 0 = 0 := by simp [p, h0]
  have hpn : p n = m*h := by simp [p, h1]
  have hmono : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (h2 j hj).le
  have ham (r : ℕ) (hr : r ≤ n) : a r ≤ m := h1 ▸ hmono r n hr le_rfl
  have hBm {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : (W j - W i)^2 ≤ R*(((j:ℝ)-i)*h) := by
    have := hB _ (hG1 j hj) _ (hG1 i (hij.trans hj))
    rwa [← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hij)) hh.le)] at this
  have hpos {i j : ℕ} (hij : i < j) : 0 < ((j:ℝ)-i)*h :=
    mul_pos (sub_pos.2 (Nat.cast_lt.2 hij)) hh
  have epaid (i j : ℕ) : paidCost θ h W i j =
      (((j:ℝ)-i)*h)^3/12 + (W j - W i)^2/(((j:ℝ)-i)*h) + θ^2/(((j:ℝ)-i)*h) := rfl
  have eg (r : ℕ) : p (r+1) - p r = ((a (r+1):ℝ) - a r)*h := by simp only [p]; ring
  -- bins are short
  have g1 (r : ℕ) (hr : r < n) : p (r+1) - p r ≤ H := by
    rw [eg]
    have hr1 := h2 r hr
    rcases Nat.lt_or_ge (a r + 1) (a (r+1)) with h6 | h6
    · set c := (a r + a (r+1))/2 with hc
      have c1 : a r < c := by omega
      have c2 : c < a (r+1) := by omega
      have h7 := h5 r hr c c1 c2
      rw [epaid, epaid, epaid] at h7
      have e1 : ((a (r+1):ℝ) - a r)*h = ((c:ℝ) - a r)*h + ((a (r+1):ℝ) - c)*h := by ring
      have e2 : W (a (r+1)) - W (a r) = (W c - W (a r)) + (W (a (r+1)) - W c) := by ring
      rw [e1, e2] at h7
      rw [e1]
      have hcm := ham (r+1) hr
      have q1 : (c:ℝ) - a r ≤ 2*((a (r+1):ℝ) - c) := by
        have : c + 2*c ≤ 2*a (r+1) + a r := by omega
        have : (c:ℝ) + 2*c ≤ 2*a (r+1) + a r := by exact_mod_cast this
        linarith
      have q2 : (a (r+1):ℝ) - c ≤ 2*((c:ℝ) - a r) := by
        have : a (r+1) + 2*a r ≤ 2*c + c := by omega
        have : (a (r+1):ℝ) + 2*a r ≤ 2*c + c := by exact_mod_cast this
        linarith
      exact cell_bound hθ hθ1 hR hH hRH (hpos c1) (hpos c2) (by nlinarith) (by nlinarith)
        (hBm c1.le (by omega)) (hBm c2.le hcm) h7
    · have h7 : a (r+1) = a r + 1 := by omega
      rw [h7]; push_cast; linarith
  -- the conditions at the knots
  have g2 (r : ℕ) (hr : r+2 ≤ n) : θ ≤ (p (r+1) - p r)*(p (r+2) - p (r+1)) ∧
      |(B (p (r+2)) - B (p (r+1)))/(p (r+2) - p (r+1)) -
        (B (p (r+1)) - B (p r))/(p (r+1) - p r)| ≤ (p (r+2) - p r)/2 := by
    have h6 := h4 r hr
    rw [epaid, epaid, epaid] at h6
    have e1 : ((a (r+2):ℝ) - a r)*h = ((a (r+1):ℝ) - a r)*h + ((a (r+2):ℝ) - a (r+1))*h := by ring
    have e2 : W (a (r+2)) - W (a r) = (W (a (r+1)) - W (a r)) + (W (a (r+2)) - W (a (r+1))) := by
      ring
    rw [e1, e2] at h6
    have h7 := knot_bounds hθ (hpos (h2 r (by omega))) (hpos (h2 (r+1) (by omega))) h6
    rw [eg r, eg (r+1), show p (r+2) - p r = ((a (r+1):ℝ) - a r)*h + ((a (r+2):ℝ) - a (r+1))*h by
      simp only [p]; ring]
    exact h7
  have g0 (r : ℕ) (hr : r < n) : 0 < p (r+1) - p r := by rw [eg]; exact hpos (h2 r hr)
  -- bins are not too short
  have g3 (r : ℕ) (hr : r < n) : θ/H ≤ p (r+1) - p r := by
    have hH0 : 0 < H := by linarith
    rw [div_le_iff₀ hH0]
    rcases Nat.lt_or_ge (r+1) n with h6 | h6
    · exact (g2 r h6).1.trans (mul_le_mul_of_nonneg_left (g1 (r+1) h6) (g0 r hr).le)
    rcases Nat.eq_zero_or_pos r with rfl | h7
    · have : n = 1 := by omega
      subst this
      rw [hp0, zero_add, hpn]
      nlinarith
    · obtain ⟨q, rfl⟩ : ∃ q, r = q+1 := ⟨r-1, by omega⟩
      have := (g2 q (by omega)).1
      rw [mul_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_left (g1 q (by omega)) (g0 _ hr).le)
  have hρH : θ/H ≤ H := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hnm : n ≤ 2^d := by
    refine le_trans ?_ hd
    have : ∀ r ≤ n, r ≤ a r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => intro hr; have := ih (by omega); have := h2 r hr; omega
    exact h1 ▸ this n le_rfl
  obtain ⟨T, t, e, t0, tn, t1, t2, t3, t4⟩ := net_tree (p := p) (n := n) (k := k) hFS hF hδ
    (by positivity) hH hρH (fun r hr => ⟨g3 r hr, g1 r hr⟩) hE hδE hn hnm
    (by rw [hpn, hp0, sub_zero]; exact hk) (by rw [hpn, hp0, sub_zero]; exact hTE)
  rw [hp0, hpn] at t1 t3
  rw [hp0, hpn, sub_zero] at t4
  have hBp (r : ℕ) (hr : r ≤ n) : p r ∈ G := hG1 _ (ham r hr)
  have h6 := move_cost (B := B) (R := R) (ν := ν) (e := e) hn hθ hν hνθ hθ1 hR hH
    (fun r hr => ⟨g3 r hr, g1 r hr⟩) (fun r hr => by
      have := hBm (h2 r hr).le (ham _ hr); rwa [← eg] at this) g2 t0 tn
    (fun r h7 h8 => by
      obtain ⟨u1, u2, u3⟩ := t2 r h7 h8
      refine ⟨u1.trans (mul_le_mul_of_nonneg_right hδν (by linarith)), u2,
        u1.trans ((mul_le_mul_of_nonneg_left u3 hδ).trans hδE)⟩)
    (fun r hr => hB _ (hG2 (t1 r hr)) _ (hBp r hr))
  refine ⟨T, ?_⟩
  rw [t3]
  refine h6.trans ?_
  have h7 : ∑ r ∈ Finset.range n, binCost B (p r) (p (r+1)) ≤ opt (paidCost θ h W) m := by
    rw [h3]
    refine Finset.sum_le_sum fun r hr => ?_
    have h8 := hpos (h2 r (Finset.mem_range.1 hr))
    rw [epaid, binCost, eg]
    exact le_add_of_nonneg_right (by positivity)
  have h8 := price_le hθ hh W hm
  have h9 : θ^2/(m*h) ≤ θ^2*(m*h) := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 ≤ (m*h)*(m*h) := one_le_mul_of_one_le_of_one_le hT hT
    nlinarith [sq_nonneg θ]
  have h10 := mul_le_mul_of_nonneg_left t4 (show 0 ≤ 13*R*H*ν by positivity)
  linarith

end OracleCount.CountGap
