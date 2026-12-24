module

public import MeshExcess.UpperCost
import Mathlib.Tactic

/-! # The optimal chain on a mesh, with a price ε/L for each bin of length L

A mesh of width h, a path W on its points, and the least cost of a chain when a bin of length L
costs L³/12 + ΔW²/L + θ²/L. The price raises the optimum by at most 6θ per unit length
(`price_le`). `exists_chain` lists the knots of the optimal chain: removing a knot or adding one
does not lower its cost. `knot_bounds` and `cell_bound` are the consequences for the bins. -/

open Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk MeshExcess

variable {η : ℝ} {g : ℕ → ℝ} {m : ℕ}

/-- `pen_price` with a penalty of any size. -/
theorem pen_price' (hη : 0 < η) {w : ℝ} (hw : 0 < w) (g : ℕ → ℝ) (hm : 0 < m) :
    opt (penCost η (w^2) g) m ≤ opt (baseCost η g) m + 6*w*(η*m) + w^2*(1/(m:ℝ)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 (J : ℕ) : opt (penCost η (w^2) g) m ≤ opt (penCost η ((w*(1/2:ℝ)^J)^2) g) m +
      (w^2 - (w*(1/2:ℝ)^J)^2) * (1/(m:ℝ)) + 6*(w - w*(1/2:ℝ)^J)*(η*m) := by
    induction J with
    | zero => simp
    | succ J ih =>
      have h2 := pen_step hη (w := w*(1/2:ℝ)^(J+1)) (by positivity) g hm
      have e2 : w*(1/2:ℝ)^J = 2*(w*(1/2:ℝ)^(J+1)) := by rw [pow_succ]; ring
      rw [e2] at ih
      set v := w*(1/2:ℝ)^(J+1)
      rw [show 4*v^2 = (2*v)^2 by ring] at h2
      linarith
  have h2 (J : ℕ) : opt (penCost η (w^2) g) m ≤
      (opt (baseCost η g) m + 6*w*(η*m) + w^2*(1/(m:ℝ))) + (w*(1/2:ℝ)^J)^2 * m := by
    refine (h1 J).trans ?_
    set v := w*(1/2:ℝ)^J with hv
    have hv0 : 0 < v := by positivity
    have h3 := opt_le_binSum (baseCost η g) (penCost η (v^2) g) m
    have h4 : binSum (baseCost η g) (penCost η (v^2) g) m ≤ opt (baseCost η g) m + v^2 * m := by
      have h5 : binSum (baseCost η g) (penCost η (v^2) g) m ≤
          binSum (baseCost η g) (fun i j => baseCost η g i j + v^2 * ((j:ℝ) - i)) m := by
        refine binSum_mono fun i j h _ => ?_
        have h6 := one_le_len h
        unfold penCost
        have : 1 / ((j:ℝ) - i) ≤ (j:ℝ) - i := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have := mul_le_mul_of_nonneg_left this (sq_nonneg v)
        linarith
      rw [binSum_add, binSum_mul, binSum_self, binSum_telescope _ (fun j => (j:ℝ))] at h5
      simpa using h5
    have h9 : 0 ≤ v^2 * (1/(m:ℝ)) := by positivity
    have h10 : 0 ≤ 6*v*(η*m) := by positivity
    linarith
  have h3 : Tendsto (fun J : ℕ => (opt (baseCost η g) m + 6*w*(η*m) + w^2*(1/(m:ℝ))) +
      (w*(1/2:ℝ)^J)^2 * m) atTop
      (𝓝 ((opt (baseCost η g) m + 6*w*(η*m) + w^2*(1/(m:ℝ))) + (w*0)^2 * m)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul w).pow
      2).mul_const _).const_add _
  rw [mul_zero, zero_pow two_ne_zero, zero_mul, add_zero] at h3
  exact ge_of_tendsto' h3 h2

/-- Cost of the cells i, …, j-1 of width h in one bin, for the values W at the mesh points. -/
def meshCost (h : ℝ) (W : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (((j:ℝ)-i)*h)^3/12 + (W j - W i)^2/(((j:ℝ)-i)*h)

/-- The same with the price θ²/L. -/
def paidCost (θ h : ℝ) (W : ℕ → ℝ) (i j : ℕ) : ℝ := meshCost h W i j + θ^2/(((j:ℝ)-i)*h)

theorem meshCost_base {h : ℝ} (hh : 0 < h) (W : ℕ → ℝ) (i j : ℕ) :
    meshCost h W i j = baseCost (h*√h) (fun l => (W (l+1) - W l)/√h) i j := by
  have hs := Real.sq_sqrt hh.le
  have hs0 := (Real.sqrt_pos.2 hh).ne'
  have e (k : ℕ) : psum (fun l => (W (l+1) - W l)/√h) k = (W k - W 0)/√h := by
    rw [psum, ← Finset.sum_div, Finset.sum_range_sub]
  rw [meshCost, baseCost, e, e, ← sub_div, div_pow, mul_pow, hs]
  rw [show W j - W 0 - (W i - W 0) = W j - W i by ring, div_div, mul_comm h ((j:ℝ)-i)]
  congr 1
  rw [mul_pow]; linear_combination (-(((j:ℝ)-i)^3*h^2/12)) * hs

/-- **The price of the penalty** is at most 6θ per unit length. -/
theorem price_le {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) (W : ℕ → ℝ) (hm : 0 < m) :
    opt (paidCost θ h W) m ≤ opt (meshCost h W) m + 6*θ*(m*h) + θ^2/(m*h) := by
  have hs := Real.sq_sqrt hh.le
  have hs0 := Real.sqrt_pos.2 hh
  have h1 := pen_price' (η := h*√h) (by positivity) (w := θ/√h) (by positivity)
    (fun l => (W (l+1) - W l)/√h) hm
  have e1 : meshCost h W = baseCost (h*√h) (fun l => (W (l+1) - W l)/√h) := by
    funext i j; exact meshCost_base hh W i j
  have e2 : paidCost θ h W = penCost (h*√h) ((θ/√h)^2) (fun l => (W (l+1) - W l)/√h) := by
    funext i j
    rw [paidCost, meshCost_base hh, penCost, div_pow, hs, div_mul_div_comm, mul_one,
      mul_comm h ((j:ℝ)-i)]
  rw [e1, e2]
  refine h1.trans (le_of_eq ?_)
  have : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_pow, hs]
  field_simp

/-- The knots of an optimal chain, from left to right. -/
theorem exists_chain (c : ℕ → ℕ → ℝ) (m : ℕ) (hm : 0 < m) : ∃ (n : ℕ) (a : ℕ → ℕ), 0 < n ∧
    a 0 = 0 ∧ a n = m ∧ (∀ r < n, a r < a (r+1)) ∧
    opt c m = ∑ r ∈ Finset.range n, c (a r) (a (r+1)) ∧
    (∀ r, r+2 ≤ n → c (a r) (a (r+1)) + c (a (r+1)) (a (r+2)) ≤ c (a r) (a (r+2))) ∧
    (∀ r < n, ∀ k, a r < k → k < a (r+1) → c (a r) (a (r+1)) ≤ c (a r) k + c k (a (r+1))) := by
  suffices h : ∀ m, ∃ (n : ℕ) (a : ℕ → ℕ), (0 < m → 0 < n) ∧ a 0 = 0 ∧ a n = m ∧
      (∀ r < n, a r < a (r+1)) ∧ (∀ r < n, opt c (a (r+1)) = opt c (a r) + c (a r) (a (r+1))) by
    obtain ⟨n, a, h0, h1, h2, h3, h4⟩ := h m
    refine ⟨n, a, h0 hm, h1, h2, h3, ?_, fun r hr => ?_, fun r hr k hk hk' => ?_⟩
    · have : ∀ k ≤ n, opt c (a k) = ∑ r ∈ Finset.range k, c (a r) (a (r+1)) := by
        intro k
        induction k with
        | zero => intro _; rw [h1, opt_zero]; simp
        | succ k ih => intro hk; rw [h4 k hk, ih (by omega), Finset.sum_range_succ]
      rw [← h2, this n le_rfl]
    · have e1 := h4 r (by omega)
      have e2 := h4 (r+1) (by omega)
      have e3 := opt_le c ((h3 r (by omega)).trans (h3 (r+1) (by omega)))
      linarith
    · have e1 := h4 r hr
      have e2 := opt_le c hk
      have e3 := opt_le c hk'
      linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, fun _ => 0, by simp, rfl, rfl, by simp, by simp⟩
    obtain ⟨i, hi, he⟩ := opt_eq c hm
    obtain ⟨n, a, -, h1, h2, h3, h4⟩ := ih i hi
    have e (r : ℕ) (hr : r ≤ n) : (if r ≤ n then a r else m) = a r := ite_eq_left hr
    have e' : (if n+1 ≤ n then a (n+1) else m) = m := ite_eq_right (by omega)
    refine ⟨n+1, fun r => if r ≤ n then a r else m, fun _ => n.succ_pos, ?_, e', ?_, ?_⟩
    · exact (e 0 (Nat.zero_le _)).trans h1
    · intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | rfl
      · simp only [e r h.le, e (r+1) h]; exact h3 r h
      · simp only [e', h2, le_refl, ite_true]; exact hi
    · intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | rfl
      · simp only [e r h.le, e (r+1) h]; exact h4 r h
      · simp only [e', h2, le_refl, ite_true]; exact he

/-- Bins next to a knot that is worth its price. -/
theorem knot_bounds {θ a b A B : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hb : 0 < b)
    (h : (a^3/12 + A^2/a + θ^2/a) + (b^3/12 + B^2/b + θ^2/b) ≤
      (a+b)^3/12 + (A+B)^2/(a+b) + θ^2/(a+b)) :
    θ ≤ a*b ∧ |B/b - A/a| ≤ (a+b)/2 := by
  have h1 := knot_core (η := 1) (e := θ^2) (τ := 0) (A := A) (B := B) (sq_nonneg θ) ha hb (by
    have e (x : ℝ) : θ^2 / x = θ^2*(1/x) := by ring
    rw [e, e, e] at h
    linarith)
  have hab : 0 < a*b := by positivity
  have hp : 0 < a+b := by positivity
  constructor
  · have h2 : 0 ≤ a*b * ((B/b - A/a) / (a+b))^2 := by positivity
    have h3 : θ^2*(3/4) ≤ (a*b)/4*(a*b) := by
      rw [← div_le_iff₀ hab, mul_div_assoc]; linarith
    exact le_of_sq_le_sq (by nlinarith) hab.le
  · have h2 : 0 ≤ θ^2*(3/4/(a*b)) := by positivity
    have h3 : ((B/b - A/a) / (a+b))^2 ≤ (1/2)^2 := by
      refine le_of_mul_le_mul_left (a := a*b) ?_ hab
      linarith
    have h4 := abs_le_of_sq_le_sq h3 (by norm_num)
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h4
    linarith

/-- A bin that is not worth cutting near the middle is short. -/
theorem cell_bound {θ a b A B R H : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 1 ≤ R) (hH : 1 ≤ H)
    (hRH : 150*R ≤ H^3) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b) (hba : b ≤ 2*a)
    (hA : A^2 ≤ R*a) (hB : B^2 ≤ R*b)
    (h : (a+b)^3/12 + (A+B)^2/(a+b) + θ^2/(a+b) ≤
      (a^3/12 + A^2/a + θ^2/a) + (b^3/12 + B^2/b + θ^2/b)) : a+b ≤ H := by
  by_contra hc
  push Not at hc
  have h1 : A^2/a ≤ R := (div_le_iff₀ ha).2 hA
  have h2 : B^2/b ≤ R := (div_le_iff₀ hb).2 hB
  have ha3 : 1/3 ≤ a := by linarith
  have hb3 : 1/3 ≤ b := by linarith
  have hθ2 : θ^2 ≤ 1 := by nlinarith
  have h3 : θ^2/a ≤ 3 := (div_le_iff₀ ha).2 (by linarith)
  have h4 : θ^2/b ≤ 3 := (div_le_iff₀ hb).2 (by linarith)
  have h5 : 0 ≤ (A+B)^2/(a+b) + θ^2/(a+b) := by positivity
  have h6 : H^3 < (a+b)^3 := pow_lt_pow_left₀ hc (by linarith) (by norm_num)
  have h7 : 2/9*(a+b)^2 ≤ a*b := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hba)]
  have h8 := mul_le_mul_of_nonneg_right h7 (by linarith : 0 ≤ a+b)
  nlinarith

end OracleCount.CountGap
