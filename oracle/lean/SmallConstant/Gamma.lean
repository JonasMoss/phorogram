module

public import PhiFinite.ConstZeta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The number 2γ, where γ = -ζ(1/2)/√(2π)

`gamma_between`: 1.1647 < 2γ < 1.1652. The number `gammaTwo` = (√2-1)γ is the alternating sum of
1/√k over √(2π). The first 64 terms are bounded by integer square roots. The rest lies between two
telescoping sums. -/

open Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.SmallConstant
open PhiFinite

/-- A pair of terms. -/
def pairAt (x : ℝ) : ℝ := 1/√x - 1/√(x+1)

theorem root_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1/√x - 1/√y = (y-x)/(√(x*y)*(√x+√y)) := by
  have h1 := Real.sqrt_pos.2 hx
  have h2 := Real.sqrt_pos.2 hy
  have h3 := Real.sq_sqrt hx.le
  have h4 := Real.sq_sqrt hy.le
  rw [Real.sqrt_mul hx.le]
  field_simp
  linear_combination h4 - h3

theorem pair_upper {x : ℝ} (hx : 1 ≤ x) : pairAt x ≤ 1/2*(1/√(x-1/2) - 1/√(x-1/2+2)) := by
  have a : 0 < x - 1/2 := by linarith
  have b : 0 < x - 1/2 + 2 := by linarith
  have c : 0 < x := by linarith
  have d : 0 < x + 1 := by linarith
  rw [pairAt, root_diff c d, root_diff a b, ← mul_div_assoc,
    show 1/2*(x-1/2+2-(x-1/2)) = 1 by ring, show x+1-x = 1 by ring]
  have h1 : √((x-1/2)*(x-1/2+2)) ≤ √(x*(x+1)) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √(x-1/2) + √(x-1/2+2) ≤ √x + √(x+1) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e1 := Real.sq_sqrt a.le
    have e2 := Real.sq_sqrt b.le
    have e3 := Real.sq_sqrt c.le
    have e4 := Real.sq_sqrt d.le
    rw [Real.sqrt_mul a.le, Real.sqrt_mul c.le] at h1
    linarith
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul h1 h2 (by positivity) (by positivity))

theorem pair_lower {x : ℝ} (hx : 0 < x) : 1/2*(1/√x - 1/√(x+2)) ≤ pairAt x := by
  have b : 0 < x + 2 := by linarith
  have d : 0 < x + 1 := by linarith
  rw [pairAt, root_diff hx d, root_diff hx b, ← mul_div_assoc,
    show 1/2*(x+2-x) = 1 by ring, show x+1-x = 1 by ring]
  have h1 : √(x*(x+1)) ≤ √(x*(x+2)) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √(x+1) ≤ √(x+2) := Real.sqrt_le_sqrt (by linarith)
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- The alternating sum. -/
def altSum : ℝ := ∑' j : ℕ, (1 / √(2*(j:ℝ)+1) - 1 / √(2*(j:ℝ)+2))

theorem alt_tendsto : Tendsto (fun n => ∑ j ∈ Finset.range n, pairAt (2*(j:ℝ)+1)) atTop
    (𝓝 altSum) := by
  obtain ⟨l, h1, -⟩ := root_sum
  rw [altSum, h1.tsum_eq]
  refine h1.tendsto_sum_nat.congr fun n => Finset.sum_congr rfl fun j _ => ?_
  rw [pairAt, show 2*(j:ℝ)+1+1 = 2*j+2 by ring]

theorem alt_upper (N : ℕ) :
    altSum ≤ ∑ j ∈ Finset.range N, pairAt (2*(j:ℝ)+1) + 1/2*(1/√(2*(N:ℝ)+1/2)) := by
  let G : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, pairAt (2*(j:ℝ)+1) + 1/2*(1/√(2*(n:ℝ)+1/2))
  have ha : Antitone G := antitone_nat_of_succ_le fun n => by
    have := pair_upper (x := 2*(n:ℝ)+1) (by have := n.cast_nonneg (α := ℝ); linarith)
    simp only [G, Finset.sum_range_succ]
    rw [show 2*((n+1 : ℕ):ℝ)+1/2 = 2*(n:ℝ)+1-1/2+2 by push_cast; ring,
      show 2*(n:ℝ)+1/2 = 2*(n:ℝ)+1-1/2 by ring]
    linarith
  refine le_of_tendsto alt_tendsto (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  have h1 := ha hn
  have h2 : 0 ≤ 1/2*(1/√(2*(n:ℝ)+1/2)) := by positivity
  simp only [G] at h1
  linarith

theorem alt_lower (N : ℕ) :
    ∑ j ∈ Finset.range N, pairAt (2*(j:ℝ)+1) + 1/2*(1/√(2*(N:ℝ)+1)) ≤ altSum := by
  let G : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, pairAt (2*(j:ℝ)+1) + 1/2*(1/√(2*(n:ℝ)+1))
  have ha : Monotone G := monotone_nat_of_le_succ fun n => by
    have := pair_lower (x := 2*(n:ℝ)+1) (by positivity)
    simp only [G, Finset.sum_range_succ]
    rw [show 2*((n+1 : ℕ):ℝ)+1 = 2*(n:ℝ)+1+2 by push_cast; ring]
    linarith
  have h0 : Tendsto (fun n : ℕ => 1/2*(1/√(2*(n:ℝ)+1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h2 := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).const_mul (1/2)
    simpa [Function.comp_def] using h2
  have h1 := alt_tendsto.add h0
  rw [add_zero] at h1
  exact ge_of_tendsto h1 (eventually_atTop.2 ⟨N, fun n hn => ha hn⟩)

/-! ### The first 64 terms -/

/-- 10⁸/√k, rounded down. -/
def low (k : ℕ) : ℕ := Nat.sqrt (10^16/k)

theorem low_le {k : ℕ} (hk : 0 < k) : (low k : ℝ)/10^8 ≤ 1/√(k:ℝ) := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.2 hk
  have h1 : low k * low k * k ≤ 10^16 :=
    (Nat.mul_le_mul_right k (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  have h2 : (low k : ℝ)*low k*k ≤ 10^16 := by exact_mod_cast h1
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hk')]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt hk'.le]
  linarith

theorem le_low {k : ℕ} (hk : 0 < k) : 1/√(k:ℝ) ≤ ((low k : ℝ)+1)/10^8 := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.2 hk
  have h1 : 10^16 < (low k + 1) * (low k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).1 (Nat.lt_succ_sqrt _)
  have h2 : (10:ℝ)^16 < ((low k : ℝ)+1)*(low k+1)*k := by exact_mod_cast h1
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hk') (by positivity)]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow ((low k : ℝ)+1), Real.sq_sqrt hk'.le]
  linarith

theorem pairs_upper (N : ℕ) : ∑ j ∈ Finset.range N, pairAt (2*(j:ℝ)+1) ≤
    ((∑ j ∈ Finset.range N, ((low (2*j+1) : ℤ) + 1 - low (2*j+2)) : ℤ) : ℝ)/10^8 := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := le_low (k := 2*j+1) (by omega)
  have h2 := low_le (k := 2*j+2) (by omega)
  push_cast at h1 h2
  rw [pairAt, show 2*(j:ℝ)+1+1 = 2*j+2 by ring]
  linarith

theorem pairs_lower (N : ℕ) : ((∑ j ∈ Finset.range N, ((low (2*j+1) : ℤ) - (low (2*j+2) + 1)) : ℤ)
    : ℝ)/10^8 ≤ ∑ j ∈ Finset.range N, pairAt (2*(j:ℝ)+1) := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := low_le (k := 2*j+1) (by omega)
  have h2 := le_low (k := 2*j+2) (by omega)
  push_cast at h1 h2
  rw [pairAt, show 2*(j:ℝ)+1+1 = 2*j+2 by ring]
  linarith

theorem sum_upper : ∑ j ∈ Finset.range 32, ((low (2*j+1) : ℤ) + 1 - low (2*j+2)) = 54264307 := by
  decide +kernel

theorem sum_lower : ∑ j ∈ Finset.range 32, ((low (2*j+1) : ℤ) - (low (2*j+2) + 1)) = 54264243 := by
  decide +kernel

theorem alt_between : (0.60465:ℝ) < altSum ∧ altSum < 0.604901 := by
  have h1 := alt_upper 32
  have h2 := alt_lower 32
  have h3 := pairs_upper 32
  have h4 := pairs_lower 32
  rw [sum_upper] at h3
  rw [sum_lower] at h4
  have h5 : 1/√(2*((32:ℕ):ℝ)+1/2) ≤ 0.1245146 := by
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have h6 : 0.12403 ≤ 1/√(2*((32:ℕ):ℝ)+1) := by
    rw [le_div_iff₀ (by positivity), ← le_div_iff₀' (by norm_num)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  constructor
  · norm_num at h2 h4 h6 ⊢; linarith
  · norm_num at h1 h3 h5 ⊢; linarith

/-- **The factor 2γ.** -/
theorem gamma_between : (1.1647:ℝ) < 2 * (-(riemannZeta (1/2)).re / √(2 * Real.pi)) ∧
    2 * (-(riemannZeta (1/2)).re / √(2 * Real.pi)) < 1.1652 := by
  have h0 := gammaTwo_eq_zeta
  have e0 : gammaTwo = altSum/√(2*Real.pi) := rfl
  have a1 : (1.414213:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have a2 : √(2:ℝ) < 1.414214 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have a3 : √(2:ℝ)^2 = 2 := Real.sq_sqrt zero_le_two
  have b1 : (2.506628:ℝ) < √(2*Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by have := Real.pi_gt_d6; norm_num at *; linarith)
  have b2 : √(2*Real.pi) < 2.50663 :=
    (Real.sqrt_lt' (by norm_num)).2 (by have := Real.pi_lt_d6; norm_num at *; linarith)
  have b0 : 0 < √(2*Real.pi) := by linarith
  have e : 2 * (-(riemannZeta (1/2)).re / √(2 * Real.pi)) = 2*(√2+1)*altSum/√(2*Real.pi) := by
    rw [e0, div_left_inj₀ b0.ne'] at h0
    rw [h0]
    field_simp
    linear_combination (riemannZeta (1/2)).re * a3
  obtain ⟨c1, c2⟩ := alt_between
  rw [e, lt_div_iff₀ b0, div_lt_iff₀ b0]
  norm_num at *
  constructor <;> nlinarith


end OracleCount.SmallConstant
