module

public import SquareRisk.Lower.Window

/-! # Good blocks for densities without a bound

`RoughRisk.NearSq`: on block J the function f is close in the mean square to a line that is at most
S there. The bounds of `RoughRisk.Lower.Close` hold as before. New is `near_light`: for a fine
enough division such a block is light, with S+1 in place of a bound for f. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Lower
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk

variable {f φ : ℝ → ℝ} {S R θ ω ρ x d l r : ℝ} {n N T k J : ℕ} {X : Fin n → ℝ}

/-- The square of the distance to a continuous function is integrable. -/
theorem sq_near_int (h : SDens f) (hφ : Continuous φ) (l r : ℝ) :
    IntervalIntegrable (fun y => (f y - φ y)^2) volume l r := by
  have h1 : IntervalIntegrable (fun y => f y ^ 2) volume l r := by simpa using h.sq_int 0 l r
  have h2 := (h.int l r).mul_continuousOn hφ.continuousOn
  refine ((h1.sub (h2.const_mul 2)).add ((hφ.pow 2).intervalIntegrable l r)).congr
    fun y _ => ?_
  change f y ^ 2 - 2*(f y * φ y) + φ y ^ 2 = _
  ring

/-- The block of a point with a mean square slope is good in the end. -/
theorem near_sq (h : SDens f) (hT : 0 < T) (hx : 0 ≤ x) (hd : SlopeAt f x d) (hθ : 0 < θ)
    (hR : |d| ≤ R) (hS : f x ≤ S) :
    ∀ᶠ n : ℕ in atTop, NearSq f (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ R (S+R) θ := by
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hT)
  have hr : Tendsto (fun n : ℕ => ((blocks T n:ℝ))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hNt
  filter_upwards [(hd.comp hr).eventually_lt_const (by positivity : 0 < θ^2),
    hNt.eventually_ge_atTop 1] with n h1 h2
  simp only [Function.comp] at h1 h2
  set N := blocks T n
  have hN : (0:ℝ) < N := by linarith
  have e0 : 0 ≤ (N:ℝ)*x := by positivity
  have b1 : (⌊(N:ℝ)*x⌋₊:ℝ)/N ≤ x := by
    rw [div_le_iff₀ hN, mul_comm x]; exact Nat.floor_le e0
  have b2 : x ≤ ((⌊(N:ℝ)*x⌋₊:ℝ)+1)/N := by
    rw [le_div_iff₀ hN, mul_comm x]; exact (Nat.lt_floor_add_one _).le
  have b3 : ((⌊(N:ℝ)*x⌋₊:ℝ)+1)/N = (⌊(N:ℝ)*x⌋₊:ℝ)/N + (N:ℝ)⁻¹ := by field_simp
  refine ⟨f x - d*x, d, hR, fun y hy => ?_, ?_⟩
  · have h3 : |y - x| ≤ 1 := by
      have : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have h4 : d*(y-x) ≤ R := (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans hR)
    linarith
  · have hi := sq_near_int h (φ := fun y => f x - d*x + d*y) (by fun_prop)
      (x - (N:ℝ)⁻¹) (x + (N:ℝ)⁻¹)
    have h3 := intervalIntegral.integral_mono_interval (μ := volume)
      (show x - (N:ℝ)⁻¹ ≤ (⌊(N:ℝ)*x⌋₊:ℝ)/N by linarith) (b1.trans b2)
      (show ((⌊(N:ℝ)*x⌋₊:ℝ)+1)/N ≤ x + (N:ℝ)⁻¹ by linarith)
      (ae_of_all _ fun y => sq_nonneg (f y - (f x - d*x + d*y))) hi
    refine h3.trans ?_
    rw [div_lt_iff₀ (by positivity), inv_pow] at h1
    rw [div_eq_mul_inv]
    refine le_of_eq_of_le ?_ h1.le
    congr 1; ext y; ring

/-- **A good block is light.** A window of mass more than (S+1) w would have a large distance to
the line. -/
theorem near_light (h : SDens f) (hL : NearSq f N J R S θ) (hS : 0 ≤ S) (hN : 0 < N) (hT : 0 < T)
    (hk : 0 < k) (hθ : θ^2*(T*k) ≤ (N:ℝ)^2) : Light f N T k J (S+1) := by
  refine ⟨by positivity, fun p q w hp hpq hq hw hu => ?_⟩
  obtain ⟨b, a, -, hab, hsq⟩ := hL
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hw0 : 0 < w := (by positivity : (0:ℝ) < 1/((N:ℝ)*(T*k))).trans_le hu
  have hc : Continuous fun y => b + a*y := by fun_prop
  have h1 := sq_integral_le ((h.int p q).sub (hc.intervalIntegrable p q)) (sq_near_int h hc p q) hpq
  have h2 : ∫ y in p..q, (f y - (b + a*y))^2 ≤ θ^2/(N:ℝ)^3 :=
    (intervalIntegral.integral_mono_interval hp hpq hq (ae_of_all _ fun y => sq_nonneg _)
      (sq_near_int h hc _ _)).trans hsq
  have h3 : ∫ y in p..q, (b + a*y) ≤ S*w := by
    have := intervalIntegral.integral_mono_on (μ := volume) hpq (hc.intervalIntegrable p q)
      (intervalIntegrable_const (c := S)) fun y hy => hab y ⟨hp.trans hy.1, hy.2.trans hq⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hw hS)
  have h4 : θ^2/(N:ℝ)^3 ≤ w := by
    refine le_trans ?_ hu
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [intervalIntegral.integral_sub (h.int _ _) (hc.intervalIntegrable _ _), ← h.prim_sub] at h1
  have h5 : (prim f q - prim f p - ∫ y in p..q, (b + a*y))^2 ≤ w^2 := by
    refine h1.trans ?_
    rw [pow_two w]
    exact mul_le_mul hw (h2.trans h4) (intervalIntegral.integral_nonneg_of_forall hpq
      fun _ => sq_nonneg _) hw0.le
  linarith [(abs_le.mp (abs_le_of_sq_le_sq h5 hw0.le)).2]

/-- Count errors for a density that is near in the mean square. -/
theorem massErr_sq (h : SDens f) (hφ : Continuous φ) (hlr : l ≤ r) {e : ℝ}
    (he : ∫ y in l..r, (f y - φ y)^2 ≤ e) :
    (n * massErr φ X l r)^2 ≤ 2*(n * massErr f X l r)^2 + 2*((n:ℝ)^2*((r-l)*e)) := by
  have h1 := sq_integral_le ((h.int l r).sub (hφ.intervalIntegrable _ _))
    (sq_near_int h hφ l r) hlr
  rw [intervalIntegral.integral_sub (h.int _ _) (hφ.intervalIntegrable _ _), ← h.prim_sub,
    ← OracleCount.prim_sub hφ] at h1
  set d := (prim f r - prim f l) - (prim φ r - prim φ l)
  have h2 : massErr φ X l r = massErr f X l r + d := by simp only [massErr, d]; ring
  have h3 : d^2 ≤ (r-l)*e := h1.trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hlr))
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (n:ℝ))
  rw [h2]
  nlinarith [sq_nonneg (n * massErr f X l r - n*d)]

/-- The observable bounds for a density that is near in the mean square. -/
theorem bounds_sq (h : SDens f) (hφ : Continuous φ) (hn : 0 < n) (hT : 0 < T) (hk : 0 < k)
    (hJ : J < N) (he : ∫ y in (J:ℝ)/N..((J:ℝ)+1)/N, (f y - φ y)^2 ≤ θ^2/(N:ℝ)^3)
    (hb : BlockBounds f X N T k J ω ρ) :
    BlockBounds φ X N T k J (2*ω + 2*(n/(N:ℝ)^3*θ^2)) (2*ρ + 8*(n/(N:ℝ)^3*θ^2)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsub {l r : ℝ} (h1 : (J:ℝ)/N ≤ l) (h2 : l ≤ r) (h3 : r ≤ ((J:ℝ)+1)/N) :
      ∫ y in l..r, (f y - φ y)^2 ≤ θ^2/(N:ℝ)^3 :=
    (intervalIntegral.integral_mono_interval (μ := volume) h1 h2 h3
      (ae_of_all _ fun y => sq_nonneg (f y - φ y)) (sq_near_int h hφ _ _)).trans he
  constructor
  · intro i hi y hy
    have h1 := massErr_sq (n := n) (X := X) h hφ hy.1
      (hsub (node_ge_first _ _ _ i) hy.1 (hy.2.trans (node_le_last hm hi _ _)))
    have h2 := hb.cell i hi y hy
    have h4 : y - node N (T*k) J i ≤ 1/(N*T) := by
      have e1 : node N (T*k) J (i+1) - node N (T*k) J i ≤ 1/(N*T) := by
        rw [node_sub N (T*k) J i (i+1)]; push_cast
        rw [add_sub_cancel_left]
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hk') hN'.le
      linarith [hy.2]
    have h5 : ((n:ℝ)^2*((y - node N (T*k) J i)*(θ^2/(N:ℝ)^3)))*(N*T)/n ≤ n/(N:ℝ)^3*θ^2 := by
      calc _ ≤ ((n:ℝ)^2*((1/(N*T))*(θ^2/(N:ℝ)^3)))*(N*T)/n := by gcongr
        _ = _ := by field_simp
    calc _ ≤ (2*(n * massErr f X (node N (T*k) J i) y)^2 +
          2*((n:ℝ)^2*((y - node N (T*k) J i)*(θ^2/(N:ℝ)^3))))*(N*T)/n := by gcongr
      _ = 2*((n * massErr f X (node N (T*k) J i) y)^2*(N*T)/n) +
          2*(((n:ℝ)^2*((y - node N (T*k) J i)*(θ^2/(N:ℝ)^3)))*(N*T)/n) := by ring
      _ ≤ _ := by linarith
  · intro b hbm i hi j hj hij hik
    have hle := node_mono N (T*k) J (show i ≤ j by omega)
    have h1 := massErr_sq (n := n) (X := X) h hφ hle
      (hsub (node_ge_first _ _ _ i) hle (node_le_last hm hj _ _))
    have h2 := hb.base b hbm i hi j hj hij hik
    have hv : (0:ℝ) < (j:ℝ)-i := by
      rw [sub_pos]; exact_mod_cast (show i < j by omega)
    rw [node_sub] at h1
    push_cast at h1
    have h5 : ((n:ℝ)^2*(((j:ℝ)-i)/(N*(T*k))*(θ^2/(N:ℝ)^3)))*(N*T)*k/(n*((j:ℝ)-i)) =
        n/(N:ℝ)^3*θ^2 := by field_simp
    have h6 : 0 ≤ n/(N:ℝ)^3*θ^2 := by positivity
    calc _ ≤ (2*(n * massErr f X (node N (T*k) J i) (node N (T*k) J j))^2 +
          2*((n:ℝ)^2*(((j:ℝ)-i)/(N*(T*k))*(θ^2/(N:ℝ)^3))))*(N*T)*k/(n*((j:ℝ)-i)) := by gcongr
      _ = 2*((n * massErr f X (node N (T*k) J i) (node N (T*k) J j))^2*(N*T)*k/(n*((j:ℝ)-i))) +
          2*(((n:ℝ)^2*(((j:ℝ)-i)/(N*(T*k))*(θ^2/(N:ℝ)^3)))*(N*T)*k/(n*((j:ℝ)-i))) := by ring
      _ ≤ _ := by rw [h5]; linarith

end OracleCount.SquareRisk.Lower
