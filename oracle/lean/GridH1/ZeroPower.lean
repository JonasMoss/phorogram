module

public import GridH1.ZeroCov
public import GridCounts.Order

/-! # The exponents in a shell of a power zero

At distance r of a zero with exponent α < 2, the levels cost C n^{4/15} G^{1/5} r^s with s > 0, up
to powers of log n. The factor `crowd` is at most a constant times r^(-s), since it is above 1 only
where n r^α is at most of order G ≤ C₀ n^{3/4}. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {c u v lo hi r α : ℝ} {n G K : ℕ}

theorem log_pow_le (p : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    (1+log n)^p ≤ C*(n:ℝ)^ε := by
  set δ := ε/(p+1)
  have hδ : 0 < δ := by positivity
  refine ⟨(1+1/δ)^p, one_le_pow₀ (by linarith [show 0 < 1/δ by positivity]), fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ log n := log_nonneg hn1
  have h1 : log n ≤ (n:ℝ)^δ/δ := log_le_rpow_div (by linarith) hδ
  have h2 : 1 ≤ (n:ℝ)^δ := one_le_rpow hn1 hδ.le
  have h3 : 1+log n ≤ (1+1/δ)*(n:ℝ)^δ := by
    rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
  calc (1+log n)^p ≤ ((1+1/δ)*(n:ℝ)^δ)^p := by gcongr
    _ = (1+1/δ)^p*(n:ℝ)^(δ*p) := by rw [mul_pow, rpow_mul_natCast (by linarith)]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 ?_) (by positivity)
      simp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith

/-- The factor for crowded cells is absorbed by a power of r. -/
theorem crowd_absorb {C₀ s : ℝ} (hlo : 0 < lo) (hC₀ : 0 < C₀) (hα : 0 < α) (hs : 0 < s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n G : ℕ), 0 < n → (G:ℝ) ≤ C₀*(n:ℝ)^(3/4:ℝ) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      crowd n G (lo*r^α)*r^s ≤ C := by
  obtain ⟨C, hC, hlog⟩ := log_pow_le 1 (show 0 < s/(4*α) by positivity)
  refine ⟨1 + C*(C₀/lo)^(s/α), le_add_of_nonneg_right (by positivity), ?_⟩
  intro n G hn hG r hr hr1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hD : 0 ≤ C*(C₀/lo)^(s/α) := by positivity
  unfold crowd
  split_ifs with h
  · rw [one_mul]
    have := rpow_le_one hr.le hr1 hs.le
    linarith
  · have h1 : r^α ≤ C₀/lo*(n:ℝ)^(-(1/4):ℝ) := by
      have h2 := (not_lt.mp h).trans hG
      have e : (n:ℝ)^(3/4:ℝ) = n*(n:ℝ)^(-(1/4):ℝ) := by
        rw [← rpow_one_add' hn'.le (by norm_num)]; norm_num
      rw [e] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hlo]
      refine le_of_mul_le_mul_left ?_ hn'
      linarith
    have h3 : r^s ≤ (C₀/lo)^(s/α)*(n:ℝ)^(-(s/(4*α))) := by
      calc r^s = (r^α)^(s/α) := by rw [← rpow_mul hr.le]; congr 1; field_simp
        _ ≤ (C₀/lo*(n:ℝ)^(-(1/4):ℝ))^(s/α) := by gcongr
        _ = _ := by
          rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hn'.le]
          congr 2; field_simp
    have h4 := hlog n hn
    rw [pow_one] at h4
    have hl : 0 ≤ 1+log n := by linarith [log_natCast_nonneg n]
    calc (1+log n)*r^s ≤ (C*(n:ℝ)^(s/(4*α)))*((C₀/lo)^(s/α)*(n:ℝ)^(-(s/(4*α)))) := by gcongr
      _ = C*(C₀/lo)^(s/α)*((n:ℝ)^(s/(4*α))*(n:ℝ)^(-(s/(4*α)))) := by ring
      _ = C*(C₀/lo)^(s/α) := by rw [← rpow_add hn', add_neg_cancel, rpow_zero, mul_one]
      _ ≤ _ := by linarith

theorem root_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x+y) ≤ √x + √y := by
  rw [sqrt_le_left (by positivity), add_sq, sq_sqrt hx, sq_sqrt hy]
  have : 0 ≤ 2*√x*√y := by positivity
  linarith

/-- The long pairs. -/
theorem length_term {C₀ : ℝ} (hc : 0 < c) (hlo : 0 < lo) (hC₀ : 0 < C₀) (hn : 0 < n)
    (hG0 : 0 < G) (hG : (G:ℝ) ≤ C₀*(n:ℝ)^(3/4:ℝ)) (hr : 0 < r) :
    √((n:ℝ)^(1/3:ℝ)*r^((1+α)/3)*(r/(lo*(c*n*(lo*r^α)/G^2)))) ≤
      √(C₀^(8/5:ℝ)/(lo^2*c))*(gridOrder n G*r^((2-α)/3)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG0
  have hJ := gridOrder_nonneg (n := n) (G := G)
  rw [← sqrt_sq (show 0 ≤ gridOrder n G*r^((2-α)/3) by positivity),
    ← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  have e1 : (gridOrder n G*r^((2-α)/3))^2 = (n:ℝ)^(8/15:ℝ)*(G:ℝ)^(2/5:ℝ)*r^((4-2*α)/3) := by
    unfold gridOrder
    rw [mul_pow, mul_pow, ← rpow_mul_natCast hn'.le, ← rpow_mul_natCast hG'.le,
      ← rpow_mul_natCast hr.le]
    norm_num
    left
    congr 1; ring
  have e2 : (n:ℝ)^(1/3:ℝ)*r^((1+α)/3)*(r/(lo*(c*n*(lo*r^α)/G^2))) =
      1/(lo^2*c)*((G:ℝ)^2*((n:ℝ)^(1/3:ℝ)/n)*(r^((1+α)/3)*r/r^α)) := by
    have : 0 < r^α := by positivity
    field_simp
  have e3 : r^((1+α)/3)*r/r^α = r^((4-2*α)/3) := by
    rw [← rpow_add_one hr.ne', ← rpow_sub hr]; congr 1; ring
  have e4 : (n:ℝ)^(1/3:ℝ)/n = (n:ℝ)^(-(2/3):ℝ) := by
    rw [← rpow_sub_one hn'.ne']; norm_num
  have e5 : (G:ℝ)^2*(n:ℝ)^(-(2/3):ℝ) ≤ C₀^(8/5:ℝ)*((n:ℝ)^(8/15:ℝ)*(G:ℝ)^(2/5:ℝ)) := by
    have h1 : (G:ℝ)^2 = (G:ℝ)^(2/5:ℝ)*(G:ℝ)^(8/5:ℝ) := by
      rw [← rpow_add hG', ← rpow_natCast]; norm_num
    have h2 : (G:ℝ)^(8/5:ℝ) ≤ C₀^(8/5:ℝ)*(n:ℝ)^(6/5:ℝ) := by
      calc _ ≤ (C₀*(n:ℝ)^(3/4:ℝ))^(8/5:ℝ) := by gcongr
        _ = _ := by
          rw [mul_rpow hC₀.le (by positivity), ← rpow_mul hn'.le]; norm_num
    have h3 : (n:ℝ)^(6/5:ℝ)*(n:ℝ)^(-(2/3):ℝ) = (n:ℝ)^(8/15:ℝ) := by
      rw [← rpow_add hn']; norm_num
    calc _ = (G:ℝ)^(2/5:ℝ)*(G:ℝ)^(8/5:ℝ)*(n:ℝ)^(-(2/3):ℝ) := by rw [h1]
      _ ≤ (G:ℝ)^(2/5:ℝ)*(C₀^(8/5:ℝ)*(n:ℝ)^(6/5:ℝ))*(n:ℝ)^(-(2/3):ℝ) := by gcongr
      _ = C₀^(8/5:ℝ)*(((n:ℝ)^(6/5:ℝ)*(n:ℝ)^(-(2/3):ℝ))*(G:ℝ)^(2/5:ℝ)) := by ring
      _ = _ := by rw [h3]
  rw [e1, e2, e3, e4]
  calc _ ≤ 1/(lo^2*c)*(C₀^(8/5:ℝ)*((n:ℝ)^(8/15:ℝ)*(G:ℝ)^(2/5:ℝ))*r^((4-2*α)/3)) := by gcongr
    _ = _ := by ring

/-- The pairs with a large oscillation of f. -/
theorem energy_term (hc : 0 < c) (hlo : 0 < lo) (hhi : 0 < hi) (hn : 0 < n) (hG0 : 0 < G)
    (hr : 0 < r) :
    √((n:ℝ)^(1/3:ℝ)*r^((1+α)/3)*(hi*r^3*(r^α)^2/(lo^4*(c*(lo*r^α)/(G^2*n))))^(1/5:ℝ)) =
      √((hi/(lo^5*c))^(1/5:ℝ))*(gridOrder n G*r^((7+4*α)/15)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG0
  have hJ := gridOrder_nonneg (n := n) (G := G)
  rw [← sqrt_sq (show 0 ≤ gridOrder n G*r^((7+4*α)/15) by positivity),
    ← sqrt_mul (by positivity)]
  congr 1
  have e1 : (gridOrder n G*r^((7+4*α)/15))^2 =
      (n:ℝ)^(8/15:ℝ)*(G:ℝ)^(2/5:ℝ)*r^((14+8*α)/15) := by
    unfold gridOrder
    rw [mul_pow, mul_pow, ← rpow_mul_natCast hn'.le, ← rpow_mul_natCast hG'.le,
      ← rpow_mul_natCast hr.le]
    norm_num
    left
    congr 1; ring
  have hra : 0 < r^α := by positivity
  have e2 : hi*r^3*(r^α)^2/(lo^4*(c*(lo*r^α)/(G^2*n))) =
      hi/(lo^5*c)*((r^3*r^α)*((G:ℝ)^2*n)) := by field_simp
  have e3 : (r^3*r^α)^(1/5:ℝ) = r^((3+α)/5) := by
    rw [← rpow_natCast, ← rpow_add hr, ← rpow_mul hr.le]; congr 1; push_cast; ring
  have e4 : ((G:ℝ)^2*n)^(1/5:ℝ) = (G:ℝ)^(2/5:ℝ)*(n:ℝ)^(1/5:ℝ) := by
    rw [mul_rpow (by positivity) hn'.le, ← rpow_natCast, ← rpow_mul hG'.le]; norm_num
  have e5 : (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/5:ℝ) = (n:ℝ)^(8/15:ℝ) := by
    rw [← rpow_add hn']; norm_num
  have e6 : r^((1+α)/3)*r^((3+α)/5) = r^((14+8*α)/15) := by
    rw [← rpow_add hr]; congr 1; ring
  rw [e1, e2, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    e3, e4, ← e5, ← e6]
  ring

/-- **The levels in a shell of a power zero.** -/
theorem power_shell {C₀ : ℝ} (hc : 0 < c) (hlo : 0 < lo) (hhi : 1 ≤ hi) (hC₀ : 0 < C₀)
    (hα : 0 < α) (hα2 : α < 2) : ∃ C s : ℝ, 0 ≤ C ∧ 0 < s ∧ ∀ (n G K : ℕ), 0 < G → 0 < n →
    (G:ℝ) ≤ C₀*(n:ℝ)^(3/4:ℝ) → ∀ {f g : ℝ → ℝ}, Dens f g → StrictMonoOn (prim f) (Icc 0 1) →
    ∀ {u v r : ℝ}, 0 < r → r ≤ 1 → Shell f g lo hi u v (r^α) r →
    Cov f g c n G K u v (C*(gridOrder n G*r^s + (1+log n)^3*K)) := by
  let s₁ := (2-α)/3
  let s₂ := (7+4*α)/15
  let s := min s₁ s₂/2
  have hs₁ : 0 < s₁ := div_pos (by linarith) (by norm_num)
  have hs₂ : 0 < s₂ := by positivity
  have hs : 0 < s := by positivity
  obtain ⟨A, hA, hcov⟩ := cov_shell hlo hhi
  obtain ⟨Q, hQ, hcrowd⟩ := crowd_absorb (α := α) (s := s) hlo hC₀ hα hs
  let D₁ := √(C₀^(8/5:ℝ)/(lo^2*c))
  let D₂ := √((hi/(lo^5*c))^(1/5:ℝ))
  have hD₁ : 0 ≤ D₁ := sqrt_nonneg _
  have hD₂ : 0 ≤ D₂ := sqrt_nonneg _
  refine ⟨A*(Q*(D₁+D₂)+1), s, by positivity, hs, ?_⟩
  intro n G K hG0 hn hG f g hf hF u v r hr hr1 sh
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG0
  have hJ := gridOrder_nonneg (n := n) (G := G)
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  have hra : 0 < r^α := by positivity
  let τ := (n:ℝ)^(1/3:ℝ)*r^((1+α)/3)
  have hτ : 0 < τ := by positivity
  have hτ3 : (n:ℝ)*r^α*r = τ^3 := by
    simp only [τ]
    rw [mul_pow, ← rpow_mul_natCast hn'.le, ← rpow_mul_natCast hr.le]
    have e : (1+α)/3*((3:ℕ):ℝ) = α+1 := by push_cast; ring
    rw [e, rpow_add_one hr.ne']
    norm_num
    ring
  let R₁ := r/(lo*(c*n*(lo*r^α)/G^2))
  let Y := hi*r^3*(r^α)^2/(lo^4*(c*(lo*r^α)/(G^2*n)))
  let R₂ := Y^(1/5:ℝ)
  have hR₁ : 0 < R₁ := by positivity
  have hY : 0 < Y := by positivity
  have hR₂ : 0 < R₂ := by positivity
  have hR5 : R₂^5 = Y := by
    simp only [R₂]; rw [← rpow_mul_natCast hY.le]; norm_num
  have h1 := hcov n G K hG0 hn τ hτ hf hF sh hτ3 hc (add_pos hR₁ hR₂) (by
    change R₁^5 + Y ≤ _
    rw [← hR5]
    exact pow_add_pow_le hR₁.le hR₂.le (by norm_num))
  refine h1.mono ?_
  have h2 : √(τ*(R₁+R₂)) ≤ (D₁+D₂)*(gridOrder n G*(r^s*r^s)) := by
    rw [mul_add]
    refine (root_add (by positivity) (by positivity)).trans ?_
    have h3 := length_term (α := α) hc hlo hC₀ hn hG0 hG hr
    have h4 := energy_term (α := α) hc hlo (by linarith : 0 < hi) hn hG0 hr
    have e : r^s*r^s = r^(min s₁ s₂) := by
      rw [← rpow_add hr]; congr 1; simp only [s]; ring
    have h5 : r^s₁ ≤ r^s*r^s := by
      rw [e]; exact rpow_le_rpow_of_exponent_ge hr hr1 (min_le_left _ _)
    have h6 : r^s₂ ≤ r^s*r^s := by
      rw [e]; exact rpow_le_rpow_of_exponent_ge hr hr1 (min_le_right _ _)
    rw [add_mul]
    refine add_le_add (h3.trans ?_) (h4.le.trans ?_)
    · change D₁*(gridOrder n G*r^s₁) ≤ _
      gcongr
    · change D₂*(gridOrder n G*r^s₂) ≤ _
      gcongr
  have hc0 : 0 ≤ crowd n G (lo*r^α) := zero_le_one.trans (crowd_one _ _ _)
  have h7 : crowd n G (lo*r^α)*√(τ*(R₁+R₂)) ≤ Q*(D₁+D₂)*(gridOrder n G*r^s) := by
    calc _ ≤ crowd n G (lo*r^α)*((D₁+D₂)*(gridOrder n G*(r^s*r^s))) := by gcongr
      _ = (crowd n G (lo*r^α)*r^s)*((D₁+D₂)*(gridOrder n G*r^s)) := by ring
      _ ≤ Q*((D₁+D₂)*(gridOrder n G*r^s)) := by
        have := hcrowd n G hn hG r hr hr1; gcongr
      _ = _ := by ring
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have h8 : 0 ≤ gridOrder n G*r^s := by positivity
  have h9 : 0 ≤ Q*(D₁+D₂)*((1+log n)^3*K) := by positivity
  linarith

end OracleCount.GridH1
