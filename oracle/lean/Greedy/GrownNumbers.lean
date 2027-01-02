import Greedy.GrownPlaces

/-!
# The constants

The argument has a list of conditions on its constants (`Sizes` and `Costs`). `numbers` meets them.
With r = n^(1/6), so that n^(-1/3) = 1/r^2, and y^3 = log log M, short bins are those shorter than
ξ y/r^2, and a cut in a short bin is expensive if its noise is at least c₀ y^3/n.
-/

open Set
noncomputable section
namespace GrownTree
open GrownNoise

/-- Lengths below ρ = ξ y/r^2 are short. -/
def shortLen (ξ y r : ℝ) : ℝ := ξ*y/r^2
/-- Cuts are tested at this distance from the ends. -/
def testLen (B M r : ℝ) : ℝ := 1/(2*B*√M*r^2)
/-- Precision of the tests. -/
def testGap (b r : ℝ) : ℝ := 6/(b*r^5)

/-- Simple facts on M, r and y once they are large. -/
theorem big_facts (Y : ℝ) (hY : 28 ≤ Y) {M y : ℝ} (hM0 : 0 < M) (hy0 : 0 ≤ y)
    (hy : y^3 = Real.log (Real.log M)) (hM : Real.exp (Y^3) ≤ Real.log M) :
    Y ≤ y ∧ y^3 ≤ Real.log M ∧ 16*Real.log M ≤ √M := by
  have h1 : Y^3 ≤ y^3 := by
    rw [hy, ← Real.log_exp (Y^3)]
    exact Real.log_le_log (Real.exp_pos _) hM
  have h2 : Y ≤ y := le_of_pow_le_pow_left₀ (by norm_num) hy0 h1
  have hl0 : 0 < Real.log M := (Real.exp_pos _).trans_le hM
  have h3 : y^3 ≤ Real.log M := by
    rw [hy]; linarith [Real.log_le_sub_one_of_pos hl0]
  refine ⟨h2, h3, ?_⟩
  have h4 : 28 ≤ Real.log M := by
    have : Y ≤ Y^3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set l := Real.log M
  have h5 : √M = Real.exp (l/2) := by
    have e : M = Real.exp (l/2)^2 := by
      rw [← Real.exp_natCast_mul]; push_cast
      rw [mul_div_cancel₀ _ (two_ne_zero), Real.exp_log hM0]
    rw [e, Real.sqrt_sq (Real.exp_pos _).le]
  rw [h5]
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (l/2) (by linarith) 3)
  norm_num [Nat.factorial]
  nlinarith [mul_nonneg (by linarith : 0 ≤ l) (by nlinarith : 0 ≤ l^2-784)]

set_option maxHeartbeats 1600000 in
/-- For large r and M all conditions on the constants hold. -/
theorem numbers {b B K κ t : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hB : 1 ≤ B) (hK : 0 ≤ K) (hκ : 0 < κ)
    (ht : 0 < t) (ht1 : t ≤ 1) : ∃ ε β ξ c₀ k₁ D₀ q₁ : ℝ, 0 < ε ∧ 0 < β ∧ 0 < ξ ∧ 0 < k₁ ∧
      ∃ Y : ℝ, 28 ≤ Y ∧ ∀ (n : ℕ) (r M y : ℝ), Y ≤ r → r^6 = n → 0 < M → M ≤ r^2 → 0 ≤ y →
        y^3 = Real.log (Real.log M) → Real.exp (Y^3) ≤ Real.log M →
        Sizes n (cellSteps r M) M b B (testGap b r) (testLen B M r) (β*shortLen ξ y r)
          (D₀*shortLen ξ y r) (q₁*y^3/n) (6*B/b) ∧
        Costs b B K κ t ε (testGap b r) (testLen B M r) (shortLen ξ y r) β (c₀*y^3/n) (q₁*y^3/n)
          (D₀*shortLen ξ y r) (k₁*shortLen ξ y r^2) := by
  set C₀ := b/(8*(B+1))*(κ*(t/8)^2/8)^2 with hC₀
  have hC0 : 0 < C₀ := by positivity
  set a₁ := κ*(t/8)^2/16 with ha₁
  have ha1 : 0 < a₁ := by positivity
  set ε := min a₁ (min (t/16) (b/2)) with hε
  have hε0 : 0 < ε := by positivity
  set β := min 1 (C₀/(4*K^2+1)) with hβ
  have hβ0 : 0 < β := by positivity
  set C₁ := 8*(√(B+1)+1)^2/b with hC₁
  have hC1 : 0 < C₁ := by positivity
  set c₀ := b/(1536*C₁) with hc₀
  have hc0 : 0 < c₀ := by positivity
  -- ξ small against K and C₁
  set C₂ := K^2*(4*C₁+2) + 1 with hC₂
  have hC2 : 1 ≤ C₂ := by have : 0 ≤ K^2*(4*C₁+2) := by positivity
                          linarith
  set ξ := min 1 (b/(384*C₂)) with hξ
  have hξ0 : 0 < ξ := by positivity
  have hξ1 : ξ ≤ 1 := min_le_left _ _
  have hξ3 : ξ^3 ≤ ξ := pow_le_of_le_one hξ0.le hξ1 (by norm_num)
  have hξC : ξ*(384*C₂) ≤ b := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  set q₁ := 2*(C₁*(2*c₀+2*(K^2*ξ^3))) + 2*(K^2*ξ^3) with hq₁
  have hq0 : 0 ≤ q₁ := by positivity
  have hqb : 192*q₁ ≤ b := by
    have e1 : 192*(4*C₁*c₀) = b/2 := by rw [hc₀]; field_simp; norm_num
    have e2 : q₁ = 4*C₁*c₀ + (C₂-1)*ξ^3 := by rw [hq₁, hC₂]; ring
    have e3 : (C₂-1)*ξ^3 ≤ C₂*ξ := by
      calc _ ≤ C₂*ξ^3 := by gcongr; linarith
        _ ≤ _ := by gcongr
    linarith
  set k₁ := min (κ^2*t^3/96*β^2) (min (C₀/4) (c₀/ξ^3)) with hk₁
  have hk0 : 0 < k₁ := by positivity
  set D₀ := 2*K/β + ε/β^2 with hD₀
  have hD0 : 0 < D₀ := by positivity
  set g₀ := 2*c₀+2*(K^2*ξ^3) with hg₀
  have hg0 : 0 < g₀ := by positivity
  -- one lower bound for everything
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, max (28 + 1/ξ + 8/(b*β) + 36*D₀^2/b^2 + 6*B/b + 24*B/b)
      (12*B/(b*a₁) + 96/(b*t) + 4/t + 2*ε/(β^2*b) + 8*B*g₀/b) ≤ Y := ⟨_, le_rfl⟩
  obtain ⟨hYa, hYb⟩ := max_le_iff.mp hY
  have p1 : 0 < 1/ξ := by positivity
  have p2 : 0 < 8/(b*β) := by positivity
  have p3 : 0 < 36*D₀^2/b^2 := by positivity
  have p4 : 0 < 6*B/b := by positivity
  have p5 : 0 < 24*B/b := by positivity
  have p6 : 0 < 12*B/(b*a₁) := by positivity
  have p7 : 0 < 96/(b*t) := by positivity
  have p8 : 0 < 4/t := by positivity
  have p9 : 0 < 2*ε/(β^2*b) := by positivity
  have p10 : 0 < 8*B*g₀/b := by positivity
  have hY28 : 28 ≤ Y := by linarith
  refine ⟨ε, β, ξ, c₀, k₁, D₀, q₁, hε0, hβ0, hξ0, hk0, Y, hY28,
    fun n r M y hr hrn hM0 hMr hy0 hy hM => ?_⟩
  obtain ⟨y1, y2, y3⟩ := big_facts Y hY28 hM0 hy0 hy hM
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hn' : (0:ℝ) < n := by rw [← hrn]; positivity
  have hYl : Y ≤ Real.log M := by
    have : Y ≤ Y^3 := le_self_pow₀ (by linarith) (by norm_num)
    have : Y^3 ≤ y^3 := by gcongr
    linarith
  set l := Real.log M with hldef
  have hl0 : 0 < l := by linarith
  set p := √M with hpdef
  have hp2 : p^2 = M := Real.sq_sqrt hM0.le
  have hp0 : 0 < p := Real.sqrt_pos.mpr hM0
  have hpr : p ≤ r := Real.sqrt_le_iff.mpr ⟨hr0.le, hMr⟩
  have hlp : l ≤ p := by linarith
  have hYp : Y ≤ p := hYl.trans hlp
  have hyl : y ≤ l := (le_self_pow₀ (by linarith : 1 ≤ y) (by norm_num)).trans y2
  have hyr : y ≤ r := hyl.trans (hlp.trans hpr)
  set t' := cellSteps r M with ht'def
  have hrM : r^2 ≤ r^4/M := by
    rw [le_div_iff₀ hM0]
    calc r^2*M ≤ r^2*r^2 := by gcongr
      _ = _ := by ring
  have t1 : r^4/M ≤ t' := Nat.le_ceil _
  have t2 : (t':ℝ) ≤ 2*(r^4/M) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ r^4/M by positivity)
    have h2 : (t':ℝ) = (⌈r^4/M⌉₊:ℝ) := rfl
    have h3 : 1 ≤ r^2 := one_le_pow₀ hr1
    rw [h2]; linarith
  have t0 : 0 < t' := Nat.ceil_pos.mpr (by positivity)
  have t0' : (0:ℝ) < t' := by exact_mod_cast t0
  have t3 : r^2 ≤ t' := hrM.trans t1
  have t4 : r ≤ √(t':ℝ) := Real.le_sqrt_of_sq_le t3
  have t5 : √(t':ℝ)*√t' = t' := Real.mul_self_sqrt t0'.le
  -- scales
  have hN1 : (steps M:ℝ) ≤ M/l := Nat.floor_le (by positivity)
  have hf1 : p ≤ first M := Nat.le_ceil _
  have hf0 : 0 < first M := Nat.ceil_pos.mpr hp0
  have hf2 : (first M:ℝ) ≤ 2*p := by
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg M)
    have h2 : (first M:ℝ) = (⌈√M⌉₊:ℝ) := rfl
    rw [h2]; linarith
  have hMl : 16*p ≤ M/l := by
    rw [le_div_iff₀ hl0, ← hp2]
    nlinarith
  have hN2 : M/l < (steps M:ℝ)+1 := Nat.lt_floor_add_one _
  have hfN : first M ≤ steps M := by
    have : (first M:ℝ) ≤ steps M := by linarith
    exact_mod_cast this
  have hNt : (steps M:ℝ)*t' ≤ 2*r^4/l := by
    calc _ ≤ (M/l)*(2*(r^4/M)) := by gcongr
      _ = _ := by field_simp
  have hN3 : ((steps M:ℝ)+1)*t' ≤ 4*r^4/l := by
    have h1 : (1:ℝ) ≤ steps M := by linarith
    have h2 : ((steps M:ℝ)+1)*t' ≤ (2*(steps M:ℝ))*t' :=
      mul_le_mul_of_nonneg_right (by linarith) t0'.le
    have h3 : 4*r^4/l = 2*(2*r^4/l) := by ring
    rw [h3]; linarith
  -- the three lengths
  set ρ := shortLen ξ y r with hρdef
  have hρe : ρ = ξ*y/r^2 := rfl
  have hξy : 1 ≤ ξ*y := by
    have : 1/ξ ≤ y := by linarith
    rw [div_le_iff₀ hξ0] at this; linarith
  have hy' : 0 < y := by linarith
  have hρ0 : 0 < ρ := by rw [hρe]; positivity
  have hρ1 : 1/r^2 ≤ ρ := by rw [hρe]; gcongr
  have hρ2 : ρ ≤ 1/r := by
    rw [hρe, div_le_div_iff₀ (by positivity) hr0]
    calc ξ*y*r ≤ 1*r*r := by gcongr
      _ = _ := by ring
  have hρ3 : ρ^3 = ξ^3*y^3/n := by rw [hρe, ← hrn]; field_simp
  set h₀ := testLen B M r with hh₀def
  have hh₀e : h₀ = 1/(2*B*p*r^2) := rfl
  have hh0 : 0 < h₀ := by rw [hh₀e]; positivity
  set γ := testGap b r with hγdef
  have hγe : γ = 6/(b*r^5) := rfl
  have hγ0 : 0 < γ := by rw [hγe]; positivity
  have hnγ : n*B*γ = 6*B/b*r := by rw [hγe, ← hrn]; field_simp
  have hnh : n*h₀ = r^4/(2*B*p) := by rw [hh₀e, ← hrn]; field_simp
  have hl' : 36*D₀^2/b^2*(ξ*y)^2 ≤ l := by
    calc _ ≤ y*(1*y)^2 := by gcongr; linarith
      _ = y^3 := by ring
      _ ≤ l := y2
  have hdr : 36*(D₀*(ξ*y))^2 ≤ b^2*l := by
    have := mul_le_mul_of_nonneg_left hl' (show 0 ≤ b^2 by positivity)
    refine le_trans (le_of_eq ?_) this; field_simp
  have hgap : 2*γ ≤ h₀ := by
    have h1 : 24*B/b ≤ r := by linarith
    rw [div_le_iff₀ hb] at h1
    rw [hγe, hh₀e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2*6*(2*B*p*r^2) = 24*B*p*r^2 := by ring
      _ ≤ (r*b)*r*r^2 := by gcongr
      _ = b*r^4 := by ring
      _ ≤ 1*(b*r^5) := by
        rw [one_mul]; gcongr
        norm_num
  constructor
  · refine ⟨by exact_mod_cast hn', t0, hM0, by linarith, hγ0.le, p4.le, by positivity, by positivity,
      ?_, ?_, ?_, ?_, hgap, ?_, by linarith, ?_, ?_, ?_⟩
    · rw [hnγ]; gcongr
    · rw [hnγ]
      refine le_trans ?_ t3
      calc 6*B/b*r ≤ r*r := by gcongr; linarith
        _ = _ := by ring
    · refine hN3.trans ?_
      have h1 : n*b*(β*ρ-h₀) = b*β*(ξ*y)*r^4 - b*(n*h₀) := by rw [hρe, ← hrn]; field_simp
      rw [h1, hnh]
      have h2 : 4*r^4/l ≤ b*β/2*r^4 := by
        rw [div_le_iff₀ hl0]
        have h3 : 8/(b*β) ≤ l := by linarith
        rw [div_le_iff₀ (by positivity)] at h3
        calc 4*r^4 = 8*(r^4/2) := by ring
          _ ≤ l*(b*β)*(r^4/2) := by gcongr
          _ = _ := by ring
      have h4 : b*(r^4/(2*B*p)) ≤ b*β/2*r^4 := by
        have h3 : 8/(b*β) ≤ p := by linarith
        rw [div_le_iff₀ (by positivity)] at h3
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        have h5 : 1 ≤ p*(b*β) := by linarith
        have h6 : b ≤ B*(p*(b*β)) := hb1.trans (one_le_mul_of_one_le_of_one_le hB h5)
        calc b*r^4 ≤ B*(p*(b*β))*r^4 := by gcongr
          _ = _ := by ring
      have h5 : b*β*1*r^4 ≤ b*β*(ξ*y)*r^4 := by gcongr
      linarith
    · have h1 : n*B*h₀ = r^4/(2*p) := by
        rw [mul_right_comm, hnh]; field_simp
      rw [h1]
      calc r^4/(2*p) = p/2*(r^4/M) := by rw [← hp2]; field_simp
        _ ≤ ((first M:ℝ)-1)*t' :=
          mul_le_mul (by linarith) t1 (by positivity) (by linarith)
    · have h1 : D₀*ρ*√(t':ℝ) ≤ b*slope M := by
        refine le_of_sq_le_sq ?_ (mul_nonneg hb.le (Real.sqrt_nonneg _))
        have h2 : slope M^2 = l/M := Real.sq_sqrt (by positivity)
        rw [mul_pow, Real.sq_sqrt t0'.le, mul_pow b, h2, hρe]
        calc (D₀*(ξ*y/r^2))^2*t' ≤ (D₀*(ξ*y/r^2))^2*(2*(r^4/M)) := by gcongr
          _ = 2*(D₀*(ξ*y))^2/M := by field_simp
          _ ≤ b^2*l/M :=
            div_le_div_of_nonneg_right (by linarith [sq_nonneg (D₀*(ξ*y))]) hM0.le
          _ = _ := by ring
      calc D₀*ρ*t' = D₀*ρ*√(t':ℝ)*√t' := by rw [mul_assoc _ (√(t':ℝ)), t5]
        _ ≤ b*slope M*√t' := by gcongr
        _ = _ := by ring
    · calc 9*(D₀*ρ)^2*(steps M*t') ≤ 9*(D₀*ρ)^2*(2*r^4/l) := by gcongr
        _ = 18*(D₀*(ξ*y))^2/l := by rw [hρe]; field_simp; norm_num
        _ ≤ b^2 := by
          rw [div_le_iff₀ hl0]; linarith [sq_nonneg (D₀*(ξ*y))]
    · rw [← hy]
      calc 192*n*(q₁*y^3/n) = 192*q₁*y^3 := by field_simp
        _ ≤ _ := by gcongr
    · have hd : steps M/first M ≠ 0 := (Nat.div_pos hfN hf0).ne'
      exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 4 hd)).trans (Nat.mul_div_le _ _)
  · have hy3 : y^3 ≤ r := y2.trans (hlp.trans hpr)
    refine ⟨ht, ht1, hρ0, hβ0, min_le_left _ _, by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      hγ0.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : 12*B/(b*a₁) ≤ r := by linarith
      rw [div_le_iff₀ (by positivity)] at h1
      calc 2*B*γ = 12*B/(b*r^5) := by rw [hγe]; ring
        _ ≤ r*(b*a₁)/(b*r^5) := by gcongr
        _ = a₁*(1/r^2)^2 := by field_simp
        _ ≤ _ := by gcongr
    · have h1 : 96/(b*t) ≤ r := by linarith
      rw [div_le_iff₀ (by positivity)] at h1
      calc γ = 96/(16*b*r^5) := by rw [hγe]; field_simp; norm_num
        _ ≤ r*(b*t)/(16*b*r^5) := by gcongr
        _ = t/16*(1/r^4) := by field_simp
        _ ≤ t/16*(1/r^2) := by
          gcongr
          norm_num
        _ ≤ _ := by gcongr
    · have h1 : 4/t ≤ p := by linarith
      rw [div_le_iff₀ ht] at h1
      calc h₀ ≤ 1/(2*1*p*r^2) := by rw [hh₀e]; gcongr
        _ = 4/(8*p*r^2) := by field_simp; norm_num
        _ ≤ p*t/(8*p*r^2) := by gcongr
        _ = t/8*(1/r^2) := by field_simp
        _ ≤ _ := by gcongr
    · have h1 : β ≤ C₀/(4*K^2+1) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    · have h1 : k₁ ≤ κ^2*t^3/96*β^2 := min_le_left _ _
      calc k₁*ρ^2 ≤ κ^2*t^3/96*β^2*ρ^2 := by gcongr
        _ = _ := by ring
    · have h1 : k₁ ≤ C₀/4 := (min_le_right _ _).trans (min_le_left _ _)
      gcongr
    · have h1 : k₁ ≤ c₀/ξ^3 := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      calc k₁*ρ^2*ρ = k₁*ρ^3 := by ring
        _ = k₁*ξ^3*y^3/n := by rw [hρ3]; ring
        _ ≤ _ := by gcongr
    · have h1 : 2*ε/(β^2*b) ≤ r := by linarith
      rw [div_le_iff₀ (by positivity)] at h1
      calc ε*ρ/β^2 ≤ ε*(1/r)/β^2 := by gcongr
        _ = 2*ε/(2*r*β^2) := by field_simp
        _ ≤ r*(β^2*b)/(2*r*β^2) := by gcongr
        _ = _ := by field_simp
    · refine le_of_eq ?_
      rw [hD₀]; ring
    · have h1 : 8*B*g₀/b ≤ r := by linarith
      rw [div_le_iff₀ hb] at h1
      have h2 : 2*(c₀*y^3/n)+2*(K^2*ρ^3) = g₀*y^3/n := by rw [hρ3, hg₀]; ring
      rw [h2, div_le_iff₀ hn']
      have h3 : b/2*(h₀/2)*n = b/4*(n*h₀) := by ring
      rw [h3, hnh]
      calc g₀*y^3 ≤ g₀*r := by gcongr
        _ = 8*B*g₀*r/(8*B) := by field_simp
        _ ≤ r*b*r/(8*B) := by gcongr
        _ ≤ r*b*r^2/(8*B) := by
          gcongr
          exact le_self_pow₀ hr1 (by norm_num)
        _ = b/4*(r^4/(2*B*r)) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    · refine le_of_eq ?_
      rw [hρ3, hq₁]; ring

end GrownTree
