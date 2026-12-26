module

public import GridMiddle.Dyadic

/-! Uniform lower tails and mean order on the middle range, including
the integer grid obtained by rounding n^(4/3) down. -/
open MeasureTheory Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

theorem grid_min_lower_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
      (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨κ,K,L,hκ,hK,hL,h⟩ := grid_min_lower_of_visits
  obtain ⟨c,hc,hl⟩ := h 32 le_rfl δ hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [hl,middle_visits hκ hK hL (by positivity : 0 < δ/4)]
    with n low visits G lo up
  exact low G lo up (visits G lo up)

theorem grid_order_log :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      n^3 ≤ G^4 → Room n G →
      c*gridOrder n G ≤ (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ≤ D*gridOrder n G := by
  obtain ⟨c,hc,lower⟩ := grid_min_lower_log (δ := 1/2) (by norm_num)
  obtain ⟨D,hD,N,upper⟩ := grid_min_upper_fine
  refine ⟨c/2,D,by positivity,hD,?_⟩
  filter_upwards [lower,eventually_ge_atTop N] with n h hN G lo up
  constructor
  · rw [div_mul_eq_mul_div]
    exact mean_of_half (mul_nonneg hc.le gridOrder_nonneg) (h G lo up)
  · refine upper n G hN ?_ ?_
    · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
      exact_mod_cast lo
    · exact_mod_cast up.1

theorem grid_min_lower_middle {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G^10 ≤ n^19 →
      (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨c,hc,h⟩ := grid_min_lower_log hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [h,room_old] with n h r G lo up
  exact h G lo (r G up)

theorem grid_order_middle :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      n^3 ≤ G^4 → G^10 ≤ n^19 →
      c*gridOrder n G ≤ (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ≤ D*gridOrder n G := by
  obtain ⟨c,D,hc,hD,h⟩ := grid_order_log
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [h,room_old] with n h r G lo up
  exact h G lo (r G up)

def fourThirds (n : ℕ) := ⌊(n:ℝ)^(4/3:ℝ)⌋₊

private theorem floor_scale {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (ha : 1 ≤ α) :
    let G := ⌊(n:ℝ)^α⌋₊
    n^3 ≤ G^4 ∧ (n:ℝ)^(4/15+α/5)/2 ≤ gridOrder n G ∧
      gridOrder n G ≤ (n:ℝ)^(4/15+α/5) := by
  intro G
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hG : n ≤ G := Nat.le_floor (by
    simpa using rpow_le_rpow_of_exponent_le hn1 ha)
  have hg1 : (1:ℝ) ≤ G := by exact_mod_cast hn.trans hG
  have hg : (0:ℝ) < G := by positivity
  have h1 : (G:ℝ) ≤ (n:ℝ)^α := Nat.floor_le (by positivity)
  have h2 : (n:ℝ)^α ≤ 2*G := by
    have h : (n:ℝ)^α < G+1 := Nat.lt_floor_add_one _
    linarith
  have a := log_le_log hg h1
  have b := log_le_log (by positivity) h2
  rw [log_rpow hn0] at a
  rw [log_rpow hn0,log_mul (by norm_num) hg.ne'] at b
  refine ⟨(pow_le_pow_right₀ hn (by decide : 3 ≤ 4)).trans (Nat.pow_le_pow_left hG _),?_,?_⟩
  · unfold gridOrder
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_div,log_mul,log_rpow]
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · unfold gridOrder
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_mul,log_rpow]
    linarith

theorem grid_min_lower_below {b : ℝ} (hb : b < 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, 1 ≤ α → α ≤ b →
      (iidLaw linearLaw n).real
      {X | gridMinCount ⌊(n:ℝ)^α⌋₊ X < c*(n:ℝ)^(4/15+α/5)} ≤ δ := by
  obtain ⟨c,hc,h⟩ := grid_min_lower_log hδ
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [room_of_power hb,h,eventually_ge_atTop 1] with n room lower hn α ha ha'
  obtain ⟨lo,h1,_⟩ := floor_scale hn ha
  have up := room ⌊(n:ℝ)^α⌋₊ ((Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^α)).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha'))
  refine le_trans (measureReal_mono ?_) (lower _ lo up)
  intro X hx
  change gridMinCount ⌊(n:ℝ)^α⌋₊ X < c/2*(n:ℝ)^(4/15+α/5) at hx
  rw [div_mul_eq_mul_div,mul_div_assoc] at hx
  exact hx.trans_le (mul_le_mul_of_nonneg_left h1 hc.le)

theorem grid_order_below {b : ℝ} (hb : b < 2) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, 1 ≤ α → α ≤ b →
      c*(n:ℝ)^(4/15+α/5) ≤ (∫ X, gridMinCount ⌊(n:ℝ)^α⌋₊ X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount ⌊(n:ℝ)^α⌋₊ X ∂iidLaw linearLaw n) ≤ D*(n:ℝ)^(4/15+α/5) := by
  obtain ⟨c,D,hc,hD,h⟩ := grid_order_log
  refine ⟨c/2,D,by positivity,hD,?_⟩
  filter_upwards [room_of_power hb,h,eventually_ge_atTop 1] with n room order hn α ha ha'
  obtain ⟨lo,h1,h2⟩ := floor_scale hn ha
  have up := room ⌊(n:ℝ)^α⌋₊ ((Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^α)).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha'))
  obtain ⟨l,u⟩ := order _ lo up
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left h1 hc.le).trans l,u.trans (mul_le_mul_of_nonneg_left h2 hD.le)⟩

theorem grid_min_lower_powers {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, 1 ≤ α → α ≤ 19/10 →
      (iidLaw linearLaw n).real
      {X | gridMinCount ⌊(n:ℝ)^α⌋₊ X < c*(n:ℝ)^(4/15+α/5)} ≤ δ :=
  grid_min_lower_below (by norm_num : (19/10:ℝ)<2) hδ

theorem grid_order_powers :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, 1 ≤ α → α ≤ 19/10 →
      c*(n:ℝ)^(4/15+α/5) ≤ (∫ X, gridMinCount ⌊(n:ℝ)^α⌋₊ X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount ⌊(n:ℝ)^α⌋₊ X ∂iidLaw linearLaw n) ≤ D*(n:ℝ)^(4/15+α/5) :=
  grid_order_below (by norm_num : (19/10:ℝ)<2)

theorem grid_min_lower_four_thirds {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (iidLaw linearLaw n).real
      {X | gridMinCount (fourThirds n) X < c*(n:ℝ)^(8/15:ℝ)} ≤ δ := by
  obtain ⟨c,hc,h⟩ := grid_min_lower_powers hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  simpa only [fourThirds,show (4/15:ℝ)+(4/3)/5 = 8/15 by norm_num] using
    hn (4/3) (by norm_num) (by norm_num)

theorem grid_order_four_thirds :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(8/15:ℝ) ≤ (∫ X, gridMinCount (fourThirds n) X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount (fourThirds n) X ∂iidLaw linearLaw n) ≤ D*(n:ℝ)^(8/15:ℝ) := by
  obtain ⟨c,D,hc,hD,h⟩ := grid_order_powers
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [h] with n hn
  simpa only [fourThirds,show (4/15:ℝ)+(4/3)/5 = 8/15 by norm_num] using
    hn (4/3) (by norm_num) (by norm_num)

def threeHalves (n : ℕ) := ⌊(n:ℝ)^(3/2:ℝ)⌋₊

theorem grid_min_lower_three_halves {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (iidLaw linearLaw n).real
      {X | gridMinCount (threeHalves n) X < c*(n:ℝ)^(17/30:ℝ)} ≤ δ := by
  obtain ⟨c,hc,h⟩ := grid_min_lower_powers hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  simpa only [threeHalves,show (4/15:ℝ)+(3/2)/5 = 17/30 by norm_num] using
    hn (3/2) (by norm_num) (by norm_num)

theorem grid_order_three_halves :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(17/30:ℝ) ≤ (∫ X, gridMinCount (threeHalves n) X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount (threeHalves n) X ∂iidLaw linearLaw n) ≤ D*(n:ℝ)^(17/30:ℝ) := by
  obtain ⟨c,D,hc,hD,h⟩ := grid_order_powers
  refine ⟨c,D,hc,hD,?_⟩
  filter_upwards [h] with n hn
  simpa only [threeHalves,show (4/15:ℝ)+(3/2)/5 = 17/30 by norm_num] using
    hn (3/2) (by norm_num) (by norm_num)

end OracleCount.GridMiddle
