import MenuOrder.Half

/-! # After a new draw level m-1 is seldom wild -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {a b c d k m p : ℕ} {A : ℝ}

theorem calmL_measurable (A : ℝ) (k m : ℕ) : MeasurableSet (calmL A k m) := calm_measurable _ _ _

theorem rareL_measurable (A : ℝ) (k m : ℕ) : MeasurableSet (rareL A k m) := by
  unfold rareL; split_ifs
  · exact MeasurableSet.univ
  · exact (calmL_measurable _ _ _).compl

/-- Constant for the tail. -/
def cwild (f' : ℝ → ℝ) (σ : ℝ) (A : ℝ) : ℝ := (2*32).factorial * 3 * (wid σ * (top f' + A))^32 / (3/8*A)^(2*32)

theorem cwild_nonneg (f' : ℝ → ℝ) (σ : ℝ) (hA : 0 ≤ A) : 0 ≤ cwild f' σ A := by
  have := top_ge f'; have := wid_ge σ; unfold cwild; positivity

/-- The sum over a part of a block. -/
theorem part_tail (w : Window f f' σ n N k (16^(p+1))) (hA : 0 < A) {X : Fin n → ℝ}
    (hX : noi f X N ∈ calmL A k (p+1))
    (hcd : (c = k-16^(p+1) ∧ k = d) ∨ (k = c ∧ d = k+16^(p+1))) (ha : c ≤ a) (hb : b ≤ d)
    (hab : b = a + 16^p) :
    (freshLaw f n N k (16^(p+1))).real {Y | A*8^p < |psum (noi f (fresh N k (16^(p+1)) X Y) N) b -
      psum (noi f (fresh N k (16^(p+1)) X Y) N) a|} ≤ cwild f' σ A * ((1/2:ℝ)^(32*p))^2 := by
  have hprob := w.fresh_prob
  have h16 : 0 < 16^p := by positivity
  obtain ⟨S, δ, -, h2, h3, h4, h5⟩ := fresh_noise w hA.le (by omega) hX hcd ha (by omega) hb
  have ht := top_ge f'
  have hq := wid_ge σ
  have hqt : 2 ≤ wid σ * top f' := by nlinarith
  have e : (b:ℝ) - a = 16^p := by rw [hab]; push_cast; ring
  have e2 : (16:ℝ)^p = 2^p*8^p := by rw [← mul_pow]; norm_num
  rw [e] at h3
  simp only [e] at h4
  have h3' : |δ| ≤ 5/8*(A*8^p) := h3.trans (le_of_eq (by rw [e2, pow_succ]; field_simp; ring))
  have h6 := even_tail (S := S) (p := 32) (x := 3/8*A*8^p) (h2 (fun y => y^(2*32)) (by fun_prop))
    (by positivity) (h4 32 (by norm_num))
  have h7 : (freshLaw f n N k (16^(p+1))).real {Y | A*8^p <
      |psum (noi f (fresh N k (16^(p+1)) X Y) N) b - psum (noi f (fresh N k (16^(p+1)) X Y) N) a|} ≤
      (freshLaw f n N k (16^(p+1))).real {Y | 3/8*A*8^p ≤ |S Y|} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_inside w] with Y hY h
    have h : A*8^p < |psum (noi f (fresh N k (16^(p+1)) X Y) N) b -
      psum (noi f (fresh N k (16^(p+1)) X Y) N) a| := h
    rw [h5 Y hY] at h
    have := abs_add_le (S Y) δ
    change 3/8*A*8^p ≤ |S Y|
    linarith
  refine h7.trans (h6.trans (le_of_eq ?_))
  rw [mul_pow (wid σ * (top f' + A)), mul_pow (3/8*A), cwild]
  have e3 : ((8:ℝ)^p)^(2*32) = (16^p)^32 * (4^p)^32 := by
    rw [← mul_pow, ← mul_pow, pow_mul]
    congr 1
    rw [← pow_mul, mul_comm p 2, pow_mul]; norm_num
  have e4 : ((1/2:ℝ)^(32*p))^2 = 1/(4^p)^32 := by
    rw [← pow_mul, ← pow_mul, show 32*p*2 = 2*(p*32) by ring, pow_mul,
      show ((1:ℝ)/2)^2 = 4⁻¹ by norm_num, inv_pow, one_div]
  rw [e3, e4]
  field_simp

theorem wild_le (w : Window f f' σ n N k (16^m)) (hA : 0 < A) (hm : 1 ≤ m) {X : Fin n → ℝ}
    (hX : noi f X N ∈ calmL A k m) :
    (freshLaw f n N k (16^m)).real {Y | noi f (fresh N k (16^m) X Y) N ∈ rareL A k m} ≤
      (1 + 2*cwild f' σ A) * ((1/2:ℝ)^(32*(m-1)))^2 := by
  have hprob := w.fresh_prob
  have hc := cwild_nonneg f' σ hA.le
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this
    refine measureReal_le_one.trans ?_
    simp; linarith
  obtain ⟨p, rfl⟩ : ∃ p, m = p+1 := ⟨m-1, by omega⟩
  have hle : 16^p ≤ 16^(p+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hl := w.left
  have t1 := part_tail (a := k-16^p) (b := k) w hA hX (Or.inl ⟨rfl, rfl⟩) (by omega) le_rfl (by omega)
  have t2 := part_tail (a := k) (b := k+16^p) w hA hX (Or.inr ⟨rfl, rfl⟩) le_rfl (by omega) rfl
  rw [Nat.add_sub_cancel]
  refine (measureReal_mono (fun Y hY => ?_)).trans ((measureReal_union_le _ _).trans
    (add_le_add t1 t2) |>.trans ?_)
  · have hY : noi f (fresh N k (16^(p+1)) X Y) N ∈ rareL A k (p+1) := hY
    rw [rareL, ite_eq_right (by omega), Nat.add_sub_cancel] at hY
    simp only [calmL, calm, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hY
    refine hY.imp (fun h => ?_) fun h => ?_
    · rw [lsum, ← psum_noi_sub _ _ (Nat.sub_le _ _)] at h; exact h
    · rw [rsum, ← psum_noi_sub _ _ (Nat.le_add_right _ _)] at h; exact h
  · have h0 : 0 ≤ ((1/2:ℝ)^(32*p))^2 := by positivity
    generalize ((1/2:ℝ)^(32*p))^2 = x at h0 ⊢
    generalize cwild f' σ A = C
    linarith

/-- Constant of the fourth moment. -/
def cfo (f' : ℝ → ℝ) (σ : ℝ) (A : ℝ) : ℝ := 8 * (1 + 16 * cfr f' σ A 4)

theorem wsq_fourth (w : Window f f' σ n N k (16^m)) (hA : 0 < A) (hm : 1 ≤ m) {X : Fin n → ℝ}
    (hX : noi f X N ∈ calmL A k m) :
    Integrable (fun Y => (1 + wsq k (16^m) (noi f (fresh N k (16^m) X Y) N))^4)
      (freshLaw f n N k (16^m)) ∧
    ∫ Y, (1 + wsq k (16^m) (noi f (fresh N k (16^m) X Y) N))^4 ∂freshLaw f n N k (16^m) ≤
      cfo f' σ A * ((16:ℝ)^m)^4 := by
  have hprob := w.fresh_prob
  set ρ := freshLaw f n N k (16^m)
  have h := fun l (hl : l ∈ Finset.Ico (k-16^m) (k+16^m)) =>
    fresh_pow w hA.le hm hX hl (show 4 ≠ 0 by norm_num)
  have hR := w.left
  have hc := cfr_nonneg f' σ hA.le 4
  set Zn : (Fin n → ℝ × ℝ) → ℕ → ℝ := fun Y => noi f (fresh N k (16^m) X Y) N
  have hs : Integrable (fun Y => ∑ l ∈ Finset.Ico (k-16^m) (k+16^m), Zn Y l ^ (2*4)) ρ :=
    integrable_finsetSum _ fun l hl => (h l hl).1
  have hi : Integrable (fun Y => 8 * (1 + (2*((16^m:ℕ):ℝ))^3 *
      ∑ l ∈ Finset.Ico (k-16^m) (k+16^m), Zn Y l ^ (2*4))) ρ :=
    ((integrable_const _).add (hs.const_mul _)).const_mul _
  have hle := fun Y => wsq_four_le hR (Zn Y)
  have hZm : Measurable Zn := (noi_meas f n N).comp (fresh_meas N k (16^m) X)
  have h1 : Integrable (fun Y => (1 + wsq k (16^m) (Zn Y))^4) ρ := by
    refine hi.mono' ((((wsq_measurable k _).comp hZm).const_add 1).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun Y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle Y
  refine ⟨h1, (integral_mono h1 hi hle).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) (hs.const_mul _), integral_const_mul,
    integral_finsetSum _ fun l hl => (h l hl).1]
  have h2 := Finset.sum_le_sum fun l hl => (h l hl).2
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show k + 16^m - (k - 16^m) = 2*16^m by omega] at h2
  simp only [integral_const, probReal_univ, one_smul]
  have hr : (1:ℝ) ≤ ((16:ℝ)^m)^4 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  push_cast at h2 ⊢
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2*(16:ℝ)^m)^3 by positivity)
  have e : (2*(16:ℝ)^m)^3 * (2*16^m*cfr f' σ A 4) = 16*cfr f' σ A 4*(16^m)^4 := by ring
  rw [e] at h3
  unfold cfo
  calc _ ≤ 8*(1 + 16*cfr f' σ A 4*(16^m)^4) := by linarith
    _ ≤ _ := by nlinarith

/-- Constant of the inner mean. -/
def cinn (f' : ℝ → ℝ) (σ : ℝ) (A : ℝ) : ℝ := cfo f' σ A + (1 + 2*cwild f' σ A)

theorem cinn_pos (f' : ℝ → ℝ) (σ : ℝ) (hA : 0 ≤ A) : 0 < cinn f' σ A := by
  have := cfr_nonneg f' σ hA 4; have := cwild_nonneg f' σ hA; unfold cinn cfo; positivity

theorem inner_le (w : Window f f' σ n N k (16^m)) (hA : 0 < A) (hm : 1 ≤ m) {X : Fin n → ℝ}
    (hX : noi f X N ∈ calmL A k m) :
    ∫ Y, (1 + wsq k (16^m) (noi f (fresh N k (16^m) X Y) N))^2 *
      (if noi f (fresh N k (16^m) X Y) N ∈ rareL A k m then 1 else 0) ∂freshLaw f n N k (16^m) ≤
      cinn f' σ A * (1/2:ℝ)^(32*(m-1)) * ((16:ℝ)^m)^4 := by
  have hprob := w.fresh_prob
  set ρ := freshLaw f n N k (16^m)
  set Zn : (Fin n → ℝ × ℝ) → ℕ → ℝ := fun Y => noi f (fresh N k (16^m) X Y) N with hZn
  have hZm : Measurable Zn := (noi_meas f n N).comp (fresh_meas N k (16^m) X)
  set s : ℝ := (1/2:ℝ)^(32*(m-1)) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨hi, hle⟩ := wsq_fourth w hA hm hX
  have hE : MeasurableSet {Y | Zn Y ∈ rareL A k m} := hZm (rareL_measurable A k m)
  have hEi : Integrable (fun Y => if Zn Y ∈ rareL A k m then (1:ℝ) else 0) ρ :=
    ((integrable_const (1:ℝ)).indicator hE).congr (ae_of_all _ fun Y => by
      simp [indicator, mem_ofPred_eq])
  have hEv : ∫ Y, (if Zn Y ∈ rareL A k m then (1:ℝ) else 0) ∂ρ = ρ.real {Y | Zn Y ∈ rareL A k m} := by
    rw [← integral_indicator_one hE]
    exact integral_congr_ae (ae_of_all _ fun Y => by simp [indicator, mem_ofPred_eq])
  have hp := wild_le w hA hm hX
  rw [← hEv, ← hs] at hp
  have key : ∫ Y, (1 + wsq k (16^m) (Zn Y))^2 * (if Zn Y ∈ rareL A k m then 1 else 0) ∂ρ ≤
      ∫ Y, (s * (1 + wsq k (16^m) (Zn Y))^4 + s⁻¹ * (if Zn Y ∈ rareL A k m then 1 else 0)) ∂ρ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun Y => ?_)
      ((hi.const_mul s).add (hEi.const_mul s⁻¹)) (ae_of_all _ fun Y => ?_)
    · simp only [Pi.zero_apply]; split_ifs <;> positivity
    · dsimp only
      split_ifs
      · set a := (1 + wsq k (16^m) (Zn Y))^2
        have e : (1 + wsq k (16^m) (Zn Y))^4 = a^2 := by ring
        rw [e]
        have h1 : 0 ≤ s⁻¹ * (s*a - 1)^2 := by positivity
        have h2 : s⁻¹ * (s*a - 1)^2 = s*a^2 - 2*a + s⁻¹ := by field_simp; ring
        have h3 : 0 ≤ a := by positivity
        linarith
      · rw [mul_zero, mul_zero, add_zero]; positivity
  refine key.trans ?_
  rw [integral_add (hi.const_mul s) (hEi.const_mul s⁻¹), integral_const_mul, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hle hs0.le
  have h2 := mul_le_mul_of_nonneg_left hp (inv_pos.2 hs0).le
  have h3 : s⁻¹ * ((1 + 2*cwild f' σ A) * s^2) = (1 + 2*cwild f' σ A) * s := by field_simp
  have h4 : (1:ℝ) ≤ ((16:ℝ)^m)^4 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h5 : (1 + 2*cwild f' σ A) * s ≤ (1 + 2*cwild f' σ A) * s * ((16:ℝ)^m)^4 := by
    have := cwild_nonneg f' σ hA.le
    exact le_mul_of_one_le_right (by positivity) h4
  unfold cinn
  linarith

attribute [irreducible] cwild

end OracleCount.MenuOrder
