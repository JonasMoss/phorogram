module
public import GridH1.WindowProbability
public import GridH1.CertifiedSplit

/-! Simultaneous control of the three denominator groups. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {f g : ℝ → ℝ} {A B lo hi lam a C K F δ ε : ℝ} {O : Set ℝ}

def WitnessBound {n : ℕ} (f : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G : ℕ) (C x Y Z R₁ R₂ R₃ H z : ℝ) : Prop :=
  BandBound f A B O X G C R₁ (1/(x*x^110)) (1/x^110) H z ∧
  BandBound f A B O X G C R₂ (1/(x*Y)) (1/Y) H z ∧
  BandBound f A B O X G C R₃ (1/(x*Z)) (1/Z) H z

theorem witness_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) (calm : OracleCount.Calm g a A B O) (ha : a ≠ 0)
    (hc : 0 ≤ C) (hd : 0 < δ) (he : 0 < ε) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ᶠ n : ℕ in atTop, ∀ (G Q : ℕ) (H Y Z R₁ R₂ R₃ : ℝ), let x := bandRoot n
      WindowBase n G Q x H → x^110 ≤ Y → Y ≤ Z → Z ≤ x^160 → x*Z^2 ≤ G →
       0 < R₁ → 0 < R₂ → 0 < R₃ →
      (n:ℝ)/G*R₁^2 ≤ x^110/κ → (n:ℝ)/G*R₂^2 ≤ Y/κ →
      (n:ℝ)/G*R₃^2 ≤ Z/κ →
      (iidLaw (densLaw f) n).real {X | ¬ WitnessBound f A B O X G C x Y Z R₁ R₂ R₃ H (δ*H*G/x^80)} ≤ ε := by
  have := hf.prob
  obtain ⟨κ,hκ,win⟩ := window_probability hf spot hA hB calm ha hc hd (by positivity : 0 < ε/3)
  refine ⟨κ,hκ,?_⟩
  filter_upwards [win,
    bandRoot_atTop.eventually (eventually_gt_atTop 1)]
    with n p big G Q H Y Z R₁ R₂ R₃ x base yl yz zh mesh p₁ p₂ p₃ s₁ s₂ s₃
  have hx : 1 < x := big
  have xp : 0 < x := by linarith
  have single (R W : ℝ) (rp : 0 < R) (wl : x^110 ≤ W) (wh : W ≤ Z)
      (sep : (n:ℝ)/G*R^2 ≤ W/κ) :
      (iidLaw (densLaw f) n).real {X | ¬ BandBound f A B O X G C R (1/(x*W)) (1/W) H
        (δ*H*G/x^80)} ≤ ε/3 := by
    have wp := (show 0 < x^110 by positivity).trans_le wl
    have eq := sq_sqrt wp.le
    have win : WindowScale n G Q x R (1/(x*W)) H (√W) κ := by
      refine ⟨base,rp,?_,?_,?_,?_,by positivity,by rw [eq]⟩
      · apply le_of_sq_le_sq _ (by positivity)
        rw [eq,← pow_mul]; exact wl
      · apply le_of_sq_le_sq _ (by positivity)
        rw [eq,← pow_mul]; exact wh.trans zh
      · rw [eq]; refine le_trans ?_ mesh; gcongr
      · rwa [eq]
    simpa only [eq] using p G Q R _ H _ win
  have b₁ := single _ _ p₁ le_rfl (yl.trans yz) s₁
  have b₂ := single _ _ p₂ yl yz s₂
  have b₃ := single _ _ p₃ (yl.trans yz) le_rfl s₃
  have bad := (measureReal_union_le _ _).trans (add_le_add b₁
    ((measureReal_union_le _ _).trans (add_le_add b₂ b₃)))
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (bad.trans_eq (by ring))
  intro X fail
  by_contra h
  obtain ⟨l,r⟩ := not_or.mp h
  exact fail ⟨not_not.mp l,not_not.mp (not_or.mp r).1,not_not.mp (not_or.mp r).2⟩

def VariableBound {n : ℕ} (f : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G : ℕ) (C x R₁ R₂ R₃ H z : ℝ) : Prop :=
  BandBound f A B O X G C R₁ (1/x^111) (1/x^110) H z ∧
  BandBound f A B O X G C R₂ (1/x^131) (1/x^130) H z ∧
  BandBound f A B O X G C R₃ (1/x^151) (1/x^150) H z

theorem variable_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) (calm : OracleCount.Calm g a A B O) (ha : a ≠ 0)
    (hc : 0 ≤ C) (hd : 0 < δ) (he : 0 < ε) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ᶠ n : ℕ in atTop, ∀ (G Q : ℕ) (H R₁ R₂ R₃ : ℝ), let x := bandRoot n
      WindowBase n G Q x H → 0 < R₁ → 0 < R₂ → 0 < R₃ →
      (n:ℝ)/G*R₁^2 ≤ (x^55)^2/κ → (n:ℝ)/G*R₂^2 ≤ (x^65)^2/κ →
      (n:ℝ)/G*R₃^2 ≤ (x^75)^2/κ →
      (iidLaw (densLaw f) n).real {X | ¬ VariableBound f A B O X G C x R₁ R₂ R₃ H (δ*H*G/x^80)} ≤ ε := by
  obtain ⟨κ,hκ,win⟩ := witness_probability hf spot hA hB calm ha hc hd he
  refine ⟨κ,hκ,?_⟩
  filter_upwards [win,bandRoot_atTop.eventually (eventually_gt_atTop 1)]
    with n p big G Q H R₁ R₂ R₃ x base p₁ p₂ p₃ s₁ s₂ s₃
  have hx : 1 < x := big
  have mesh : x*(x^150)^2 ≤ G := by
    refine le_trans ?_ base.grid
    rw [← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ hx.le (by decide)
  rw [← pow_mul] at s₁ s₂ s₃
  have b := p G Q H (x^130) (x^150) R₁ R₂ R₃ base (pow_le_pow_right₀ hx.le (by decide))
    (pow_le_pow_right₀ hx.le (by decide)) (pow_le_pow_right₀ hx.le (by decide)) mesh
    p₁ p₂ p₃ s₁ s₂ s₃
  simpa only [x,WitnessBound,VariableBound,show (bandRoot n)*(bandRoot n)^110 = (bandRoot n)^111 by ring,
    show (bandRoot n)*(bandRoot n)^130 = (bandRoot n)^131 by ring,show (bandRoot n)*(bandRoot n)^150 = (bandRoot n)^151 by ring] using b

def TripleBound {n : ℕ} (f : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G : ℕ) (C x K H z : ℝ) : Prop :=
  BandBound f A B O X G C (x^92) (1/x^111) (1/x^110) H z ∧
  BandBound f A B O X G C (x^102) (1/x^131) (1/x^130) H z ∧
  BandBound f A B O X G C (K*x^112) (1/x^151) (1/x^150) H z

theorem triple_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) (calm : OracleCount.Calm g a A B O) (ha : a ≠ 0)
    (hc : 0 ≤ C) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G Q : ℕ) (H F K : ℝ), let x := bandRoot n
      0 < F → F ≤ x → 0 < K → K ≤ x →
      x^320/F ≤ G → (G:ℝ) ≤ F*x^320 → 0 < Q → (Q:ℝ) ≤ F*x^144 →
      x^32/F ≤ H → H ≤ F*x^32 → H^2 = (n:ℝ)/G*Q →
      (iidLaw (densLaw f) n).real {X | ¬ TripleBound f A B O X G C x K H (δ*H*G/x^80)} ≤ ε := by
  obtain ⟨κ,hκ,prob⟩ := variable_probability hf spot hA hB calm ha hc hd he
  have kp : 0 < κ := by linarith
  filter_upwards [prob,bandRoot_atTop.eventually (eventually_ge_atTop κ),
    bandRoot_atTop.eventually (eventually_gt_atTop 1)]
    with n p kx big G Q H F K x fp hf' hk hk' gl gu qp qu hl hu eq
  have hx : 1 < x := big
  have xp : 0 < x := by linarith
  have size : (n:ℝ) = x^240 := by
    unfold x bandRoot
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have grid : x^319 ≤ G := le_trans (by field_simp; exact hf') gl
  have gp := (show 0 < x^319 by positivity).trans_le grid
  have up : G ≤ n^2 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow,size,← pow_mul]
    exact gu.trans ((mul_le_mul_of_nonneg_right hf' (by positivity)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ hx.le (by decide)))
  have base : WindowBase n G Q x H := by
    refine ⟨size,grid,up,qp,qu.trans ?_,le_trans ?_ hl,hu.trans (by gcongr),eq⟩
    · calc
        _ ≤ x*x^144 := by gcongr
        _ = x^319*(1/x^174) := by field_simp
        _ ≤ _ := by gcongr
    · refine le_trans (pow_le_pow_right₀ hx.le (by decide : 26 ≤ 31)) ?_
      field_simp; exact hf'
  have nu : (n:ℝ)/G ≤ 1/x^79 := by
    rw [size]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) grid).trans_eq (by field_simp)
  refine p G Q H (x^92) (x^102) (K*x^112) base (by positivity) (by positivity) (by positivity) ?_ ?_ ?_
  · calc
      _ ≤ 1/x^79*(x^92)^2 := by gcongr
      _ ≤ (x^55)^2/x := by field_simp; exact one_le_pow₀ hx.le
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1/x^79*(x^102)^2 := by gcongr
      _ ≤ (x^65)^2/x := by field_simp; exact one_le_pow₀ hx.le
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1/x^79*(x*x^112)^2 := by gcongr
      _ ≤ (x^75)^2/x := by field_simp; exact one_le_pow₀ hx.le
      _ ≤ _ := by gcongr

theorem critical_arithmetic {n G Q : ℕ} {x h H : ℝ} (xp : 0 < x) (fp : 1 ≤ F)
    (fk : 4*F^2 ≤ K) (sz : (n:ℝ) = x^240) (gl : x^320/F ≤ G)
    (gu : (G:ℝ) ≤ F*x^320) (qp : 0 < Q) (qu : (Q:ℝ) ≤ F*x^144)
    (hp : 0 < h) (hl : x^32/F ≤ H) (eq : h*Q = H) :
    1/(K*x^80) ≤ (n:ℝ)/G ∧ (n:ℝ)/G ≤ K/x^80 ∧ 4/h ≤ K*x^112 ∧ x^32/K ≤ h*Q := by
  have f0 : 0 < F := by linarith
  have le : F ≤ K := by nlinarith
  have kp := f0.trans_le le
  have gp := (show 0 < x^320/F by positivity).trans_le gl
  rw [sz]
  refine ⟨?_,?_,?_,(div_le_div_of_nonneg_left (by positivity) f0 le).trans (hl.trans_eq eq.symm)⟩
  · rw [div_le_div_iff₀ (by positivity) gp]
    linarith only [gu,mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ x^320)]
  · calc
      _ ≤ x^240/(x^320/F) := by gcongr
      _ = F/x^80 := by field_simp
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ hp]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (Q:ℝ))
    rw [mul_assoc (K*x^112),eq]
    calc
      _ ≤ 4*(F*x^144) := by gcongr
      _ = 4*F^2*x^112*(x^32/F) := by field_simp
      _ ≤ _ := by gcongr

end OracleCount.GridH1
