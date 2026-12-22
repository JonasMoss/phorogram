module

public import LineUpper.Uniform
public import LineUpper.Sup
public import LineUpper.Consec
public import H1Counts.Upper

/-! The statistics of a sample on [0,1] that bound the count, with expectations that are explicit
in the density. The sample size k is random later; ν is its mean. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g φ γ : ℝ → ℝ} {k m : ℕ} {ν θ G : ℝ}

theorem Dens.var_le (hD : Dens f g) : (∫ x in (0:ℝ)..1, |g x|) ≤ 1 + ∫ x in (0:ℝ)..1, g x ^ 2 := by
  have h1 : (∫ x in (0:ℝ)..1, |g x|) ≤ ∫ x in (0:ℝ)..1, (1 + g x ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hD.int 0 1).abs
      (intervalIntegrable_const.add (hD.sq 0 1)) fun x _ => ?_
    nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x)]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hD.sq 0 1)] at h1
  simpa using h1

theorem Dens.sup_le (hD : Dens f g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    f x ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := by
  have h1 : ∀ y ∈ Icc (0:ℝ) 1, f x - ∫ z in (0:ℝ)..1, |g z| ≤ f y := by
    intro y hy
    have h2 := hD.ftc y x
    have h3 : |∫ z in y..x, g z| ≤ ∫ z in (0:ℝ)..1, |g z| := by
      refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g) (μ := volume)).trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hD.int 0 1).abs) (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall ?_)
      intro z hz
      rcases le_total y x with h | h
      · rw [uIoc_of_le h] at hz; exact ⟨hy.1.trans_lt hz.1, hz.2.trans hx.2⟩
      · rw [uIoc_of_ge h] at hz; exact ⟨hx.1.trans_lt hz.1, hz.2.trans hy.2⟩
    linarith [le_abs_self (∫ z in y..x, g z)]
  have h2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one intervalIntegrable_const
    (hD.cont.intervalIntegrable _ _) h1
  rw [hD.mass] at h2
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h2
  linarith [hD.var_le]

theorem Dens.prim_le (hD : Dens f g) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    prim f r - prim f l ≤ (2 + ∫ x in (0:ℝ)..1, g x ^ 2)*(r-l) := by
  rw [prim_sub hD.cont]
  have := intervalIntegral.integral_mono_on (μ := volume) hlr (hD.cont.intervalIntegrable _ _)
    intervalIntegrable_const fun x hx => hD.sup_le (x := x) ⟨hl.trans hx.1, hx.2.trans hr⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

theorem Dens.sq_mass_le (hD : Dens f g) :
    (∫ x in (0:ℝ)..1, f x ^ 2) ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := by
  have h1 : (∫ x in (0:ℝ)..1, f x ^ 2) ≤ ∫ x in (0:ℝ)..1, (2 + ∫ x in (0:ℝ)..1, g x ^ 2)*f x := by
    refine intervalIntegral.integral_mono_on zero_le_one ((hD.cont.pow 2).intervalIntegrable _ _)
      ((hD.cont.intervalIntegrable _ _).const_mul _) fun x hx => ?_
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (hD.sup_le hx) (hD.nonneg x)
  rwa [intervalIntegral.integral_const_mul, hD.mass, mul_one] at h1

theorem Dens.cellErr_le (hD : Dens f g) (hk : 0 < k) (hm : 0 < m) :
    Integrable (fun X => cellErr f X m) (iidLaw (densLaw f) k) ∧
      (∫ X, cellErr f X m ∂iidLaw (densLaw f) k) ≤ k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv (j : ℕ) (hj : j ∈ Finset.range m) := hD.mass_var (n := k) hk
    (l := (j:ℝ)/m) (r := ((j+1:ℕ):ℝ)/m) (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm'.le)
    (by rw [div_le_one hm']; exact_mod_cast Finset.mem_range.mp hj)
  have hi (j : ℕ) (hj : j ∈ Finset.range m) :
      Integrable (fun X : Fin k → ℝ => (k*massErr f X (j/m) ((j+1:ℕ)/m))^2) (iidLaw (densLaw f) k) := by
    simp_rw [mul_pow]; exact (hv j hj).1.const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold cellErr
  rw [integral_finsetSum _ hi]
  have h1 : ∀ j ∈ Finset.range m, (∫ X : Fin k → ℝ, (k*massErr f X (j/m) ((j+1:ℕ)/m))^2
      ∂iidLaw (densLaw f) k) ≤ k*(prim f (((j+1:ℕ):ℝ)/m) - prim f ((j:ℝ)/m)) := by
    intro j hj
    simp_rw [mul_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hv j hj).2 (by positivity)).trans_eq ?_
    field_simp
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ => prim f ((j:ℝ)/m)), div_self hm'.ne',
    hD.prim_one]
  simp [prim_zero]

/-- The deterministic bound for a sample of size k, split by whether k is near its mean ν. -/
def UnitBound (φ γ : ℝ → ℝ) (ν θ : ℝ) (m k : ℕ) (y : Fin k → ℝ) (v : ℝ) : Prop :=
  (¬ (ν/2 ≤ k ∧ (k:ℝ) ≤ 2*ν) ∧ v = k) ∨
  ((ν/2 ≤ k ∧ (k:ℝ) ≤ 2*ν) ∧ ∃ V K : ℝ, 0 ≤ V ∧
    (∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → (k*massErr φ y l r)^2 ≤ K) ∧
    (∀ P, PartitionOn (fun _ => True) P →
      (occupied y P:ℝ) ≤ V + 24*(k:ℝ)^(1/3:ℝ)*(k*histLoss φ y P)) ∧
    v = V + 3*(k*(2+∫ x in (0:ℝ)..1, γ x ^ 2)/m + θ + K/θ) + 4 +
      24*(k:ℝ)^(1/3:ℝ)*(36*k*(∫ x in (0:ℝ)..1, γ x ^ 2)/m^2 + 6*m/k*(cellErr φ y m + 2*K) +
        6*(ν-k)^2/k*∫ x in (0:ℝ)..1, φ x ^ 2))

set_option maxHeartbeats 400000 in
theorem unit_stat : ∃ C : ℝ, 0 < C ∧ ∀ (φ γ : ℝ → ℝ), Dens φ γ → ∀ (ν θ : ℝ), 16 ≤ ν → 2 ≤ θ →
    ν = θ^3 → ∀ k : ℕ, ∃ v : (Fin k → ℝ) → ℝ, Integrable v (iidLaw (densLaw φ) k) ∧
      (∫ y, v y ∂iidLaw (densLaw φ) k) ≤
        C*(1+∫ x in (0:ℝ)..1, γ x ^ 2)*(θ^2 + θ/ν*(k-ν)^2) ∧
      ∀ᵐ y ∂iidLaw (densLaw φ) k, UnitBound φ γ ν θ ⌈θ⌉₊ k y (v y) := by
  obtain ⟨C₁, hC₁, hmaj⟩ := uniform_majorant
  obtain ⟨M, hM, hsup⟩ := sup_stat
  refine ⟨8*C₁+4000+1200*M, by positivity, fun φ γ hD ν θ hν hθ hνθ k => ?_⟩
  have := hD.prob
  have hθ0 : 0 < θ := by linarith
  have hν0 : 0 < ν := by linarith
  let G := ∫ x in (0:ℝ)..1, γ x ^ 2
  let F := ∫ x in (0:ℝ)..1, φ x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hF : F ≤ 2+G := hD.sq_mass_le
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hdev : 0 ≤ θ/ν*(k-ν)^2 := by positivity
  by_cases hk : ν/2 ≤ k ∧ (k:ℝ) ≤ 2*ν
  swap
  · refine ⟨fun _ => k, integrable_const _, ?_, Eventually.of_forall fun y => .inl ⟨hk, rfl⟩⟩
    rw [integral_const, probReal_univ, one_smul]
    have h1 : (k:ℝ) ≤ 4*(1/ν*(k-ν)^2) := by
      rw [not_and_or, not_le, not_le] at hk
      have h2 : (k:ℝ)*ν ≤ 4*(k-ν)^2 := by
        have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
        rcases hk with h | h <;> nlinarith
      calc (k:ℝ) = k*ν/ν := by field_simp
        _ ≤ 4*(k-ν)^2/ν := by gcongr
        _ = _ := by ring
    have h2 : 1/ν*(k-ν)^2 ≤ θ/ν*(k-ν)^2 := by gcongr; linarith
    have h3 : 4*(θ/ν*(k-ν)^2) ≤ (8*C₁+4000+1200*M)*(1+G)*(θ^2+θ/ν*(k-ν)^2) := by
      have h4 : 4 ≤ (8*C₁+4000+1200*M)*(1+G) := by nlinarith
      exact mul_le_mul h4 (by nlinarith) hdev (by positivity)
    linarith
  · obtain ⟨hk1, hk2⟩ := hk
    have hk8 : (8:ℝ) ≤ k := by linarith
    have hk0 : (0:ℝ) < k := by linarith
    have hkp : 0 < k := by exact_mod_cast hk0
    obtain ⟨hT0, hT3, -⟩ := cube_scale k
    set T := (k:ℝ)^(1/3:ℝ)
    have hT2 : 2 ≤ T := by
      by_contra! h
      have : T^3 < 2^3 := pow_lt_pow_left₀ h hT0 (by norm_num)
      linarith
    have hTθ : T ≤ 2*θ := by
      by_contra! h
      have : (2*θ)^3 < T^3 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
      have h3 : 0 < θ^3 := by positivity
      nlinarith
    let m := ⌈θ⌉₊
    have hm1 : θ ≤ m := Nat.le_ceil θ
    have hm2 : (m:ℝ) ≤ 2*θ := by linarith [Nat.ceil_lt_add_one hθ0.le]
    have hm0 : (0:ℝ) < m := by linarith
    have hmp : 0 < m := by exact_mod_cast hm0
    obtain ⟨V, hV0, hVi, hVe, hV⟩ := hmaj φ γ hD k T hT2 hT3
    obtain ⟨K, hKi, hKe, hK⟩ := hsup φ γ hD k
    obtain ⟨hWi, hWe⟩ := hD.cellErr_le hkp hmp
    let v (y : Fin k → ℝ) := V y + 3*(k*(2+G)/m + θ + K y/θ) + 4 +
      24*T*(36*k*G/m^2 + 6*m/k*(cellErr φ y m + 2*K y) + 6*(ν-k)^2/k*F)
    let c₀ := 3*(k*(2+G)/m + θ) + 4 + 24*T*(36*k*G/m^2 + 6*(ν-k)^2/k*F)
    let c₁ := 3/θ + 24*T*(12*m/k)
    let c₂ := 24*T*(6*m/k)
    have hv (y) : v y = (V y + c₁*K y) + (c₂*cellErr φ y m + c₀) := by
      simp only [v, c₀, c₁, c₂]; ring
    have i1 : Integrable (fun y => V y + c₁*K y) (iidLaw (densLaw φ) k) := hVi.add (hKi.const_mul c₁)
    have i2 : Integrable (fun y => c₂*cellErr φ y m + c₀) (iidLaw (densLaw φ) k) :=
      (hWi.const_mul c₂).add (integrable_const c₀)
    have hve : v = fun y => (V y + c₁*K y) + (c₂*cellErr φ y m + c₀) := funext hv
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [hve]; exact i1.add i2
    · rw [hve, integral_add i1 i2, integral_add hVi (hKi.const_mul c₁), integral_const_mul,
        integral_add (hWi.const_mul c₂) (integrable_const c₀), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      have hc1 : 0 ≤ c₁ := by positivity
      have hc2 : 0 ≤ c₂ := by positivity
      have d1 := mul_le_mul_of_nonneg_left hKe hc1
      have d2 := mul_le_mul_of_nonneg_left hWe hc2
      have a1 : C₁*(1+∫ x in (0:ℝ)..1, |γ x|)*T^2 ≤ C₁*(2+G)*(4*θ^2) := by
        have h1 := hD.var_le
        have h2 : T^2 ≤ 4*θ^2 := by nlinarith
        have h3 : 0 ≤ ∫ x in (0:ℝ)..1, |γ x| :=
          intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC₁.le) h2 (by positivity) (by positivity)
        change _ ≤ 2 + ∫ x in (0:ℝ)..1, γ x ^ 2
        linarith
      have b1 : (k:ℝ)/m ≤ 2*θ^2 := by
        rw [div_le_iff₀ hm0]
        calc (k:ℝ) ≤ 2*θ^3 := by linarith
          _ = 2*θ^2*θ := by ring
          _ ≤ _ := by gcongr
      have b2 : (k:ℝ)/m^2 ≤ 2*θ := by
        rw [div_le_iff₀ (by positivity)]
        calc (k:ℝ) ≤ 2*θ^3 := by linarith
          _ = 2*θ*θ^2 := by ring
          _ ≤ _ := by gcongr
      have b3 : (k:ℝ)/θ ≤ 2*θ^2 := by
        rw [div_le_iff₀ hθ0]
        calc (k:ℝ) ≤ 2*θ^3 := by linarith
          _ = _ := by ring
      have b4 : T*m ≤ 4*θ^2 := by nlinarith
      have b5 : T*((ν-k)^2/k) ≤ 4*(θ/ν*(k-ν)^2) := by
        have h1 : (ν-k)^2/k ≤ (k-ν)^2/(ν/2) := by
          rw [show (ν-k)^2 = (k-ν)^2 by ring]; gcongr
        calc _ ≤ 2*θ*((k-ν)^2/(ν/2)) := by gcongr
          _ = _ := by ring
      have a2 : c₁*(M*k) ≤ M*(6*θ^2) + M*(1152*θ^2) := by
        have : c₁*(M*k) = M*(3*(k/θ)) + M*(288*(T*m)) := by simp only [c₁]; field_simp; ring
        rw [this]
        have q1 := mul_le_mul_of_nonneg_left b3 hM.le
        have q2 := mul_le_mul_of_nonneg_left b4 hM.le
        linarith
      have a3 : c₂*k ≤ 576*θ^2 := by
        have : c₂*k = 144*(T*m) := by simp only [c₂]; field_simp; ring
        rw [this]; linarith
      have a4 : c₀ ≤ 3*((2+G)*(2*θ^2) + θ) + 4 + 24*(36*(G*(2*θ*(2*θ)))) +
          144*((2+G)*(4*(θ/ν*(k-ν)^2))) := by
        have h1 : c₀ = 3*((2+G)*(k/m) + θ) + 4 + 24*(36*(G*(T*(k/m^2)))) +
            144*(F*(T*((ν-k)^2/k))) := by simp only [c₀]; ring
        rw [h1]
        have h2 : T*(k/m^2) ≤ 2*θ*(2*θ) := by gcongr
        have h3 : 0 ≤ T*((ν-k)^2/k) := by positivity
        gcongr
      have hθ2 : θ ≤ θ^2 := by nlinarith
      have h4 : 4 ≤ θ^2 := by nlinarith
      change _ ≤ (8*C₁+4000+1200*M)*(1+G)*(θ^2+θ/ν*(k-ν)^2)
      set Δ := θ/ν*(k-ν)^2
      have p1 : 0 ≤ G*θ^2 := by positivity
      have p2 : 0 ≤ G*Δ := by positivity
      have p3 : 0 ≤ C₁*Δ := by positivity
      have p4 : 0 ≤ C₁*(G*Δ) := by positivity
      have p5 : 0 ≤ M*Δ := by positivity
      have p6 : 0 ≤ M*(G*Δ) := by positivity
      have p7 : 0 ≤ C₁*(G*θ^2) := by positivity
      have p8 : 0 ≤ M*(G*θ^2) := by positivity
      have p9 : 0 ≤ M*θ^2 := by positivity
      have p10 : 0 ≤ C₁*θ^2 := by positivity
      have p11 : 0 ≤ Δ := hdev
      have e1 : (8*C₁+4000+1200*M)*(1+G)*(θ^2+Δ) = 8*(C₁*θ^2) + 8*(C₁*Δ) + 8*(C₁*(G*θ^2)) +
          8*(C₁*(G*Δ)) + 4000*θ^2 + 4000*Δ + 4000*(G*θ^2) + 4000*(G*Δ) + 1200*(M*θ^2) +
          1200*(M*Δ) + 1200*(M*(G*θ^2)) + 1200*(M*(G*Δ)) := by ring
      have e2 : C₁*(2+G)*(4*θ^2) = 8*(C₁*θ^2) + 4*(C₁*(G*θ^2)) := by ring
      have e3 : 3*((2+G)*(2*θ^2) + θ) + 4 + 24*(36*(G*(2*θ*(2*θ)))) + 144*((2+G)*(4*Δ)) =
          12*θ^2 + 6*(G*θ^2) + 3*θ + 4 + 3456*(G*θ^2) + 1152*Δ + 576*(G*Δ) := by ring
      rw [e1]
      rw [e2] at a1
      rw [e3] at a4
      linarith
    · filter_upwards [hK, hV] with y h1 h2
      exact .inr ⟨⟨hk1, hk2⟩, V y, K y, hV0 y, h1, fun P hP => h2 _ P hP, rfl⟩

end OracleCount
