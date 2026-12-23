module

public import H1Counts.Major

/-! # Tree sums over the cells inside a set

These are the deterministic parts of the count on a thin region. Only cells inside a set W are used.
The sums are bounded by integrals over W where f is positive, because a cell on which f vanishes
somewhere has weight zero. -/

open MeasureTheory Set Filter OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open H1Counts (phi share)

variable {f g h : ℝ → ℝ} {W : Set ℝ} {d e k p q J : ℕ} {T : ℝ}

/-- The cell lies in W. -/
def Rel (f : ℝ → ℝ) (W : Set ℝ) (e k : ℕ) : Prop := cellSet f e k ⊆ W

/-- The part of W where f is positive. -/
def Pos (f : ℝ → ℝ) (W : Set ℝ) : Set ℝ := W ∩ {x | 0 < f x}

theorem pos_meas (hf : Continuous f) (hW : MeasurableSet W) : MeasurableSet (Pos f W) :=
  hW.inter (measurableSet_lt measurable_const hf.measurable)

theorem indicator_total {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ x in (0:ℝ)..1, S.indicator h x = ∫ x in Ioc 0 1 ∩ S, h x := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hS]

open Classical in
/-- `tree_sum` for the cells inside W. -/
theorem rel_tree (hD : Dens f g) (hW : MeasurableSet W) (hh : IntegrableOn h (Ioc 0 1))
    (h0 : ∀ x, 0 ≤ h x) (d J : ℕ) :
    ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), (if Rel f W (d+p) q then
      phi (level' f d p q) * cellInt f h (d+p) q else 0) ≤ 12*∫ x in Ioc 0 1 ∩ Pos f W, h x := by
  have hP := pos_meas hD.cont hW
  let h' := (Pos f W).indicator h
  have hh' : IntegrableOn h' (Ioc 0 1) := hh.indicator hP
  have h0' (x) : 0 ≤ h' x := indicator_nonneg (fun x _ => h0 x) x
  have key : ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
      phi (level' f d p q) * cellInt f h' (d+p) q ≤ 12*∫ x in (0:ℝ)..1, h' x :=
    (tree_sum (m := cellInt f h') (a := cellMin f) (cellInt_nonneg hD.cont h0') hD.cellMin_nonneg
      (cellInt_split hD.cont hh') (fun _ _ hk => (hD.cellMin_child hk).1)
      (fun _ _ hk => (hD.cellMin_child hk).2) d J).trans
      (mul_le_mul_of_nonneg_left (cellInt_total hD.cont hh' h0' d) (by norm_num))
  rw [indicator_total hP] at key
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_).trans key
  have hl : 0 ≤ level' f d p q := mul_nonneg (hD.cellMin_nonneg _ _) (Real.sqrt_nonneg _)
  split_ifs with hr
  · rcases (hD.cellMin_nonneg (d+p) q).eq_or_lt with h1 | h1
    · have : phi (level' f d p q) = 0 := by
        rw [level', ← h1, zero_mul, phi, ite_eq_left zero_lt_one]
      rw [this, zero_mul, zero_mul]
    · refine le_of_eq (congrArg _ (setIntegral_congr_fun (cellSet_meas hD.cont _ _) fun x hx => ?_))
      exact (indicator_of_mem (show x ∈ Pos f W from
        ⟨hr hx, h1.trans_le (hD.cellMin_le hx)⟩) h).symm
  · exact mul_nonneg (phi_nonneg hl) (cellInt_nonneg hD.cont h0' _ _)

open Classical in
/-- The number of root cells inside W, from their mass. -/
theorem rel_roots (hD : Dens f g) (hW : MeasurableSet W) (d : ℕ) :
    ((Finset.range (2^d)).filter fun k => Rel f W d k).card * width d ≤
      ∫ x in Ioc 0 1 ∩ W, f x := by
  have hf : IntegrableOn f (Ioc 0 1) := (hD.cont.intervalIntegrable 0 1).1
  let f' := W.indicator f
  have hf' : IntegrableOn f' (Ioc 0 1) := hf.indicator hW
  have h0' (x) : 0 ≤ f' x := indicator_nonneg (fun x _ => hD.nonneg x) x
  have h1 := cellInt_total hD.cont hf' h0' d
  rw [indicator_total hW] at h1
  refine le_trans ?_ h1
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun k hk => ?_
  split_ifs with hr
  · rw [hD.width_eq (Finset.mem_range.mp hk)]
    refine le_of_eq (setIntegral_congr_fun (cellSet_meas hD.cont _ _) fun x hx => ?_)
    exact (indicator_of_mem (hr hx) f).symm
  · exact cellInt_nonneg hD.cont h0' _ _

/-- The number of levels is of smaller order than the square root of T. -/
theorem depth_small (hT : 0 < T) (h : (2:ℝ)^J ≤ T^3) : (J:ℝ) ≤ 20*√(√T) := by
  have hs : √(√T)^4 = T := by
    rw [show √(√T)^4 = (√(√T)^2)^2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hT.le]
  have h1 : (1+(1/20:ℝ)*J)^12 ≤ (√(√T))^12 := by
    have h2 : 1+(J:ℝ)*(1/20) ≤ (1+1/20:ℝ)^J := one_add_mul_le_pow (by norm_num) J
    calc (1+(1/20:ℝ)*J)^12 ≤ ((1+1/20:ℝ)^J)^12 := by gcongr; linarith
      _ = ((1+1/20:ℝ)^12)^J := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ 2^J := by gcongr; norm_num
      _ ≤ T^3 := h
      _ = (√(√T))^12 := by rw [show (√(√T))^12 = ((√(√T))^4)^3 by ring, hs]
  have := le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg _) h1
  linarith

/-- `share_le` with a small factor A at the loss. Then the moments get the factor 1/A³. -/
theorem share_small {A l K : ℝ} (hT : 0 < T) (hA : 0 < A) (hA1 : A ≤ 1) (hK : 0 ≤ K) (hl : 0 ≤ l)
    (h0 : 0 ≤ cellMin f (d+p) q) (hf : ¬ (0 < cellMin f (d+p) q ∧ l ≤ cellMin f (d+p) q)) :
    T/√((2:ℝ)^p)*K ≤ T/√((2:ℝ)^p)*(1/A^3*share f d p q K) + A*T*(phi (level' f d p q)*l) := by
  have h1 := mul_le_mul_of_nonneg_left
    (share_le (K := K/A) hT (div_nonneg hK hA.le) hl h0 hf) hA.le
  have h2 : A*share f d p q (K/A) ≤ 1/A^3*share f d p q K := by
    unfold share
    split_ifs
    · refine le_of_eq ?_; field_simp
    · rw [mul_div_cancel₀ _ hA.ne']
      exact le_mul_of_one_le_left hK ((one_le_div (by positivity)).mpr (pow_le_one₀ hA.le hA1))
  have h3 : 0 ≤ T/√((2:ℝ)^p) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  have h5 : A*(T/√((2:ℝ)^p)*(K/A)) = T/√((2:ℝ)^p)*K := by field_simp
  rw [h5] at h1
  linarith

/-- The mean of `share` is bounded by `rate`. -/
theorem share_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : Ω → ℝ} {M : ℝ}
    (h1 : Integrable K μ ∧ (∫ w, K w ∂μ) ≤ M)
    (h4 : Integrable (fun w => K w ^ 4) μ ∧ (∫ w, K w ^ 4 ∂μ) ≤ M) :
    Integrable (fun w => share f d p q (K w)) μ ∧
      (∫ w, share f d p q (K w) ∂μ) ≤ M*rate f d p q := by
  unfold share rate
  by_cases h : Hard f d p q
  · simp only [ite_eq_left h]
    refine ⟨h4.1.div_const _, ?_⟩
    rw [integral_div, mul_one_div]
    exact div_le_div_of_nonneg_right h4.2 (by positivity)
  · simp only [ite_eq_right h, mul_one]
    exact h1

theorem share_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ share f d p q K := by
  unfold share; split_ifs <;> positivity

end OracleCount.SharpCount
