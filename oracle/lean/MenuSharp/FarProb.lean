module

public import MenuSharp.FarEvent
import Mathlib.Tactic

/-! # The probability of the far event

`far_prob`: the bound of `far_inner`, averaged over the noise. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The sum of i^(-3/2). -/
theorem tail_sum (J₁ n : ℕ) (hJ : 1 ≤ J₁) :
    ∑ i ∈ Finset.Icc J₁ n, 1/((i:ℝ)*√i) ≤ 4/√J₁ := by
  have hJ0 : (0:ℝ) < J₁ := by exact_mod_cast hJ
  have hJ1 : (1:ℝ) ≤ J₁ := by exact_mod_cast hJ
  rcases Nat.lt_or_ge n J₁ with h1 | h1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  suffices h : ∑ i ∈ Finset.Icc J₁ n, 1/((i:ℝ)*√i) ≤ 4/√J₁ - 2/√(n:ℝ) by
    have h2 : 0 ≤ 2/√(n:ℝ) := by positivity
    linarith
  induction n, h1 using Nat.le_induction with
  | base =>
    have h2 : 1/((J₁:ℝ)*√J₁) ≤ 1/√J₁ := by
      gcongr; nlinarith [Real.sqrt_pos.2 hJ0]
    have h3 : 4/√(J₁:ℝ) - 2/√J₁ = 2*(1/√J₁) := by ring
    have h4 : 0 ≤ 1/√(J₁:ℝ) := by positivity
    rw [Finset.Icc_self, Finset.sum_singleton, h3]; linarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hA : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs := Real.sqrt_pos.2 hA
    have e1 : √(n:ℝ)^2 = n := Real.sq_sqrt hA.le
    have hB : (0:ℝ) < (n+1:ℕ) := by positivity
    have ht := Real.sqrt_pos.2 hB
    have e2 : √((n+1:ℕ):ℝ)^2 = n+1 := by rw [Real.sq_sqrt hB.le]; push_cast; ring
    have hst : √(n:ℝ) ≤ √((n+1:ℕ):ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have e3 : ((n+1:ℕ):ℝ) = √((n+1:ℕ):ℝ)^2 := by rw [e2]; push_cast; ring
    have key : 1/(((n+1:ℕ):ℝ)*√((n+1:ℕ):ℝ)) ≤ 2/√(n:ℝ) - 2/√((n+1:ℕ):ℝ) := by
      conv_lhs => rw [show ((n+1:ℕ):ℝ)*√((n+1:ℕ):ℝ) = √((n+1:ℕ):ℝ)^2*√((n+1:ℕ):ℝ) by rw [← e3]]
      generalize √((n+1:ℕ):ℝ) = r at *
      generalize √(n:ℝ) = q at *
      have h5 : r^2 = q^2+1 := by linarith
      rw [div_sub_div _ _ hs.ne' ht.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : (r-q)*(r+q) = 1 := by nlinarith
      have h7 : 0 ≤ r-q := by linarith
      have h8 : q ≤ 2*r^2*(r-q) := by
        have : q*((r-q)*(r+q)) ≤ 2*r^2*(r-q) := by
          have : q*(r+q) ≤ 2*r^2 := by nlinarith
          nlinarith
        rw [h6] at this; linarith
      nlinarith
    linarith

/-- The noise is seldom large at a far place. -/
theorem bad_prob : ∃ C : ℝ, 0 < C ∧ ∀ h e J₁ n : ℕ, 0 < h → 1 ≤ J₁ →
    ∫⁻ f, {ν | BadNoise h e J₁ n ν}.indicator 1 (noise h f) ∂gaussLaw ≤
      ENNReal.ofReal (C/√J₁) := by
  obtain ⟨C, hC, H⟩ := noise_sup
  refine ⟨8*C, by positivity, fun h e J₁ n hh hJ => ?_⟩
  let E (i c : ℕ) : Set (ℕ → ℝ) := {f | ∃ x ∈ Finset.range h, (i:ℝ)^(3/8:ℝ) < noise h f (h*c+x)}
  have one (i c : ℕ) (hi : 1 ≤ i) : gaussLaw (E i c) ≤ ENNReal.ofReal (C*(1/((i:ℝ)*√i))) := by
    obtain ⟨D, -, D2, D3, D4, D5⟩ := H h hh c
    have hi0 : (0:ℝ) < i := by exact_mod_cast hi
    have h1 : ((i:ℝ)^(3/8:ℝ))^4 = i*√i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hi0.le, Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one (i:ℝ)]
      rw [← Real.rpow_add hi0]; norm_num
    have hp : 0 < (i:ℝ)*√i := by positivity
    have h2 : E i c ⊆ {f | (i:ℝ)*√i ≤ D f} := by
      rintro f ⟨x, hx, h3⟩
      have h4 : ((i:ℝ)^(3/8:ℝ))^4 ≤ (noise h f (h*c+x))^4 := by
        have : 0 ≤ (i:ℝ)^(3/8:ℝ) := by positivity
        gcongr
      rw [h1] at h4
      exact h4.trans (D5 f x (Finset.mem_range.1 hx))
    refine (measure_mono h2).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := mul_meas_ge_le_integral_of_nonneg (ae_of_all gaussLaw D4) D2 ((i:ℝ)*√i)
    rw [mul_one_div, le_div_iff₀ hp, mul_comm]
    exact h5.trans D3
  have hmeas : MeasurableSet {f | BadNoise h e J₁ n (noise h f)} :=
    noise_measurable h (bad_measurable h e J₁ n)
  have e1 : ∫⁻ f, {ν | BadNoise h e J₁ n ν}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (noise h f) ∂gaussLaw =
      gaussLaw {f | BadNoise h e J₁ n (noise h f)} := by
    rw [← lintegral_indicator_one hmeas]; rfl
  have h1 : {f | BadNoise h e J₁ n (noise h f)} ⊆
      ⋃ i ∈ Finset.Icc J₁ n, (E i (e-i) ∪ E i (e+i)) := by
    rintro f ⟨i, hi, x, hx, h2⟩
    simp only [mem_iUnion]
    refine ⟨i, hi, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl ⟨x, hx, h2⟩
    · exact Or.inr ⟨x, hx, h2⟩
  rw [e1]
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ i ∈ Finset.Icc J₁ n, gaussLaw (E i (e-i) ∪ E i (e+i)) ≤
      ENNReal.ofReal (2*C*(1/((i:ℝ)*√i))) := by
    intro i hi
    have hi1 : 1 ≤ i := hJ.trans (Finset.mem_Icc.1 hi).1
    refine (measure_union_le _ _).trans ((add_le_add (one i _ hi1) (one i _ hi1)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2*C*∑ i ∈ Finset.Icc J₁ n, 1/((i:ℝ)*√i) ≤ 2*C*(4/√J₁) := by
        gcongr; exact tail_sum J₁ n hJ
    _ = _ := by ring

/-- The fourth moment of the height at the start. -/
theorem rise_moment : ∃ C : ℝ, 0 < C ∧ ∀ (h t : ℕ) (w : ℝ), 0 < h → 1 ≤ w →
    ∫⁻ f, ∫⁻ u, ENNReal.ofReal ((w+(|u 0|+|noise h f t|))^4) ∂gaussLaw ∂gaussLaw ≤
      ENNReal.ofReal (C*w^4) := by
  obtain ⟨C, hC, H⟩ := noise_sup
  have hf := SharpCount.Mesh.fourth_nonneg
  refine ⟨27*(1+SharpCount.Mesh.fourth+C), by positivity, fun h t w hh hw => ?_⟩
  obtain ⟨D, D1, D2, D3, D4, D5⟩ := H h hh (t/h)
  have hD (f : ℕ → ℝ) : noise h f t^4 ≤ D f := by
    have := D5 f (t%h) (Nat.mod_lt _ hh)
    rwa [Nat.div_add_mod] at this
  have i4 : Integrable (fun u : ℕ → ℝ => u 0^4) gaussLaw := step_pow_int 0 4
  have pt (f u : ℕ → ℝ) : (w+(|u 0|+|noise h f t|))^4 ≤ 27*w^4*((1+D f) + u 0^4) := by
    have h1 := hD f
    have a1 : |u 0|^4 = u 0^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have a2 : |noise h f t|^4 = noise h f t^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [← a1]; rw [← a2] at h1
    generalize |u 0| = p at *
    generalize |noise h f t| = q at *
    have k1 : (w+(p+q))^2 ≤ 3*(w^2+p^2+q^2) := by
      nlinarith [sq_nonneg (w-p), sq_nonneg (w-q), sq_nonneg (p-q)]
    have k2 : ((w+(p+q))^2)^2 ≤ (3*(w^2+p^2+q^2))^2 := by gcongr
    have k3 : (w^2+p^2+q^2)^2 ≤ 3*(w^4+p^4+q^4) := by
      nlinarith [sq_nonneg (w^2-p^2), sq_nonneg (w^2-q^2), sq_nonneg (p^2-q^2)]
    have k4 : 1 ≤ w^4 := one_le_pow₀ hw
    have k5 : 0 ≤ p^4 := by positivity
    have k6 : 0 ≤ D f := D4 f
    nlinarith [mul_nonneg (sub_nonneg.2 k4) k5, mul_nonneg (sub_nonneg.2 k4) k6]
  have e4 : ∫ u : ℕ → ℝ, u 0^4 ∂gaussLaw = SharpCount.Mesh.fourth := step_four 0
  have in1 (f : ℕ → ℝ) : ∫⁻ u, ENNReal.ofReal ((w+(|u 0|+|noise h f t|))^4) ∂gaussLaw ≤
      ENNReal.ofReal (27*w^4*((1+D f) + SharpCount.Mesh.fourth)) := by
    refine (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (pt f u)).trans ?_
    have hD0 := D4 f
    have i5 : Integrable (fun u : ℕ → ℝ => 27*w^4*((1+D f) + u 0^4)) gaussLaw :=
      ((integrable_const _).add i4).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal i5 (ae_of_all _ fun u => by
      simp only [Pi.zero_apply]; positivity), integral_const_mul,
      integral_add (integrable_const _) i4, e4]
    simp
  refine (lintegral_mono in1).trans ?_
  have i7 : Integrable (fun f => 1 + D f) gaussLaw := (integrable_const _).add D2
  have i6 : Integrable (fun f => 27*w^4*((1+D f) + SharpCount.Mesh.fourth)) gaussLaw :=
    (((integrable_const _).add D2).add (integrable_const _)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal i6 (ae_of_all _ fun f => by
    have := D4 f
    simp only [Pi.zero_apply]; positivity), integral_const_mul,
    integral_add i7 (integrable_const _),
    integral_add (integrable_const _) D2]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have : 0 ≤ w^4 := by positivity
  nlinarith

theorem rise_meas (h t : ℕ) (w : ℝ) : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) =>
    ENNReal.ofReal ((w+(|q.2 0|+|noise h q.1 t|))^4) := by
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => |q.2 0| :=
    continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)
  have h0 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => noise h q.1 t := by
    have h3 : Measurable fun f : ℕ → ℝ => noise h f t :=
      (measurable_pi_apply t).comp (noise_measurable h)
    exact h3.comp measurable_fst
  have h2 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => |noise h q.1 t| :=
    continuous_abs.measurable.comp h0
  exact (((h1.add h2).const_add _).pow_const 4).ennreal_ofReal

/-- The bound of `far_inner` as a sum of two means. -/
theorem split_mean (t : ℕ) (w A P : ℝ) (ν : ℕ → ℝ) (Q : ℝ≥0∞) :
    ∫⁻ u, (ENNReal.ofReal (A*(w+(|u 0|+|ν t|))^4*P) + Q) ∂gaussLaw =
      ENNReal.ofReal (A*P) * ∫⁻ u, ENNReal.ofReal ((w+(|u 0|+|ν t|))^4) ∂gaussLaw + Q := by
  have m1 : Measurable fun u : ℕ → ℝ => ENNReal.ofReal ((w+(|u 0|+|ν t|))^4) := by
    have h1 : Measurable fun u : ℕ → ℝ => |u 0| := continuous_abs.measurable.comp (measurable_pi_apply 0)
    exact (((h1.add_const _).const_add _).pow_const 4).ennreal_ofReal
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    ← lintegral_const_mul _ m1]
  congr 1
  refine lintegral_congr fun u => ?_
  rw [mul_comm (ENNReal.ofReal (A*P)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem ind_meas (h e J₁ n : ℕ) : Measurable fun f =>
    {ν | BadNoise h e J₁ n ν}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (noise h f) :=
  (measurable_one.indicator (bad_measurable h e J₁ n)).comp (noise_measurable h)

theorem group_meas (h : ℕ) : Measurable (groupSum h) := measurable_pi_iff.2 fun c => by
  unfold groupSum; fun_prop

theorem far_fresh (y₀ a c μ : ℝ) {h : ℕ} (hh : 0 < h) (L J₁ n e t : ℕ) :
    gaussLaw {f | FarEv y₀ a c μ h L J₁ n e t (groupSum h f) (noise h f)} =
      ∫⁻ f, ∫⁻ g, {g | FarEv y₀ a c μ h L J₁ n e t g (noise h f)}.indicator 1 g ∂gaussLaw ∂gaussLaw := by
  have mE := farEv_measurable y₀ a c μ h L J₁ n e t
  have mE' : MeasurableSet {f | FarEv y₀ a c μ h L J₁ n e t (groupSum h f) (noise h f)} :=
    ((group_meas h).prodMk (noise_measurable h)) mE
  have mF : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) =>
      {g | FarEv y₀ a c μ h L J₁ n e t g q.2}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) q.1 :=
    measurable_one.indicator mE
  rw [← lintegral_indicator_one mE']
  exact noise_fresh hh (F := fun g ν =>
    {g | FarEv y₀ a c μ h L J₁ n e t g ν}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g) mF

theorem far_num {J₁ : ℕ} (hJ : 1 ≤ J₁) {w S E : ℝ} (hw1 : 1 ≤ w) (hE : 0 ≤ E)
    (hS : S = (J₁:ℝ)^(-(1/8):ℝ) + E) : (J₁:ℝ)^(1/4:ℝ)*(1/√J₁) ≤ w^4*S := by
  have hJ0 : (0:ℝ) < J₁ := by exact_mod_cast hJ
  have j0 : 0 < (J₁:ℝ)^(-(1/8):ℝ) := Real.rpow_pos_of_pos hJ0 _
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h2 : (J₁:ℝ)^(1/4:ℝ)*(1/√J₁) = (J₁:ℝ)^(-(1/4):ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div (_ ^ _), ← Real.rpow_neg hJ0.le, ← Real.rpow_add hJ0]; norm_num
  have h3 : (J₁:ℝ)^(-(1/4):ℝ) ≤ (J₁:ℝ)^(-(1/8):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ) (by norm_num)
  have h4 : 1 ≤ w^4 := one_le_pow₀ hw1
  have h5 : 1*S ≤ w^4*S := by gcongr
  rw [h2]; linarith

/-- **The far event is rare**: its probability is at most 1/L times a small number. -/
theorem far_prob : ∃ K : ℝ, 0 < K ∧ ∀ (y₀ a c μ : ℝ) (h L J₁ n e t : ℕ), 0 < h → 0 ≤ y₀ →
    0 ≤ a → 0 ≤ c → 1 ≤ J₁ → 1 ≤ L → 4*n ≤ L → L ≤ e → |μ| * √L ≤ 1 →
    gaussLaw {f | FarEv y₀ a c μ h L J₁ n e t (groupSum h f) (noise h f)} ≤
      ENNReal.ofReal (K/L*(1+a+y₀)^4 * ((J₁:ℝ)^(-(1/8):ℝ) + c*√n)) := by
  obtain ⟨K, hK, H⟩ := far_inner
  obtain ⟨C₁, hC₁, B⟩ := bad_prob
  obtain ⟨C₂, hC₂, M⟩ := rise_moment
  refine ⟨K*C₂+K*C₁, by positivity, fun y₀ a c μ h L J₁ n e t hh hy₀ ha hc hJ hL hn hLe hμ => ?_⟩
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hJ0 : (0:ℝ) < J₁ := by exact_mod_cast hJ
  rw [far_fresh y₀ a c μ hh]
  set S := (J₁:ℝ)^(-(1/8):ℝ) + c*√n with hS
  have hcn : 0 ≤ c*√n := by positivity
  have hS0 : 0 ≤ S := by positivity
  set w := 1+a+y₀ with hw
  have hw1 : 1 ≤ w := by linarith
  have in1 (f : ℕ → ℝ) : ∫⁻ g, {g | FarEv y₀ a c μ h L J₁ n e t g (noise h f)}.indicator
      (1 : (ℕ → ℝ) → ℝ≥0∞) g ∂gaussLaw ≤ ENNReal.ofReal (K/L*S) *
        ∫⁻ u, ENNReal.ofReal ((w+(|u 0|+|noise h f t|))^4) ∂gaussLaw +
        ENNReal.ofReal (K/L*(J₁:ℝ)^(1/4:ℝ)) * {ν | BadNoise h e J₁ n ν}.indicator 1 (noise h f) := by
    refine (H y₀ a c μ h L J₁ n e t (noise h f) hy₀ ha hc hJ hL hn hLe hμ).trans (le_of_eq ?_)
    rw [← split_mean t w (K/L) S]
    refine lintegral_congr fun u => ?_
    rw [show 1+a+(y₀+(|u 0|+|noise h f t|)) = w+(|u 0|+|noise h f t|) by rw [hw]; ring]
  refine (lintegral_mono in1).trans ?_
  have m2 : Measurable fun f => ∫⁻ u, ENNReal.ofReal ((w+(|u 0|+|noise h f t|))^4) ∂gaussLaw :=
    (rise_meas h t w).lintegral_prod_right'
  rw [lintegral_add_left (m2.const_mul _), lintegral_const_mul _ m2,
    lintegral_const_mul _ (ind_meas h e J₁ n)]
  refine (add_le_add (mul_le_mul' le_rfl (M h t w hh hw1))
    (mul_le_mul' le_rfl (B h e J₁ n hh hJ))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 := mul_le_mul_of_nonneg_left (far_num hJ hw1 hcn hS) (by positivity : 0 ≤ K*C₁/L)
  calc _ = K*C₂/L*w^4*S + K*C₁/L*((J₁:ℝ)^(1/4:ℝ)*(1/√J₁)) := by ring
    _ ≤ K*C₂/L*w^4*S + K*C₁/L*(w^4*S) := by linarith
    _ = _ := by ring

end OracleCount.MenuSharp
