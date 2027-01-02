module
public import AllowedBins.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # A constant price per bin gives the rate n^(-2/3)

The allowed sets of bins may depend on the sample. They need width at least a log n / n and a
bounded log variation per unit of cost, and one of them must be a good approximation. -/
open Set MeasureTheory Real Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ}

/-- **Allowed bins** for one sample of size n, with a cost for each set of bins. Every member is a
partition of [0,1) into bins of width at least a log n / n, and the number of bins plus the log
variation is at most β times the cost. -/
def Allowed (a β : ℝ) (n : ℕ) (cost : Bins → ℝ) (A : Set Bins) : Prop :=
  ∀ B ∈ A, FreePartition B ∧ (∀ e ∈ B, a*log n/n ≤ e.2-e.1) ∧ B.card + variation B ≤ β*cost B

/-- **Some member approximates well**: cost at most b n^(1/3) and all widths at most b n^(-1/3). -/
def Approximates (b : ℝ) (n : ℕ) (cost : Bins → ℝ) (A : Set Bins) : Prop :=
  ∃ P ∈ A, cost P ≤ b*(n:ℝ)^(1/3:ℝ) ∧ ∀ e ∈ P, e.2-e.1 ≤ b/(n:ℝ)^(1/3:ℝ)

/-- **A nearly best member**: score minus price times cost is within 1 of the supremum. -/
def NearBest (s : Score) (price : ℝ) (cost : Bins → ℝ) (X : Fin n → ℝ) (A : Set Bins) (B : Bins) :
    Prop :=
  B ∈ A ∧ ∀ P ∈ A, s.value X P - price*cost P ≤ s.value X B - price*cost B + 1

/-- What the score asks of the density: f ≤ M, and for likelihood also f ≥ m > 0. -/
def Suits (s : Score) (m M : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) ∧ (s = .likelihood → ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)

theorem scale_facts (a : ℝ) : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 1 ≤ log n ∧
    1 ≤ (n:ℝ)^(1/3:ℝ) ∧ log n ≤ 3*(n:ℝ)^(1/3:ℝ) ∧ ((n:ℝ)^(1/3:ℝ))^3 = n ∧
    a*log n/n ≤ 1/(n:ℝ)^(1/3:ℝ) := by
  have h1 : Tendsto (fun n : ℕ => a*(log n/(n:ℝ)^(2/3:ℝ))) atTop (𝓝 0) := by
    have := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul a
    simpa using this
  filter_upwards [eventually_ge_atTop 3, h1.eventually_le_const zero_lt_one] with n hn h2
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hT1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hT3 : ((n:ℝ)^(1/3:ℝ))^3 = n := by rw [← rpow_mul_natCast hn'.le]; norm_num
  have h23 : (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ) = n := by rw [← rpow_add hn']; norm_num
  refine ⟨hn, ?_, hT1, ?_, hT3, ?_⟩
  · rw [le_log_iff_exp_le hn']
    exact exp_one_lt_three.le.trans (by exact_mod_cast hn)
  · have h3 := log_le_sub_one_of_pos (zero_lt_one.trans_le hT1)
    rw [log_rpow hn'] at h3
    linarith
  · rw [div_le_div_iff₀ hn' (by positivity), one_mul]
    have h4 : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
    rw [← mul_div_assoc, div_le_one h4] at h2
    calc _ ≤ (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = n := h23

/-- **One bound for all rules.** Above a price that depends only on a, β, M and m there are random
variables U_n with mean at most C n^(1/3), and U_n bounds n times the loss plus the number of bins
of every nearly best member of every family of allowed bins. The family, its cost and the choice may
depend on the sample in any way. -/
theorem uniform_bound (s : Score) {a β m M : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ b : ℝ, 0 < b →
      ∀ f : ℝ → ℝ, H1Density f → Suits s m M f →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ,
        Integrable U (sampleLaw f n) ∧ ∫ X, U X ∂sampleLaw f n ≤ C*(n:ℝ)^(1/3:ℝ) ∧
        ∀ᵐ X ∂sampleLaw f n, ∀ (cost : Bins → ℝ) (A : Set Bins) (B : Bins),
          Allowed a β n cost A → Approximates b n cost A → NearBest s price cost X A B →
          n*histLoss f X B + B.card ≤ U X := by
  obtain ⟨K, hK, hnoise⟩ := sample_noise ha hM
  -- the constants of the score
  obtain ⟨K₁, K₂, hK₁, hK₂, hfair⟩ : ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 < K₂ ∧
      ∀ f : ℝ → ℝ, H1Density f → Suits s m M f → ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ,
        (∀ i, X i ∈ Ico (0:ℝ) 1) → ∃ sc : Bins → ℝ,
          Fair (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) X K₁ K₂ (M+heightError a M) sc ∧
          ∀ B, FreePartition B → s.value X B = n*sc B := by
    cases s with
    | squares => exact ⟨3, 1, by norm_num, by norm_num, fun f hf _ n hn X _ =>
        ⟨_, fair_squares hf hn X _, fun B hB => value_squares hB X⟩⟩
    | likelihood =>
      refine ⟨4/m, 2*(M+heightError a M), by positivity, ?_, fun f hf hs n hn X hX =>
        ⟨_, fair_likelihood hf hm (hs.2 rfl) hn X _, fun B hB => value_likelihood hB hn hX⟩⟩
      unfold heightError; positivity
  refine ⟨(2*K*β*(1+K₁*K₂)+1)/(2*K₂), by positivity, fun price hp b hb f hf hs => ?_⟩
  have hp0 : 0 ≤ price := le_trans (by positivity) hp
  rw [ge_iff_le, div_le_iff₀ (by positivity)] at hp
  have := hf.prob
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  set E := slopeEnergy g with hE
  have hE0 : 0 ≤ E := slopeEnergy_nonneg g
  have hfM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M := fun x hx => by rw [ext_eq hx]; exact hs.1 x hx
  set C₁ := 8*E+8*K+2*K₂*(K₁*(8*K+K*β*b+(4+b^2)*E)+price*b+1) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₂ := 2*M^2+3/a with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨(1+β)*C₁+C₂, ?_⟩
  filter_upwards [hnoise (ext f) g hf.dens hfM, scale_facts a] with n ⟨F, hF, hFp, hcalm⟩
    ⟨hn3, hL, hT, hLT, hT3, hsτ⟩
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  rw [hf.law_ext] at hFp
  refine ⟨fun X => (1+β)*C₁*T + F.indicator (fun _ => C₂*(n:ℝ)^2) X,
    (integrable_const _).add ((integrable_const _).indicator hF), ?_, ?_⟩
  · rw [integral_add (integrable_const _) ((integrable_const _).indicator hF), integral_const,
      probReal_univ, one_smul, integral_indicator_const _ hF, smul_eq_mul]
    have h1 : (sampleLaw f n).real F*(C₂*(n:ℝ)^2) ≤ C₂ := by
      refine (mul_le_mul_of_nonneg_right hFp (by positivity)).trans_eq ?_
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hT hC₂0
    linarith
  · filter_upwards [sample_unit hf n] with X hX cost A B hA hP hB
    obtain ⟨hB1, hB2, hB3⟩ := hA B hB.1
    have hs0 : 0 < a*log n/n := by positivity
    rw [histLoss_ise hf hB1]
    by_cases hXF : X ∈ F
    · rw [indicator_of_mem hXF]
      obtain ⟨h1, h2⟩ := crude hf.dens hfM hB1 hs0 hB2 X
      have h3 : 1/(a*log n/n) ≤ 1/a*n := by
        rw [one_div_div, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left hn'.le ha (le_mul_of_one_le_right ha.le hL)
      have h4 : 2/(a*log n/n) = 2*(1/(a*log n/n)) := by ring
      rw [h4] at h1
      have h5 : ise (ext f) X B ≤ 2*M^2+2*(1/a*n) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hn'.le
      have h7 : (n:ℝ)*(2*M^2+2*(1/a*n)) + 1/a*n ≤ C₂*(n:ℝ)^2 := by
        have k1 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
        have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2*M^2 by positivity)
        have k3 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 1/a by positivity)
        have k4 : C₂*(n:ℝ)^2 = 2*M^2*(n:ℝ)^2+3*(1/a*(n:ℝ)^2) := by rw [hC₂]; ring
        rw [k4]; linarith
      have h8 : 0 ≤ (1+β)*C₁*T := by positivity
      linarith
    · rw [indicator_of_notMem hXF, add_zero]
      obtain ⟨P, hPA, hP1, hP2⟩ := hP
      obtain ⟨hP3, hP4, hP5⟩ := hA P hPA
      obtain ⟨sc, hfa, hval⟩ := hfair f hf hs n hn X hX
      have hcB : 0 ≤ cost B := by
        have := variation_nonneg B
        have h1 : 0 ≤ β*cost B := le_trans (by positivity) hB3
        exact (mul_nonneg_iff_of_pos_left hβ).1 h1
      have hbest := hB.2 P hPA
      rw [hval P hP3, hval B hB1] at hbest
      have h1 := select (τ := 1/T) (h₀ := b/T) hf.dens hfM hn hK.le (hcalm X hXF) hK₁ hK₂.le hfa
        (by positivity) hsτ hB1 hB2 hB3 hP3 hP4 hP5 hP2 hbest (by
          have := mul_le_mul_of_nonneg_right hp hcB
          linarith)
      have e1 : n*(1/T)^2 = T := by rw [← hT3]; field_simp
      have e2 : n*(b/T)^2 = b^2*T := by rw [← hT3]; field_simp
      have e3 : 1/(1/T) = T := one_div_one_div T
      rw [e1, e2, e3, ← hE] at h1
      have h2 : n*ise (ext f) X B + cost B ≤ C₁*T := by
        refine h1.trans ?_
        have k1 : 2*K*(T+log n) ≤ 8*K*T := by nlinarith
        have k2 : K*β*cost P ≤ K*β*b*T := by
          rw [mul_assoc (K*β)]; exact mul_le_mul_of_nonneg_left hP1 (by positivity)
        have k3 : price*cost P ≤ price*b*T := by
          rw [mul_assoc price]; exact mul_le_mul_of_nonneg_left hP1 hp0
        have k4 : K₁*(2*K*(T+log n)+K*β*cost P+(4*T+b^2*T)*E) + price*cost P + 1 ≤
            (K₁*(8*K+K*β*b+(4+b^2)*E)+price*b+1)*T := by
          have := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hK₁
          linarith
        have k5 := mul_le_mul_of_nonneg_left k4 (show 0 ≤ 2*K₂ by positivity)
        rw [hC₁]
        linarith
      have h3 : 0 ≤ ise (ext f) X B := by
        rw [← histLoss_ise hf hB1]; exact histLoss_nonneg f X B
      have h4 : (B.card:ℝ) ≤ β*cost B := by linarith [variation_nonneg B]
      have h5 : cost B ≤ C₁*T := by linarith [mul_nonneg hn'.le h3]
      have h6 := mul_le_mul_of_nonneg_left h5 hβ.le
      linarith

/-- **A high enough price per bin gives the rate**, for least squares and for likelihood. The price
depends only on a, β, m and M. For every sample let `menu X` be a set of allowed bins, all of width
at least a log n / n and with D + V at most β times the cost, one of which has cost at most
b n^(1/3) and widths at most b n^(-1/3). Then every rule that picks a member within 1 of the best
score minus price has mean loss at most C n^(-2/3) and at most C n^(1/3) bins on average. C does not
depend on the menus, the costs or the rule. -/
theorem price_rate (s : Score) {a β m M : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ b : ℝ, 0 < b →
      ∀ f : ℝ → ℝ, H1Density f → Suits s m M f →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ (cost : (Fin n → ℝ) → Bins → ℝ) (menu : (Fin n → ℝ) → Set Bins) (fit : (Fin n → ℝ) → Bins),
          (∀ X, Allowed a β n (cost X) (menu X)) → (∀ X, Approximates b n (cost X) (menu X)) →
          (∀ X, NearBest s price (cost X) X (menu X) (fit X)) →
          AEStronglyMeasurable (fun X => histLoss f X (fit X)) (sampleLaw f n) →
          AEStronglyMeasurable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) →
          Integrable (fun X => histLoss f X (fit X)) (sampleLaw f n) ∧
          ∫ X, histLoss f X (fit X) ∂sampleLaw f n ≤ C*(n:ℝ)^(-(2/3):ℝ) ∧
          Integrable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) ∧
          ∫ X, ((fit X).card : ℝ) ∂sampleLaw f n ≤ C*(n:ℝ)^(1/3:ℝ) := by
  obtain ⟨p, hp, h⟩ := uniform_bound s ha hβ hm hM
  refine ⟨p, hp, fun price hpr b hb f hf hs => ?_⟩
  obtain ⟨C, hC⟩ := h price hpr b hb f hf hs
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gt_atTop 0] with n ⟨U, hU, hUm, hUb⟩ hn cost menu fit h1 h2 h3 m1 m2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb1 : ∀ᵐ X ∂sampleLaw f n, histLoss f X (fit X) ≤ U X/n := by
    filter_upwards [hUb] with X hX
    have := hX (cost X) (menu X) (fit X) (h1 X) (h2 X) (h3 X)
    rw [le_div_iff₀' hn']
    linarith [Nat.cast_nonneg (α := ℝ) (fit X).card]
  have hb2 : ∀ᵐ X ∂sampleLaw f n, ((fit X).card : ℝ) ≤ U X := by
    filter_upwards [hUb] with X hX
    have := hX (cost X) (menu X) (fit X) (h1 X) (h2 X) (h3 X)
    linarith [mul_nonneg hn'.le (histLoss_nonneg f X (fit X))]
  have i1 : Integrable (fun X => histLoss f X (fit X)) (sampleLaw f n) :=
    (hU.div_const _).mono' m1 (hb1.mono fun X hX => by
      rwa [Real.norm_of_nonneg (histLoss_nonneg f X _)])
  have i2 : Integrable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) :=
    hU.mono' m2 (hb2.mono fun X hX => by rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)])
  refine ⟨i1, ?_, i2, (integral_mono_ae i2 hU hb2).trans hUm⟩
  refine (integral_mono_ae i1 (hU.div_const _) hb1).trans ?_
  rw [integral_div, div_le_iff₀ hn', mul_assoc, ← rpow_add_one hn'.ne']
  norm_num at hUm ⊢
  exact hUm

end OracleCount.AllowedBins
