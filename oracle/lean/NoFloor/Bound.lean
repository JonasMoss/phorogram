import NoFloor.Law
import NoFloor.Scales
import AllowedBins.SparseMain
import Mathlib.Tactic

/-! One random bound for the fits of all rules that pick a nearly best tree by likelihood, with no
least width at all. -/
open Set MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.NoFloor
open AllowedBins CutTree GeneralPilot SharpRisk Penalised

variable {F : Finset ℝ} {S : ℝ × ℝ → Set ℝ} {n : ℕ} {X : Fin n → ℝ} {η price : ℝ} {f : ℝ → ℝ}

/-- The likelihood score is a sum over the bins. -/
theorem value_term {B : Bins} (hB : FreePartition B) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    Score.value .likelihood X B - price*B.card = ∑ e ∈ B, (term X e-price) := by
  rw [value_likelihood hB hn hX, logScore, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold term
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **A family of trees** that is closed under pruning, uses offered cuts, and has a member with
all widths between η n^(-1/3) and n^(-1/3). -/
structure Family (S : ℝ × ℝ → Set ℝ) (η : ℝ) (n : ℕ) (A : Set CutTree) : Prop where
  uses : ∀ t ∈ A, t.Uses S 0 1
  closed : ∀ t ∈ A, ∀ s, Prunes s t → s ∈ A
  even : ∃ t ∈ A, ∀ e ∈ t.bins 0 1, η*(1/(n:ℝ)^(1/3:ℝ)) ≤ e.2-e.1 ∧ e.2-e.1 ≤ 1/(n:ℝ)^(1/3:ℝ)

/-- Within one of the best value of the likelihood score minus the price per bin. -/
def Best (price : ℝ) (X : Fin n → ℝ) (A : Set CutTree) (t : CutTree) : Prop :=
  t ∈ A ∧ ∀ s ∈ A, Score.value .likelihood X (s.bins 0 1) - price*(s.bins 0 1).card ≤
    Score.value .likelihood X (t.bins 0 1) - price*(t.bins 0 1).card + 1

theorem Best.stable {A : Set CutTree} {t : CutTree} (h : Best price X A t) (hA : Family S η n A)
    (hη : 0 < η) (ht : t.Balanced η) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    Stable price X t 0 1 := by
  intro s hs
  have h1 := h.2 s (hA.closed t h.1 s hs)
  rwa [value_term (bins_free hη (hs.balanced ht)) hn hX, value_term (bins_free hη ht) hn hX] at h1

/-- The loss and the number of bins are at most a multiple of 1/width of the narrowest bin. -/
theorem crude_loss {M y : ℝ} {B : Bins} (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hB : FreePartition B) (hne : B.Nonempty) (hn : 0 < n)
    (hy : ∀ e ∈ B, 1/(e.2-e.1) ≤ y) (X : Fin n → ℝ) :
    n*histLoss f X B + B.card ≤ n*(2*M^2+3)*y := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ y := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨a, b, c⟩ := hB.proper e he
    exact ((one_le_div (sub_pos.2 b)).2 (by linarith)).trans (hy e he)
  have hy0 : 0 < y := by linarith
  have hw : ∀ e ∈ B, 1/y ≤ e.2-e.1 := fun e he => by
    have hp := sub_pos.2 (hB.proper e he).2.1
    rw [one_div_le hy0 hp]; exact hy e he
  obtain ⟨h2, h3⟩ := crude hf.dens (fun x hx => by rw [ext_eq hx]; exact hM x hx) hB
    (one_div_pos.2 hy0) hw X
  rw [histLoss_ise hf hB]
  rw [div_div_eq_mul_div, div_one] at h2
  rw [one_div_one_div] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hn1)
  have h5 : 2*M^2*1 ≤ 2*M^2*y := by gcongr
  have h6 := mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hn1)
  have h7 := mul_le_mul_of_nonneg_right hn1 hy0.le
  nlinarith

/-- An exponent A for which the weight of one leaf is small enough. -/
theorem exponent (F : Finset ℝ) (hη : 0 < η) (hη1 : η ≤ 1/2) : ∃ A : ℕ,
    8*(growth η F.card+3) ≤ A ∧ (F.card:ℝ≥0∞)*(44*leafQ η A) ≤ 1 ∧ leafQ η A ≤ 1 := by
  have hη2 : η ≤ 1 := by linarith
  obtain ⟨A₀, hA₀⟩ := exists_nat_ge (8*(growth η F.card+3))
  obtain ⟨A₁, hA₁⟩ : ∃ k : ℕ, (F.card*44:ℝ)*(1/2)^k ≤ 1 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul
      (F.card*44:ℝ)
    rw [mul_zero] at this
    exact (this.eventually_le_const zero_lt_one).exists
  let A := max A₀ A₁
  have hA : 8*(growth η F.card+3) ≤ A := hA₀.trans (by exact_mod_cast le_max_left _ _)
  have hq1 : exp (-(base η A/8)) = η^(A+1) := by
    have := exp_base (A := A) hη 1
    rw [pow_one, Nat.cast_one, mul_one] at this
    rw [exp_neg, this, inv_pow, inv_inv]
  have hq : (F.card:ℝ≥0∞)*(44*leafQ η A) ≤ 1 := by
    have h1 : (F.card*44:ℝ)*η^(A+1) ≤ 1 := by
      refine le_trans ?_ hA₁
      gcongr
      calc η^(A+1) ≤ η^A₁ := pow_le_pow_of_le_one hη.le hη2 ((le_max_right _ _).trans (Nat.le_succ _))
        _ ≤ _ := by gcongr
    calc _ = ENNReal.ofReal (F.card*44*η^(A+1)) := by
          rw [leafQ, hq1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_assoc]
      _ ≤ 1 := ENNReal.ofReal_le_one.2 h1
  have hq2 : leafQ η A ≤ 1 := by
    rw [leafQ, hq1]; exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hη.le hη2)
  exact ⟨A, hA, hq, hq2⟩

/-- The bound for one sample. U is a bound for trees with wide bins, and G is the random sum. -/
theorem pointwise (hF1 : ∀ p ∈ F, η ≤ p ∧ p ≤ 1-η) (hη : 0 < η) (hη1 : η ≤ 1/2) {M u δ : ℝ}
    {A d : ℕ} {G : ℝ≥0∞} {ν : ℝ → ℝ → ℝ} (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hpr : base η A ≤ price) (hn : 0 < n) (hT : 1 ≤ (n:ℝ)^(1/3:ℝ))
    (hvT : 1/η*log n/n ≤ 1/(n:ℝ)^(1/3:ℝ)) (hδ : 0 < δ) (hv : 0 < log n/n) (hvδ : log n/n ≤ δ)
    (hηδ : η*δ ≤ 1) (hd : (1-η)^d ≤ δ) (hν : ∀ l r, 0 ≤ l → 0 < ν l r)
    (hG : G = reach F (shortSum F (leafQ η A) ν δ) d 0 1 (draw n X)) (hXG : G < ∞)
    (hX1 : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hX : ∀ (cost : Bins → ℝ) (B : Set Bins) (b : Bins), Allowed 1 (1+4*log (1/η)) n cost B →
      Approximates (1/η) n cost B → NearBest .likelihood price cost X B b →
      n*histLoss f X b + b.card ≤ u)
    {𝒜 : Set CutTree} {t : CutTree} (hS : ∀ e, S e ⊆ F) (h𝒜 : Family S η n 𝒜)
    (hbest : Best price X 𝒜 t) :
    n*histLoss f X (t.bins 0 1) + (t.bins 0 1).card ≤
      u + n*(2*M^2+3)*factor η δ (log n/n) A*G.toReal := by
  have hη2 : η ≤ 1 := by linarith
  have hΛ : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη).2 hη2)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set Q := factor η δ (log n/n) A with hQdef
  have hQ : 0 ≤ Q := by rw [hQdef]; unfold factor; positivity
  have hSη : ∀ e, S e ⊆ Icc η (1-η) := fun e p hp => hF1 p (hS e hp)
  have hbal : ∀ s ∈ 𝒜, s.Balanced η := fun s hs => (h𝒜.uses s hs).balanced hSη
  have ht := hbal t hbest.1
  have hfree := bins_free hη ht
  have hG0 : 0 ≤ n*(2*M^2+3)*Q*G.toReal := by positivity
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := zero_lt_one.trans_le hT
  have hT8 : log n/n ≤ η*(1/(n:ℝ)^(1/3:ℝ)) := by
    calc log n/n = η*(1/η*log n/n) := by field_simp
      _ ≤ _ := by gcongr
  have hok : ∀ s ∈ 𝒜, (∀ e ∈ s.bins 0 1, log n/n ≤ e.2-e.1) → FreePartition (s.bins 0 1) ∧
      (∀ e ∈ s.bins 0 1, 1*log n/n ≤ e.2-e.1) ∧
      (s.bins 0 1).card + variation (s.bins 0 1) ≤ (1+4*log (1/η))*((s.bins 0 1).card:ℝ) := by
    intro s hs h1
    refine ⟨bins_free hη (hbal s hs), fun e he => by rw [one_mul]; exact h1 e he, ?_⟩
    have := variation_le hη hη2 (hbal s hs)
    linarith
  obtain ⟨s₀, hs₀, hev⟩ := h𝒜.even
  have hwide₀ : ∀ e ∈ s₀.bins 0 1, log n/n ≤ e.2-e.1 := fun e he => hT8.trans (hev e he).1
  have happ : ((s₀.bins 0 1).card:ℝ) ≤ 1/η*(n:ℝ)^(1/3:ℝ) ∧
      ∀ e ∈ s₀.bins 0 1, e.2-e.1 ≤ 1/η/(n:ℝ)^(1/3:ℝ) := by
    refine ⟨?_, fun e he => ?_⟩
    · have h2 := wide_card (bins_free hη (hbal s₀ hs₀)) subset_rfl fun e he => (hev e he).1
      rw [← le_div_iff₀ (by positivity)] at h2
      refine h2.trans_eq ?_
      field_simp
    · refine (hev e he).2.trans (div_le_div_of_nonneg_right ?_ hT0.le)
      rw [one_div]; exact (one_le_inv₀ hη).2 hη2
  by_cases hall : ∀ e ∈ t.bins 0 1, log n/n ≤ e.2-e.1
  · -- every bin is wide: the tree is nearly best among the trees with wide bins
    let B : Set Bins := {b | ∃ s ∈ 𝒜, (∀ e ∈ s.bins 0 1, log n/n ≤ e.2-e.1) ∧ b = s.bins 0 1}
    have h1 := hX (fun b => b.card) B (t.bins 0 1) ?_ ⟨_, ⟨s₀, hs₀, hwide₀, rfl⟩, happ⟩
      ⟨⟨t, hbest.1, hall, rfl⟩, ?_⟩
    · linarith
    · rintro _ ⟨s, hs, h1, rfl⟩
      exact hok s hs h1
    · rintro _ ⟨s, hs, -, rfl⟩
      exact hbest.2 s hs
  · -- some bin is short: the random sum pays for everything
    push Not at hall
    obtain ⟨e₀, he₀, hlt⟩ := hall
    have hw := walk (A := A) (d := d) (δ := δ) hn hη hη2
      hν hS
      hpr hδ hv hvδ (hbest.stable h𝒜 hη ht hn hX1)
      (h𝒜.uses t hbest.1) ht le_rfl zero_lt_one (by linarith) (by simpa using hd)
    rw [← hG] at hw
    have hreal : ∀ e ∈ t.bins 0 1, e.2-e.1 < log n/n → 1/(e.2-e.1) ≤ Q*G.toReal := by
      intro e he hlt
      have h1 := (hw e he).resolve_left (not_le.2 hlt)
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXG.ne) h1
      have h3 := sub_pos.2 (hfree.proper e he).2.1
      rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ] at h2
    have hy : ∀ e ∈ t.bins 0 1, 1/(e.2-e.1) ≤ Q*G.toReal := by
      intro e he
      rcases lt_or_ge (e.2-e.1) (log n/n) with h | h
      · exact hreal e he h
      · refine le_trans ?_ (hreal e₀ he₀ hlt)
        exact one_div_le_one_div_of_le (sub_pos.2 (hfree.proper e₀ he₀).2.1) (hlt.le.trans h)
    have h1 := crude_loss hf hM hfree (Finset.card_pos.1 card_pos) hn hy X
    have hU0 : 0 ≤ u := by
      have h2 := hX (fun b => b.card) {s₀.bins 0 1} (s₀.bins 0 1)
        (by rintro _ rfl; exact hok s₀ hs₀ hwide₀) ⟨_, rfl, happ⟩
        ⟨rfl, by rintro _ rfl; linarith⟩
      have h3 := mul_nonneg hn'.le (histLoss_nonneg f X (s₀.bins 0 1))
      have h4 : (0:ℝ) ≤ (s₀.bins 0 1).card := Nat.cast_nonneg _
      linarith
    have : (n:ℝ)*(2*M^2+3)*(Q*G.toReal) = n*(2*M^2+3)*Q*G.toReal := by ring
    linarith

/-- The random sum of one sample. -/
def pay (F : Finset ℝ) (η : ℝ) (A : ℕ) (f : ℝ → ℝ) (ω δ : ℝ) (d : ℕ) (X : Fin n → ℝ) : ℝ≥0∞ :=
  bad F η A (ext f) n ω δ d (draw n X)

theorem pay_mean : ∃ c : ℝ, 0 < c ∧ ∀ (F : Finset ℝ) (η : ℝ) (A : ℕ) (f : ℝ → ℝ) (n : ℕ)
    (ω δ : ℝ) (d : ℕ), H1Density f → (∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) → 0 < n → 0 < ω →
    δ*slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) ≤ ω^2 → 2*n*ω*δ ≤ 1 →
    (F.card:ℝ≥0∞)*(44*leafQ η A) ≤ 1 → leafQ η A ≤ 1 →
    (∀ᵐ X ∂sampleLaw f n, pay F η A f ω δ d X < ∞) ∧
    Integrable (fun X => (pay F η A f ω δ d X).toReal) (sampleLaw f n) ∧
    ∫ X, (pay F η A f ω δ d X).toReal ∂sampleLaw f n ≤ c*√n*((1+2*F.card)^d*22) := by
  obtain ⟨c, hc, hto⟩ := to_sample
  refine ⟨c, hc, fun F η A f n ω δ d hf hF hn hω hE hω2 hq hq2 => ?_⟩
  have := hf.prob
  have hm : Measurable (pay (n := n) F η A f ω δ d) := (bad_meas hF d).comp (measurable_draw n)
  have hi : ∫⁻ X, pay F η A f ω δ d X ∂sampleLaw f n ≤
      ENNReal.ofReal (c*√n*((1+2*F.card)^d*22)) := by
    refine (hto (densLaw f) n hn _ (bad_meas hF d)).trans ?_
    have h1 := bad_mean hf.dens hF hn hω hE hω2 hq d
    rw [hf.law_ext] at h1
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c*√n)]
    gcongr
    refine h1.trans ?_
    calc _ ≤ (1+2*(F.card:ℝ≥0∞))^d*(22*1) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
  have hfin : ∫⁻ X, pay F η A f ω δ d X ∂sampleLaw f n ≠ ∞ := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨ae_lt_top hm hfin, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hi

/-- **No least width is needed at a high price.** There are random variables U_n with mean at most
C n^(1/3), and U_n bounds n times the loss plus the number of bins of every nearly best tree of
every family. The trees may have bins of any width. -/
theorem uniform (hF1 : ∀ p ∈ F, η ≤ p ∧ p ≤ 1-η) (hη : 0 < η) (hη1 : η ≤ 1/2) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ f : ℝ → ℝ, H1Density f → Suits .likelihood m M f →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ,
        Integrable U (sampleLaw f n) ∧ ∫ X, U X ∂sampleLaw f n ≤ C*(n:ℝ)^(1/3:ℝ) ∧
        ∀ᵐ X ∂sampleLaw f n, ∀ (S : ℝ × ℝ → Set ℝ) (A : Set CutTree) (t : CutTree),
          (∀ e, S e ⊆ F) → Family S η n A → Best price X A t →
          n*histLoss f X (t.bins 0 1) + (t.bins 0 1).card ≤ U X := by
  have hη2 : η ≤ 1 := by linarith
  have hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1 := fun p hp => ⟨by linarith [(hF1 p hp).1], by linarith [(hF1 p hp).2]⟩
  have hΛ : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη).2 hη2)
  obtain ⟨p₁, hp₁, hU⟩ := uniform_bound .likelihood (β := 1+4*log (1/η)) one_pos (by positivity) hm hM
  obtain ⟨A, hA, hq, hq2⟩ := exponent F hη hη1
  refine ⟨max p₁ (base η A), lt_max_of_lt_left hp₁, fun price hpr f hf hs => ?_⟩
  obtain ⟨C, hC⟩ := hU price ((le_max_left _ _).trans hpr) (1/η) (by positivity) f hf hs
  obtain ⟨c, hc, hpay⟩ := pay_mean
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  obtain ⟨K, hK, hsc⟩ := scales hη hη1 (slopeEnergy_nonneg g) hA
  have := hf.prob
  refine ⟨C+(2*M^2+3)*(c*22*K), ?_⟩
  filter_upwards [hC, hsc, scale_facts 1, scale_facts (1/η)] with n ⟨U, hU, hUm, hUb⟩
    ⟨δ, ω, d, hδ, hω, hv, hvδ, hηδ, hd, hE, hω2, hfin⟩ ⟨hn3, hL, hT, _, _, _⟩ ⟨_, _, _, _, _, hvT⟩
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set Q := factor η δ (log n/n) A
  have hQ : 0 ≤ Q := by unfold Q factor; positivity
  obtain ⟨hGf, hGI, hGr⟩ := hpay F η A f n ω δ d hf hF hn hω hE hω2 hq hq2
  set G : (Fin n → ℝ) → ℝ≥0∞ := pay F η A f ω δ d
  have hI := hGI.const_mul (n*(2*M^2+3)*Q)
  refine ⟨fun X => U X + n*(2*M^2+3)*Q*(G X).toReal, hU.fun_add hI, ?_, ?_⟩
  · rw [integral_add hU hI, integral_const_mul]
    have h1 : n*(2*M^2+3)*Q*∫ X, (G X).toReal ∂sampleLaw f n ≤ (2*M^2+3)*(c*22*K)*1 := by
      calc _ ≤ n*(2*M^2+3)*Q*(c*√n*((1+2*F.card)^d*22)) := by gcongr
        _ = (2*M^2+3)*(c*22*(n*√n*Q*(1+2*F.card)^d)) := by ring
        _ ≤ (2*M^2+3)*(c*22*K) := by gcongr
        _ = _ := (mul_one _).symm
    have h2 : (2*M^2+3)*(c*22*K)*1 ≤ (2*M^2+3)*(c*22*K)*(n:ℝ)^(1/3:ℝ) := by gcongr
    linarith
  · filter_upwards [hUb, sample_unit hf n, hGf] with X hX hX1 hXG S 𝒜 t hS h𝒜 hbest
    exact pointwise (ν := fun l _ => rateAt (ext f) n ω l) hF1 hη hη1 hf hs.1
      ((le_max_right _ _).trans hpr) hn hT hvT hδ hv hvδ hηδ hd
      (fun l r _ => mul_pos hn' (by linarith [hf.dens.nonneg l])) rfl hXG hX1 hX hS h𝒜 hbest

end OracleCount.NoFloor
