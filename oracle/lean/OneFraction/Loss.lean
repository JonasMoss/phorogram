import AllowedBins.Example
import Mathlib.Tactic

/-! # The loss of a nearly best tree is bounded by its number of bins

This holds at every price, on every calm sample. -/
open Set MeasureTheory Real Filter Topology
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree Penalised SharpRisk GeneralPilot

variable {f : ℝ → ℝ}

theorem loss_card (s : Score) {a η m M K price : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (ha : 0 < a) (hK : 0 ≤ K)
    (hm : 0 < m) (hM : 0 < M) (hf : H1Density f) (hs : Suits s m M f) (hp : 0 ≤ price) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, a*log n/n ≤ w → (n:ℝ)^(1/3:ℝ)*w ≤ η →
      ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) → AllowedBins.Calm (ext f) a M K X →
      ∀ S : ℝ × ℝ → Set ℝ, (∀ e, (S e).Nonempty ∧ S e ⊆ Icc η (1-η)) → ∀ B,
        NearBest s price (fun B => B.card) X (treeMenu S w) B →
        n*histLoss f X B ≤ C*((n:ℝ)^(1/3:ℝ) + B.card) := by
  have hη2 : η ≤ 1 := by linarith
  obtain ⟨K₁, K₂, hK₁, hK₂, hfair⟩ : ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 < K₂ ∧
      ∀ n : ℕ, 0 < n → ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) → ∃ sc : Bins → ℝ,
          Fair (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) X K₁ K₂ (M+heightError a M) sc ∧
          ∀ B, FreePartition B → s.value X B = n*sc B := by
    cases s with
    | squares => exact ⟨3, 1, by norm_num, by norm_num, fun n hn X _ =>
        ⟨_, fair_squares hf hn X _, fun B hB => value_squares hB X⟩⟩
    | likelihood =>
      refine ⟨4/m, 2*(M+heightError a M), by positivity, ?_, fun n hn X hX =>
        ⟨_, fair_likelihood hf hm (hs.2 rfl) hn X _, fun B hB => value_likelihood hB hn hX⟩⟩
      unfold heightError; positivity
  set g := (Ioc (0:ℝ) 1).indicator (deriv f)
  set E := slopeEnergy g
  have hE0 : 0 ≤ E := slopeEnergy_nonneg g
  have hfM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M := fun x hx => by rw [ext_eq hx]; exact hs.1 x hx
  have hΛ : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη).2 hη2)
  set β := 1+4*log (1/η)
  have hβ : 1 ≤ β := by simp only [β]; linarith
  set p' := (2*K*β*(1+K₁*K₂)+1)/(2*K₂) with hp'
  have p0 : 0 < p' := by positivity
  set D := (1+price/p')/η
  have D0 : 0 ≤ D := by positivity
  set C₁ := 8*E+8*K+2*K₂*(K₁*(8*K+K*β*D+5*E)+p'*D+1)
  set C₂ := 2*K₂*(K₁*(K*β)+p')
  have hC1 : 0 ≤ C₁ := by positivity
  have hC2 : 0 ≤ C₂ := by positivity
  refine ⟨C₁+C₂, by positivity, ?_⟩
  filter_upwards [scale_facts a] with n ⟨hn3, hL, hT, hLT, hT3, hsτ⟩ w hw1 hw2 X hX hcalm S hS B hB
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hwT : w ≤ η*(1/T) := by rw [mul_one_div, le_div_iff₀ hT0, mul_comm]; exact hw2
  have hηT : η*(1/T) ≤ 1 := by rw [mul_one_div, div_le_one hT0]; linarith
  have hall (t : CutTree) (ht : t.Balanced η) (hwt : ∀ e ∈ t.bins 0 1, w ≤ e.2-e.1) :
      FreePartition (t.bins 0 1) ∧ (∀ e ∈ t.bins 0 1, a*log n/n ≤ e.2-e.1) ∧
      (t.bins 0 1).card + variation (t.bins 0 1) ≤ β*((t.bins 0 1).card:ℝ) := by
    refine ⟨bins_free hη ht, fun e he => hw1.trans (hwt e he), ?_⟩
    have := variation_le hη hη2 ht
    simp only [β]; linarith
  obtain ⟨P, h1, h2⟩ := exists_even hη hη1 hS (τ := 1/T) (by positivity) zero_lt_one
    (by rw [sub_zero]; exact hηT)
  have hPb := h1.balanced fun e => (hS e).2
  obtain ⟨⟨t, t1, t2, rfl⟩, hbest⟩ := hB
  obtain ⟨hB1, hB2, hB3⟩ := hall t (t1.balanced fun e => (hS e).2) t2
  obtain ⟨hP1, hP2, hP3⟩ := hall P hPb fun e he => hwT.trans (h2 e he).1
  have hb := hbest _ ⟨P, h1, fun e he => hwT.trans (h2 e he).1, rfl⟩
  have hPT : ((P.bins 0 1).card:ℝ) ≤ T/η := by
    have h1 := wide_card hP1 subset_rfl fun e he => (h2 e he).1
    rw [← le_div_iff₀ (by positivity)] at h1
    refine h1.trans_eq ?_
    field_simp
  obtain ⟨sc, hfa, hval⟩ := hfair n hn X hX
  rw [hval _ hP1, hval _ hB1] at hb
  set b := ((t.bins 0 1).card:ℝ)
  set c := ((P.bins 0 1).card:ℝ)
  have b0 : 0 ≤ b := Nat.cast_nonneg _
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have hcP : (1+price/p')*c ≤ D*T := by
    refine (mul_le_mul_of_nonneg_left hPT (by positivity)).trans (le_of_eq ?_)
    simp only [D]; ring
  have epc : p'*((1+price/p')*c+b) = p'*c + price*c + p'*b := by field_simp
  have h := select (τ := 1/T) (h₀ := 1/T) (price := p') (β := β) (cB := b) (cP := (1+price/p')*c+b)
    hf.dens hfM hn hK hcalm hK₁ hK₂.le hfa (by positivity) hsτ hB1 hB2 hB3 hP1 hP2
    (hP3.trans (mul_le_mul_of_nonneg_left (by
      have : 0 ≤ price/p'*c := by positivity
      linarith) (by linarith))) (fun e he => (h2 e he).2)
    (by rw [epc]; nlinarith [mul_nonneg p0.le c0, mul_nonneg hp b0])
    (by
      have : 2*K₂*p' = 2*K*β*(1+K₁*K₂)+1 := by rw [hp']; field_simp
      rw [this]; linarith)
  have e1 : n*(1/T)^2 = T := by rw [← hT3]; field_simp
  rw [histLoss_ise hf hB1]
  rw [e1, one_div_one_div] at h
  change _ ≤ 8*T*E + 2*K*(T+log n) + 2*K₂*(K₁*(2*K*(T+log n) + K*β*((1+price/p')*c+b) + (4*T+T)*E) +
    p'*((1+price/p')*c+b) + 1) at h
  have q : (1+price/p')*c+b ≤ D*T+b := by linarith
  have l1 : T+log n ≤ 4*T := by linarith
  have k : 8*T*E + 2*K*(T+log n) + 2*K₂*(K₁*(2*K*(T+log n) + K*β*((1+price/p')*c+b) + (4*T+T)*E) +
      p'*((1+price/p')*c+b) + 1) ≤
      8*T*E + 2*K*(4*T) + 2*K₂*(K₁*(2*K*(4*T) + K*β*(D*T+b) + (4*T+T)*E) + p'*(D*T+b) + T) := by
    gcongr
  have e2 : 8*T*E + 2*K*(4*T) + 2*K₂*(K₁*(2*K*(4*T) + K*β*(D*T+b) + (4*T+T)*E) + p'*(D*T+b) + T) =
      C₁*T + C₂*b := by simp only [C₁, C₂]; ring
  have : (C₁+C₂)*(T+b) = C₁*T + C₂*b + (C₁*b + C₂*T) := by ring
  have : 0 ≤ C₁*b + C₂*T := by positivity
  linarith
end OracleCount.OneFraction
