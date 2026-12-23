module

public import SplineSure.Walks
import Mathlib.Tactic

/-! # Loss and score of one estimate for all sample sizes in [N,2N]

Outside one event of small probability, the loss and the shifted score of a linear estimate are
within a quarter of the risk, plus a small error, for all n from N to 2N. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SplineSure
open AlmostSure GeneralPilot

variable {μ P : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {φ : ℝ → ℝ}
  {F D : ℝ} {K : ℝ → ℝ → ℝ}

theorem dblK_meas (hd : KerData μ P φ F 1 D K) : Measurable (Function.uncurry (dblK P K)) :=
  hd.cenK_meas.sub ((hd.cenK_meas.stronglyMeasurable.integral_prod_left' (μ := P)).measurable.comp
    measurable_snd)

/-- What holds for almost every sample of each size holds along almost every sequence. -/
theorem seq_ae {p : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (hp : ∀ n, ∀ᵐ X ∂(Measure.pi fun _ : Fin n => P), p n X) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ n, p n (first n ω) :=
  ae_all_iff.mpr fun n => (first_pres n).quasiMeasurePreserving.ae (hp n)

/-- The five deterministic bounds give the claim for score and loss. -/
theorem close_of_parts {n : ℕ} (hn : 2 ≤ n) {X : Fin n → ℝ} {η : ℝ} (hη : 0 < η)
    (hl : genLoss μ φ K X = genRisk μ P φ K n + lossErr μ P φ K X)
    (hs : genScore μ P φ K X = genLoss μ φ K X - 2 * devMean P (bias P φ K) X -
      2 * pairMean (dblK P K) X)
    (h1 : |devMean P (tr μ K (bias P φ K)) X| ≤ (∫ x, bias P φ K x ^ 2 ∂μ + η)/40)
    (h2 : |devMean P (bias P φ K) X| ≤ (∫ x, bias P φ K x ^ 2 ∂μ + η)/40)
    (h3 : |devMean P (fun t => gram μ P K t t) X / n| ≤ η/40)
    (h4 : |pairMean (gram μ P K) X| ≤ η/40) (h5 : |pairMean (dblK P K) X| ≤ η/40) :
    |genScore μ P φ K X - genRisk μ P φ K n| ≤ (genRisk μ P φ K n + η)/4 ∧
      |genLoss μ φ K X - genRisk μ P φ K n| ≤ (genRisk μ P φ K n + η)/4 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hM : ∫ x, bias P φ K x ^ 2 ∂μ ≤ genRisk μ P φ K n :=
    le_add_of_nonneg_right (div_nonneg KerData.colVar_nonneg (by linarith))
  have h0 : 0 ≤ ∫ x, bias P φ K x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h6 : |((n:ℝ) - 1) / n * pairMean (gram μ P K) X| ≤ η/40 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h4
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_one (by linarith)]
    linarith
  rw [hs, hl, lossErr]
  rw [abs_le] at h1 h2 h3 h5 h6
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h6.1, h6.2]

/-- **One window.** The event A does not depend on n. -/
theorem window (hd : KerData μ P φ F 1 D K) {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ A : Set (ℕ → ℝ), (Measure.infinitePi fun _ : ℕ => P).real A ≤ 6400 * F / (N * η) +
        3200 * ((2*D + 2 * ∫ x, φ x ^ 2 ∂μ) * D) / ((N:ℝ)^3 * η^2) +
        102400 * (F * D) / ((N:ℝ)^2 * η^2) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ω ∉ A → ∀ n, N ≤ n → n ≤ 2*N →
        |genScore μ P φ K (first n ω) - genRisk μ P φ K n| ≤ (genRisk μ P φ K n + η)/4 ∧
        |genLoss μ φ K (first n ω) - genRisk μ P φ K n| ≤ (genRisk μ P φ K n + η)/4 := by
  set Q := Measure.infinitePi fun _ : ℕ => P
  set B := ∫ x, bias P φ K x ^ 2 ∂μ with hB
  set G := ∫ x, φ x ^ 2 ∂μ with hG
  set v := colVar μ P K
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hB0 : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hv0 : 0 ≤ v := KerData.colVar_nonneg
  have hvD : v ≤ D := hd.colVar_le
  have hF := hd.F_nonneg
  let l₁ : ℝ := N * (B+η)/40
  let l₂ : ℝ := (N:ℝ)^2 * η/40
  let l₃ : ℝ := N * (N-1) * η/40
  have hN1 : (0:ℝ) < N - 1 := by linarith
  have hl₁ : 0 < l₁ := by positivity
  have hl₂ : 0 < l₂ := by positivity
  have hl₃ : 0 < l₃ := by positivity
  have e1 := sumWalk_max (hd.tr_meas hd.bias_meas) hd.tr_bias_memLp (N := 2*N) (by omega) hl₁
  have e2 := sumWalk_max hd.bias_meas (hd.toP hd.bias_memLp) (N := 2*N) (by omega) hl₁
  have e3 := sumWalk_max (h := fun t => gram μ P K t t)
    (hd.gram_meas.comp (measurable_id.prodMk measurable_id))
    hd.gram_diag_memLp (N := 2*N) (by omega) hl₂
  have e4 := pairWalk_max hd.gram_meas hd.gram_memLp hd.gram_zero
    (by simpa only [KerData.gram_comm] using hd.gram_zero) (N := 2*N) (by omega) hl₃
  have e5 := pairWalk_max (dblK_meas hd) hd.dblK_memLp hd.dblK_zero hd.dblK_zero' (N := 2*N)
    (by omega) hl₃
  set A₁ := {ω | ∃ n ≤ 2*N, l₁ ≤ |sumWalk P (tr μ K (bias P φ K)) n (first n ω)|}
  set A₂ := {ω | ∃ n ≤ 2*N, l₁ ≤ |sumWalk P (bias P φ K) n (first n ω)|}
  set A₃ := {ω | ∃ n ≤ 2*N, l₂ ≤ |sumWalk P (fun t => gram μ P K t t) n (first n ω)|}
  set A₄ := {ω | ∃ n ≤ 2*N, l₃ ≤ |pairWalk (gram μ P K) n (first n ω)|}
  set A₅ := {ω | ∃ n ≤ 2*N, l₃ ≤ |pairWalk (dblK P K) n (first n ω)|}
  push_cast at e1 e2 e3 e4 e5
  -- the linear terms
  have hlin : (2*N) * (F*B) / l₁^2 ≤ 3200 * F / (N*η) := by
    have h1 : B * η ≤ (B+η)^2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [l₁]
    calc 2*N*(F*B)*(N*η) = 2*N^2*F*(B*η) := by ring
      _ ≤ 2*N^2*F*(B+η)^2 := by gcongr
      _ = _ := by ring
  have b1 : Q.real A₁ ≤ 3200 * F / (N*η) := by
    refine e1.trans (le_trans ?_ hlin)
    have := hd.tr_sq hd.bias_meas hd.bias_memLp
    rw [mul_one] at this
    gcongr
  have b2 : Q.real A₂ ≤ 3200 * F / (N*η) := by
    refine e2.trans (le_trans ?_ hlin)
    have := hd.integral_le hd.bias_memLp.integrable_sq fun _ => sq_nonneg _
    gcongr
  have b3 : Q.real A₃ ≤ 3200 * ((2*D + 2*G) * D) / ((N:ℝ)^3 * η^2) := by
    refine e3.trans ?_
    have h1 := hd.gram_diag_sq
    rw [one_mul] at h1
    have h2 : ∫ t, gram μ P K t t ^ 2 ∂P ≤ (2*D+2*G)*D :=
      h1.trans (mul_le_mul_of_nonneg_left hvD (by linarith))
    calc _ ≤ 2*N*((2*D+2*G)*D) / l₂^2 := by gcongr
      _ = _ := by simp only [l₂]; field_simp; ring
  have hpair : 2*(2*(N:ℝ))^2 * (F*D) / l₃^2 ≤ 51200 * (F*D) / ((N:ℝ)^2 * η^2) := by
    have hD : 0 ≤ D := hv0.trans hvD
    have h1 : (N:ℝ)/2 ≤ N-1 := by linarith
    have h2 : ((N:ℝ)/2)^2 ≤ (N-1)^2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [l₃]
    calc _ = 32*(F*D)*(N:ℝ)^2*η^2*((N/2)^2) := by ring
      _ ≤ 32*(F*D)*(N:ℝ)^2*η^2*((N-1)^2) := by gcongr
      _ = _ := by ring
  have b4 : Q.real A₄ ≤ 51200 * (F*D) / ((N:ℝ)^2 * η^2) := by
    refine e4.trans (le_trans ?_ hpair)
    have := hd.gram_sq
    rw [mul_one] at this
    have := this.trans (mul_le_mul_of_nonneg_left hvD hF)
    gcongr
  have b5 : Q.real A₅ ≤ 51200 * (F*D) / ((N:ℝ)^2 * η^2) := by
    refine e5.trans (le_trans ?_ hpair)
    have := hd.dblK_sq.trans (mul_le_mul_of_nonneg_left hvD hF)
    gcongr
  refine ⟨A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅, ?_, ?_⟩
  · have u1 := measureReal_union_le (μ := Q) A₁ A₂
    have u2 := measureReal_union_le (μ := Q) (A₁ ∪ A₂) A₃
    have u3 := measureReal_union_le (μ := Q) (A₁ ∪ A₂ ∪ A₃) A₄
    have u4 := measureReal_union_le (μ := Q) (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
    have q1 : 6400 * F / (N*η) = 3200 * F / (N*η) + 3200 * F / (N*η) := by ring
    have q2 : 102400 * (F*D) / ((N:ℝ)^2 * η^2) = 51200 * (F*D) / ((N:ℝ)^2 * η^2) +
      51200 * (F*D) / ((N:ℝ)^2 * η^2) := by ring
    linarith
  have ha : ∀ᵐ ω ∂Q, ∀ n, 2 ≤ n →
      genLoss μ φ K (first n ω) = genRisk μ P φ K n + lossErr μ P φ K (first n ω) ∧
      genScore μ P φ K (first n ω) = genLoss μ φ K (first n ω) -
        2 * devMean P (bias P φ K) (first n ω) - 2 * pairMean (dblK P K) (first n ω) := by
    refine seq_ae (p := fun n X => 2 ≤ n → genLoss μ φ K X = genRisk μ P φ K n + lossErr μ P φ K X ∧
      genScore μ P φ K X = genLoss μ φ K X - 2 * devMean P (bias P φ K) X -
        2 * pairMean (dblK P K) X) fun n => ?_
    by_cases hn : 2 ≤ n
    · filter_upwards [hd.loss_eq (n := n) (by omega), hd.score_eq hn] with X h1 h2 _
      exact ⟨h1, h2⟩
    · exact ae_of_all _ fun X h => absurd h hn
  filter_upwards [ha] with ω hω hA n hn1 hn2
  have hn : 2 ≤ n := hN.trans hn1
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  simp only [mem_union, not_or] at hA
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hA
  -- a walk below its level gives a small mean
  have hsum {h : ℝ → ℝ} {l : ℝ} (hc : ω ∉ {ω | ∃ n ≤ 2*N, l ≤ |sumWalk P h n (first n ω)|}) :
      n * |devMean P h (first n ω)| < l := by
    by_contra h1
    refine hc ⟨n, hn2, ?_⟩
    rw [sumWalk_eq (by omega), abs_mul, abs_of_pos hn0]
    exact not_lt.mp h1
  have hpr {W : ℝ → ℝ → ℝ} (hc : ω ∉ {ω | ∃ n ≤ 2*N, l₃ ≤ |pairWalk W n (first n ω)|}) :
      |pairMean W (first n ω)| ≤ η/40 := by
    have h1 : (n:ℝ)*(n-1)*|pairMean W (first n ω)| < l₃ := by
      by_contra h1
      refine hc ⟨n, hn2, ?_⟩
      rw [pairWalk_eq hn, abs_mul, abs_of_pos (mul_pos hn0 (by linarith))]
      exact not_lt.mp h1
    have h2 : (N:ℝ)*(N-1) ≤ n*(n-1) := mul_le_mul hnR (by linarith) hN1.le hn0.le
    have h3 : (N:ℝ)*(N-1)*|pairMean W (first n ω)| < N*(N-1)*(η/40) := by
      refine (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans_lt (h1.trans_eq ?_)
      simp only [l₃]; ring
    exact (lt_of_mul_lt_mul_left h3 (by positivity)).le
  have hlinear {h : ℝ → ℝ} (hc : ω ∉ {ω | ∃ n ≤ 2*N, l₁ ≤ |sumWalk P h n (first n ω)|}) :
      |devMean P h (first n ω)| ≤ (B+η)/40 := by
    have h3 : (N:ℝ)*|devMean P h (first n ω)| < N*((B+η)/40) := by
      refine (mul_le_mul_of_nonneg_right hnR (abs_nonneg _)).trans_lt ((hsum hc).trans_eq ?_)
      simp only [l₁]; ring
    exact (lt_of_mul_lt_mul_left h3 hN0.le).le
  refine close_of_parts hn hη (hω n hn).1 (hω n hn).2 (hlinear c1) (hlinear c2) ?_ (hpr c4) (hpr c5)
  rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  have h1 := hsum c3
  have h2 : (N:ℝ)^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ hN0.le hnR 2
  have h3 : (n:ℝ) * |devMean P (fun t => gram μ P K t t) (first n ω)| < n * (η/40*n) := by
    refine h1.trans_le ?_
    simp only [l₂]
    nlinarith
  exact (lt_of_mul_lt_mul_left h3 hn0.le).le

end OracleCount.SplineSure
