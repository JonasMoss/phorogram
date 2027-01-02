module

public import RegularSecond.Maxima.Lower

/-! # Lemma 1 for sequences of families

The dimension, the size of the family and the forms all depend on n. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- Polynomially small operator norms are small against the level. -/
theorem opNorm_mul_level {α : Type*} {l : Filter α} {N q : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hN : Tendsto N l atTop) (hq : ∀ᶠ n in l, q n ≤ N n ^ (-c)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, q n * gLevel (N n) ≤ δ := by
  have h1 : Tendsto (fun x : ℝ => log x / x ^ (2 * c)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity)).tendsto_div_nhds_zero
  have h2 := (h1.comp hN).eventually (gt_mem_nhds (show 0 < δ ^ 2 / 2 by positivity))
  filter_upwards [h2, hq, hN.eventually_ge_atTop 1] with n a b d
  have hp : 0 < N n := by linarith
  refine (mul_le_mul_of_nonneg_right b (gLevel_nonneg _)).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ hδ.le).2
  have e : (N n ^ (-c)) ^ 2 = (N n ^ (2 * c))⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hp.le, ← rpow_neg hp.le]; congr 1; push_cast; ring
  rw [mul_pow, gLevel_sq d, e]
  simp only [Function.comp_apply, div_eq_mul_inv] at a
  linarith

variable {α : Type*} {l : Filter α} {κ ι : α → Type} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
  {A : ∀ n, ι n → Matrix (κ n) (κ n) ℝ} {b : ∀ n, ι n → κ n → ℝ} {q : α → ℝ} {c : ℝ}

/-- **Lemma 1, upper half.** The family has at most N(n) members and variances at most
$(1+o(1))\sigma^2$. -/
theorem maxima_upper_tendsto {N : α → ℝ} {σ : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hN : Tendsto N l atTop) (hcard : ∀ᶠ n in l, (Fintype.card (ι n) : ℝ) ≤ N n)
    (hs : ∀ᶠ n in l, ∀ i, (A n i).IsSymm) (hq : ∀ᶠ n in l, ∀ i, OpBound (A n i) (q n))
    (hqN : ∀ᶠ n in l, q n ≤ N n ^ (-c))
    (hv : ∀ δ > (0:ℝ), ∀ᶠ n in l, ∀ i, gVar (A n i) (b n i) ≤ (1 + δ) * σ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (normalLaw (κ n)).real
      {w | ∃ i, (1 + ε) * σ * gLevel (N n) < gForm (A n i) (b n i) w}) l (𝓝 0) := by
  set e := min ε (1/2)
  have he : e ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have h0 : Tendsto (fun n => N n ^ (-e)) l (𝓝 0) := (tendsto_rpow_neg_atTop he.1).comp hN
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h0
  filter_upwards [hcard, hs, hq, hv (e / 66) (by linarith [he.1]), hN.eventually_ge_atTop 1,
    opNorm_mul_level hc hN hqN (δ := e / 66 * σ) (mul_pos (by linarith [he.1]) hσ)]
    with n a1 a2 a3 a4 a5 a6
  have h := maxima_upper he (A n) (b n) a5 a1 hσ a2 a3 a6 a4 le_rfl
  rw [zero_mul, neg_zero, exp_zero, mul_one] at h
  refine (measureReal_mono ?_).trans h
  rintro w ⟨i, hi⟩
  refine ⟨i, le_trans ?_ hi.le⟩
  have := mul_le_mul_of_nonneg_right (min_le_left ε (1/2)) (mul_nonneg hσ.le (gLevel_nonneg (N n)))
  simp only [e]; linarith

/-- **Lemma 1, lower half.** Variances are 1+o(1) and covariances at most o(1), uniformly. -/
theorem maxima_lower_tendsto (hc : 0 < c)
    (hN : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) l atTop)
    (hs : ∀ᶠ n in l, ∀ i, (A n i).IsSymm) (hq : ∀ᶠ n in l, ∀ i, OpBound (A n i) (q n))
    (hqN : ∀ᶠ n in l, q n ≤ (Fintype.card (ι n) : ℝ) ^ (-c))
    (hv : ∀ δ > (0:ℝ), ∀ᶠ n in l, ∀ i, |gVar (A n i) (b n i) - 1| ≤ δ)
    (hcov : ∀ δ > (0:ℝ), ∀ᶠ n in l, ∀ i j, i ≠ j →
      gCov (A n i) (b n i) (A n j) (b n j) ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (normalLaw (κ n)).real
      {w | ∀ i, gForm (A n i) (b n i) w < (1 - ε) * gLevel (Fintype.card (ι n))}) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le measureReal_nonneg, fun a ha => ?_⟩
  set e := min ε (min (1/2) (a / 2))
  have he : e ∈ Ioo (0:ℝ) 1 := ⟨by positivity,
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)⟩
  have hea : e < a := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  obtain ⟨δ, hδ, N₀, h⟩ := maximaLower e he
  filter_upwards [hs, hq, hv δ hδ, hcov δ hδ, hN.eventually_ge_atTop N₀,
    opNorm_mul_level hc hN hqN hδ] with n a1 a2 a3 a4 a5 a6
  refine ((measureReal_mono ?_).trans (h (κ n) (ι n) (A n) (b n) (q n) a5 a1 a2 a6 a3 a4)).trans_lt
    hea
  intro w hw i
  refine (hw i).trans_le ?_
  have := mul_le_mul_of_nonneg_right (min_le_left ε (min (1/2) (a / 2)))
    (gLevel_nonneg (Fintype.card (ι n)))
  simp only [e]; linarith

end OracleCount.RegularSecond
