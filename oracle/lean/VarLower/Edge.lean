module

public import TameBins.RestWindow
import Mathlib.Tactic

/-!
# The counts are nearly additive at each point

For a point `x` in a compact window, with probability tending to one the count of the problem on
`[a,b)` is the sum of the counts on `[a,x)` and `[x,b)`, up to `ε √n`, for all `a` and `b` away from
`x`. There are cuts at a distance of about `ℓ = n^(-1/4)` on both sides of `x`, and the counts within
`3 ℓ` of `x` are of order `n^(5/12)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Rest
open OracleCount (Batch draw)
open OracleCount.CLT
open OracleCount.LineCount (LWHP)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {W : Batch}
  {a b lo hi x ℓ σ₀ σ₁ ε : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The error at `x`, from cuts on both sides. -/
theorem split_sample (hc : Counted f n W lo hi) (hW : IsWin win) (_ : 0 < ℓ)
    (h1 : lo ≤ a) (h2 : a ≤ x - 3 * ℓ) (h3 : x + 3 * ℓ ≤ b) (h4 : b ≤ hi)
    (m₀ : σ₀ ∈ Ioo (x - 2 * ℓ) (x - 2 * ℓ + ℓ)) (m₁ : σ₁ ∈ Ioo (x + ℓ) (x + ℓ + ℓ))
    (a₀ : Adds f n W lo hi (x - 2 * ℓ) (x - 2 * ℓ + ℓ) σ₀)
    (a₁ : Adds f n W lo hi (x + ℓ) (x + ℓ + ℓ) σ₁) :
    |win f n a b W - win f n a x W - win f n x b W| ≤ winHi f n (x - 3 * ℓ) (x + 3 * ℓ) W +
      winHi f n (x - 3 * ℓ) x W + winHi f n x (x + 3 * ℓ) W := by
  obtain ⟨m₀, m₀'⟩ := m₀
  obtain ⟨m₁, m₁'⟩ := m₁
  have hHi : IsWin winHi := Or.inr rfl
  have pos := fun a b => win_nonneg hHi f n a b W
  have pos' := fun a b => win_nonneg hW f n a b W
  have ad₀ {win} (hW : IsWin win) (a b : ℝ) (h1 : lo ≤ a) (h2 : a ≤ x - 2 * ℓ) (h3 : x - 2 * ℓ + ℓ ≤ b)
      (h4 : b ≤ hi) := win_add hc hW h1 (by linarith) (by linarith) h4 (a₀ a b h1 h2 h3 h4)
  have ad₁ {win} (hW : IsWin win) (a b : ℝ) (h1 : lo ≤ a) (h2 : a ≤ x + ℓ) (h3 : x + ℓ + ℓ ≤ b)
      (h4 : b ≤ hi) := win_add hc hW h1 (by linarith) (by linarith) h4 (a₁ a b h1 h2 h3 h4)
  have e1 := ad₀ hW a b h1 (by linarith) (by linarith) h4
  have e2 := ad₁ hW σ₀ b (by linarith) (by linarith) (by linarith) h4
  have e3 := ad₀ hW a x h1 (by linarith) (by linarith) (by linarith)
  have e4 := ad₁ hW x b (by linarith) (by linarith) (by linarith) h4
  have f1 := ad₀ hHi (x - 3 * ℓ) (x + 3 * ℓ) (by linarith) (by linarith) (by linarith) (by linarith)
  have f2 := ad₁ hHi σ₀ (x + 3 * ℓ) (by linarith) (by linarith) (by linarith) (by linarith)
  have f3 := ad₀ hHi (x - 3 * ℓ) x (by linarith) (by linarith) (by linarith) (by linarith)
  have f4 := ad₁ hHi x (x + 3 * ℓ) (by linarith) (by linarith) (by linarith) (by linarith)
  have g1 := win_le_hi hc hW (a := σ₀) (b := σ₁) (by linarith) (by linarith) (by linarith)
  have g2 := win_le_hi hc hW (a := σ₀) (b := x) (by linarith) (by linarith) (by linarith)
  have g3 := win_le_hi hc hW (a := x) (b := σ₁) (by linarith) (by linarith) (by linarith)
  have p1 := pos (x - 3 * ℓ) σ₀
  have p2 := pos σ₁ (x + 3 * ℓ)
  have p3 := pos' σ₀ σ₁
  have p4 := pos' σ₀ x
  have p5 := pos' x σ₁
  rw [abs_le]
  constructor <;> linarith

/-- The rates, in `y = n^(1/24)`. -/
theorem edge_rates (C M : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => 2 * (C * y ^ 12 * Real.exp (-(c * y))) + 3 * (M / y ^ 4)) atTop (𝓝 0) := by
  have k1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 12 c hc).const_mul (2 * C)
  have k2 : Tendsto (fun y : ℝ => M / y ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have k3 := k1.add (k2.const_mul 3)
  simp only [mul_zero, add_zero] at k3
  refine k3.congr fun y => ?_
  have e1 : y ^ (12 : ℝ) = y ^ 12 := by exact_mod_cast Real.rpow_natCast y 12
  rw [e1, neg_mul]; ring

/-- **Nearly additive.** -/
theorem split_likely (hf : Density f) (hw : IsWindow f lo hi) (hD : Icc lo hi ⊆ D) {a₀ b₀ : ℝ}
    (h1 : lo ≤ a₀) (h2 : a₀ < x) (h3 : x < b₀) (h4 : b₀ ≤ hi) (hε : 0 < ε) :
    LWHP f fun n X => ∀ win, IsWin win → ∀ a b, lo ≤ a → a ≤ a₀ → b₀ ≤ b → b ≤ hi →
      |win f n a b (draw n X) - win f n a x (draw n X) - win f n x b (draw n X)| ≤ ε * √n := by
  obtain ⟨g, t, σ, hg, -, -, -, hsc, -⟩ := Normal.exists_unit hf hw
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hrow⟩ := row_cuts hf hw hD
  obtain ⟨β₁, M, hβ₁, hM, hsh⟩ := short_count hf hw
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/24 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  set K := 36 * M * (3 / ε) ^ 2 with hK
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (C * ((n : ℝ) ^ (1/24 : ℝ)) ^ 12 *
      Real.exp (-(c * (n : ℝ) ^ (1/24 : ℝ)))) + 3 * (K / ((n : ℝ) ^ (1/24 : ℝ)) ^ 4)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((edge_rates C K hc).comp hy)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => bot_le) ?_
  set κ := min ((x - a₀) / 3) ((b₀ - x) / 3) with hκ
  have hκ0 : 0 < κ := lt_min (by linarith) (by linarith)
  filter_upwards [hrow, hsh, eventually_gt_atTop 0, hy.eventually_ge_atTop 1,
    hy.eventually_ge_atTop (1 / κ), hy.eventually_ge_atTop β₀, hy.eventually_ge_atTop β₁]
    with n hrow hsh hn y1 yκ yb₀ yb₁
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set y := (n : ℝ) ^ (1/24 : ℝ) with hydef
  have y0 : 0 < y := by linarith
  have pw (k : ℕ) : y ^ k = (n : ℝ) ^ ((k : ℝ) / 24) := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; ring_nf
  have e8 : (n : ℝ) ^ (1/3 : ℝ) = y ^ 8 := by rw [pw]; norm_num
  have e16 : (n : ℝ) ^ (2/3 : ℝ) = y ^ 16 := by rw [pw]; norm_num
  have e12 : √(n : ℝ) = y ^ 12 := by rw [pw, Real.sqrt_eq_rpow]; norm_num
  set ℓ := (y ^ 6)⁻¹ with hℓ
  have ℓ0 : 0 < ℓ := by positivity
  have ℓκ : ℓ ≤ κ := by
    have h1 : 1 / κ ≤ y ^ 6 := yκ.trans (le_self_pow₀ y1 (by norm_num))
    rw [hℓ, inv_le_comm₀ (by positivity) hκ0, ← one_div]; exact h1
  have l1 : 3 * ℓ ≤ x - a₀ := by linarith [ℓκ.trans (min_le_left _ _)]
  have l2 : 3 * ℓ ≤ b₀ - x := by linarith [ℓκ.trans (min_le_right _ _)]
  have e2 : y ^ 8 * ℓ = y ^ 2 := by rw [hℓ]; field_simp
  have e10 : y ^ 16 * ℓ = y ^ 10 := by rw [hℓ]; field_simp
  have y2 : y ≤ y ^ 2 := le_self_pow₀ y1 (by norm_num)
  have := hf.prob
  have hprob : IsProbabilityMeasure (samples f n) := hf.prob_samples n
  have cut (p : ℝ) (h1 : lo ≤ p) (h2 : p + ℓ ≤ hi) :
      (samples f n).real {X | ¬ ∃ τ, Gap.Cuts f D X lo hi p (p + ℓ) τ ∧
        Adds f n (draw n X) lo hi p (p + ℓ) τ} ≤ C * y ^ 12 * Real.exp (-(c * y)) := by
    have h3 := hrow p (p + ℓ) h1 h2 (by rw [e8, add_sub_cancel_left, e2]; linarith)
    rwa [e8, add_sub_cancel_left, e2, Real.sqrt_sq y0.le, e12] at h3
  have cnt (p z : ℝ) (h1 : lo ≤ p) (h2 : z ≤ hi) (h3 : ℓ ≤ z - p) (h4 : z - p ≤ 6 * ℓ) :
      (samples f n).real {X | ε / 3 * √n ≤ winHi f n p z (draw n X)} ≤ K / y ^ 4 := by
    have h5 : y ^ 8 * ℓ ≤ y ^ 8 * (z - p) := by gcongr
    obtain ⟨h6, h7⟩ := hsh p z h1 h2 (by rw [e8]; linarith)
    have h8 : ∫ X, winHi f n p z (draw n X) ^ 2 ∂samples f n ≤ 36 * M * y ^ 20 := by
      refine h7.trans ?_
      rw [e16]
      calc M * (y ^ 16 * (z - p)) ^ 2 ≤ M * (y ^ 16 * (6 * ℓ)) ^ 2 := by
            have : 0 ≤ z - p := by linarith
            gcongr
        _ = 36 * M * (y ^ 16 * ℓ) ^ 2 := by ring
        _ = _ := by rw [e10]; ring
    have h9 := mul_meas_ge_le_integral_of_nonneg (μ := samples f n)
      (.of_forall fun X => sq_nonneg (winHi f n p z (draw n X))) h6.integrable_sq ((ε / 3 * √n) ^ 2)
    have h10 : {X | ε / 3 * √n ≤ winHi f n p z (draw n X)} ⊆
        {X : Fin n → ℝ | (ε / 3 * √n) ^ 2 ≤ winHi f n p z (draw n X) ^ 2} := fun X hX =>
      pow_le_pow_left₀ (show (0:ℝ) ≤ ε / 3 * √n by positivity) hX 2
    have h11 := measureReal_mono (μ := samples f n) h10
    have h12 : 0 < (ε / 3 * √(n : ℝ)) ^ 2 := by positivity
    refine h11.trans ?_
    rw [← le_div_iff₀' h12] at h9
    refine h9.trans ((div_le_div_of_nonneg_right h8 h12.le).trans (le_of_eq ?_))
    rw [e12, hK]; field_simp
  have hsub : {X : Fin n → ℝ | ¬ ∀ win, IsWin win → ∀ a b, lo ≤ a → a ≤ a₀ → b₀ ≤ b → b ≤ hi →
      |win f n a b (draw n X) - win f n a x (draw n X) - win f n x b (draw n X)| ≤ ε * √n} ⊆
      ({X | ¬ ∃ τ, Gap.Cuts f D X lo hi (x - 2 * ℓ) (x - 2 * ℓ + ℓ) τ ∧
          Adds f n (draw n X) lo hi (x - 2 * ℓ) (x - 2 * ℓ + ℓ) τ} ∪
        {X | ¬ ∃ τ, Gap.Cuts f D X lo hi (x + ℓ) (x + ℓ + ℓ) τ ∧
          Adds f n (draw n X) lo hi (x + ℓ) (x + ℓ + ℓ) τ}) ∪
      ({X | ε / 3 * √n ≤ winHi f n (x - 3 * ℓ) (x + 3 * ℓ) (draw n X)} ∪
        ({X | ε / 3 * √n ≤ winHi f n (x - 3 * ℓ) x (draw n X)} ∪
          {X | ε / 3 * √n ≤ winHi f n x (x + 3 * ℓ) (draw n X)})) := by
    intro X hX
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at h
    obtain ⟨⟨⟨τ₀, r₀, s₀⟩, τ₁, r₁, s₁⟩, t1, t2, t3⟩ := h
    refine hX fun win hW a b k1 k2 k3 k4 => (split_sample (counted hsc hg hn _) hW ℓ0 k1
      (by linarith) (by linarith) k4 r₀.1 r₁.1 s₀ s₁).trans (by linarith)
  change samples f n _ ≤ _
  rw [← ofReal_measureReal (μ := samples f n)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans ?_)
  refine (measureReal_union_le _ _).trans ?_
  have u1 := (measureReal_union_le (μ := samples f n) {X | ¬ ∃ τ, Gap.Cuts f D X lo hi (x - 2 * ℓ)
    (x - 2 * ℓ + ℓ) τ ∧ Adds f n (draw n X) lo hi (x - 2 * ℓ) (x - 2 * ℓ + ℓ) τ} {X | ¬ ∃ τ,
      Gap.Cuts f D X lo hi (x + ℓ) (x + ℓ + ℓ) τ ∧ Adds f n (draw n X) lo hi (x + ℓ) (x + ℓ + ℓ) τ})
  have u2 := cut (x - 2 * ℓ) (by linarith) (by linarith)
  have u3 := cut (x + ℓ) (by linarith) (by linarith)
  have v1 := cnt (x - 3 * ℓ) (x + 3 * ℓ) (by linarith) (by linarith) (by linarith) (by linarith)
  have v2 := cnt (x - 3 * ℓ) x (by linarith) (by linarith) (by linarith) (by linarith)
  have v3 := cnt x (x + 3 * ℓ) (by linarith) (by linarith) (by linarith) (by linarith)
  have v4 := (measureReal_union_le (μ := samples f n)
    {X | ε / 3 * √n ≤ winHi f n (x - 3 * ℓ) (x + 3 * ℓ) (draw n X)}
    ({X | ε / 3 * √n ≤ winHi f n (x - 3 * ℓ) x (draw n X)} ∪
      {X | ε / 3 * √n ≤ winHi f n x (x + 3 * ℓ) (draw n X)})).trans
    (add_le_add_right (measureReal_union_le _ _) _)
  linarith

end VarLower
