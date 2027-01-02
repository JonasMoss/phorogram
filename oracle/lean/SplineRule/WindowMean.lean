import SplineRule.Window

/-! # The mean loss in one window

Take the bound for one window in Window.lean and take means. In a window of `q` intervals with 2s blocks of length
`δ` each, every fit has a loss of at least g(X), and g has mean at least c/n. Here c depends on the order and on the
bounds for the density, but not on n or on the window. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Finset
noncomputable section
namespace SplineRule
variable {n s : ℕ} {f : Fun} {F μ l δ D0 u : ℝ} {q : ℕ}

/-- The constant c in `window_mean`, for a density of at least `μ` in the window. -/
def lowConst (s : ℕ) (μ : ℝ) : ℝ := μ * bumpConst s / (8 * (1 + windowConst s) ^ 2)

theorem windowConst_pos (s : ℕ) : 0 < windowConst s := by unfold windowConst; positivity

theorem lowConst_pos (s : ℕ) (hμ : 0 < μ) : 0 < lowConst s μ := by
  have := bumpConst_pos s; have := windowConst_pos s
  unfold lowConst; positivity

theorem rest_smul (X : Fin n → ℝ) (h : Fun) (c : ℝ) (v : Fun) : rest X h (c • v) = c * rest X h v := by
  rw [rest, rest, mean_smul, pair_comm, pair_smul_left, pair_comm h]; ring

theorem sq_two_le {r K a b : ℝ} (h : |r| ≤ (1 + K) * a + K * b) :
    r ^ 2 ≤ 2 * (1 + K) ^ 2 * a ^ 2 + 2 * K ^ 2 * b ^ 2 := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg ((1 + K) * a - K * b)]

/-- The two cases of `window_bound` in one: here `B` is the bias of a block without cuts. -/
theorem two_cases {B Q I N M : ℝ} (hB : 0 < B) (hN : 0 ≤ N) (hNM : N ≤ M) (h : B ≤ I ∨ Q ≤ I + N) :
    Q - Q ^ 2 / (4 * B) - M ≤ I := by
  rcases h with h | h
  · have h1 : B - (Q - Q ^ 2 / (4 * B)) = (Q - 2 * B) ^ 2 / (4 * B) := by field_simp; ring
    have h2 : 0 ≤ (Q - 2 * B) ^ 2 / (4 * B) := by positivity
    linarith
  · have h2 : 0 ≤ Q ^ 2 / (4 * B) := by positivity
    linarith

/-- **The mean loss in one window.** -/
theorem window_mean (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f) (hn : 0 < n) (hq : 0 < q) (hl : 0 ≤ l) (hδ : 0 < δ)
    (hu : u = q * (2 * s * δ)) (hr : l + u ≤ 1) (hD : D0 ≠ 0) (hμ : 0 < μ)
    (hfμ : ∀ x ∈ Icc l (l + u), μ ≤ f x) (hF : ∀ x ∈ Icc l (l + u), f x ≤ F)
    (he : ∫ x in l..l + u, (iteratedDeriv s f x - D0) ^ 2 ≤ polyConst s * D0 ^ 2 * δ / 4)
    (h1 : F ^ 2 * u ≤ μ * bumpConst s / 4) (h2 : 1 ≤ n * (2 * s * δ))
    (h3 : 2 * windowConst s ^ 2 * (1 + walkConst F) ≤ μ * bumpConst s * √q / 2)
    (h4 : 3 * F ^ 2 + 4 * F ≤ 2 * (1 + windowConst s) ^ 2 * (μ * bumpConst s) *
      (n * (polyConst s * D0 ^ 2 * δ ^ (2 * s + 1) / 4))) :
    ∃ g : (Fin n → ℝ) → ℝ, Integrable g (sampling f n) ∧ lowConst s μ / n ≤ ∫ X, g X ∂sampling f n ∧
      ∀ X, (∀ i, X i ∈ Ico (0:ℝ) 1) → ∀ (Z : Finset ℝ) (V : Submodule ℝ Fun), IsSplineSpace s Z V →
        V ≤ pieces s Z → ∀ h, IsFit V X h → g X ≤ ∫ x in l..l + u, (h x - f x) ^ 2 := by
  have hfs := hf.continuousOn.square
  have hp := sampling_prob hd hfs n
  have hlaw := law_prob hd hfs
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs0 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hq0 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hΛ : 0 < 2 * s * δ := by positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hF0 : 0 < F := hμ.trans_le ((hfμ l ⟨le_rfl, by linarith⟩).trans (hF l ⟨le_rfl, by linarith⟩))
  have hκ := bumpConst_pos s
  have hK := windowConst_pos s
  set K := windowConst s
  set κ := bumpConst s
  set A := walkConst F
  have hA : 0 ≤ A := by simp only [A, walkConst]; positivity
  set c1 : ℝ := 2 * (1 + K) ^ 2
  have hc1 : 0 < c1 := by positivity
  set B : ℝ := polyConst s * D0 ^ 2 * δ ^ (2 * s + 1) / 4
  have hB : 0 < B := by have := polyConst_pos s; positivity
  have hsq0 : 0 < √(q:ℝ) := Real.sqrt_pos.mpr (by linarith)
  -- the scaled bump
  set v : Fun := (u ^ (2 * s))⁻¹ • bump s l (l + u)
  have hvm : Measurable v := (bump_measurable s l (l + u)).const_smul _
  have hvb (x) : |v x| ≤ ind l (l + u) x := by
    have := bump_le s l (l + u) x
    rw [add_sub_cancel_left] at this
    simp only [v, Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]; exact this
  have hv1 (x) : |v x| ≤ 1 := (hvb x).trans ((le_abs_self _).trans (ind_abs _ _ x))
  obtain ⟨m1, m2, m3, -⟩ := rest_moments hd hfs hn hvm hv1
  have m4 := rest_four hd hfs hn hvm hF0.le hl (by linarith : l ≤ l + u) hr hF hvb (by
    rw [add_sub_cancel_left, hu]; refine h2.trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΛ.le hq0) hn0.le)
  rw [add_sub_cancel_left] at m4
  -- the variance from below
  have hvar : 3 * (μ * κ) / 4 * (u / n) ≤ ∫ X, rest X f v ^ 2 ∂sampling f n := by
    have e1 : μ * (κ * u) ≤ ∫ x, v x ^ 2 ∂law f := by
      have e2 : ∫ x in l..l + u, v x ^ 2 = κ * u := by
        have e3 := bump_integral s (by linarith : l ≤ l + u)
        rw [add_sub_cancel_left] at e3
        simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [intervalIntegral.integral_const_mul, e3]
        have : u ^ (4 * s + 1) = (u ^ (2 * s)) ^ 2 * u := by ring
        rw [this]; field_simp; rfl
      have e4 : pair f (fun x => v x ^ 2) = ∫ x in l..l + u, f x * v x ^ 2 := by
        rw [← pair_ind _ hl (by linarith : l ≤ l + u) hr, pair, pair]
        refine intervalIntegral.integral_congr fun t _ => ?_
        by_cases h : t ∈ Ico l (l + u) <;> simp [ind, h, bump, v]
      rw [law_integral hd hfs, e4, ← e2, ← intervalIntegral.integral_const_mul]
      have hsub : uIcc l (l + u) ⊆ uIcc 0 1 := by
        rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr
      have hvs : Square fun x => v x ^ 2 := MemLp.of_bound (hvm.pow_const 2).aestronglyMeasurable 1
        (.of_forall fun x => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv1 x))
      refine intervalIntegral.integral_mono_on (by linarith) ((hvs.int.mono_set hsub).const_mul _)
        ((Square.mul hfs hvs).mono_set hsub) fun x hx => ?_
      gcongr; exact hfμ x hx
    have e5 : pair f v ^ 2 ≤ (F * u) ^ 2 := by
      have e6 := mass_le hd hfs hl (by linarith : l ≤ l + u) hr hF
      rw [add_sub_cancel_left] at e6
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (le_trans ?_ e6.2) 2
      rw [← law_integral hd hfs, ← law_integral hd hfs, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (Integrable.of_bound (ind_measurable _ _).aestronglyMeasurable 1
        (.of_forall (ind_abs _ _))) (.of_forall hvb)
    rw [m3, mul_div_assoc']
    gcongr
    nlinarith
  -- the largest noise
  obtain ⟨D, hD1, hD2⟩ := exists_nat_pow_near h2 one_lt_two
  have hD0 : (0:ℝ) < 2 ^ D := by positivity
  have hb (i : ℕ) (hi : i < q) : l + i * (2 * s * δ) + 2 * s * δ ≤ l + u := by
    have : (i:ℝ) + 1 ≤ q := by exact_mod_cast hi
    rw [hu]; nlinarith
  have ha (i : ℕ) : l ≤ l + i * (2 * s * δ) := le_add_of_nonneg_right (by positivity)
  have hFi (i : ℕ) (hi : i < q) : ∀ x ∈ Icc (l + i * (2 * s * δ)) (l + i * (2 * s * δ) + 2 * s * δ), f x ≤ F :=
    fun x hx => hF x ⟨(ha i).trans hx.1, hx.2.trans (hb i hi)⟩
  let w : ℕ → (Fin n → ℝ) → ℝ := fun i => walk f F D (l + i * (2 * s * δ)) (2 * s * δ)
  have hw (i : ℕ) (hi : i < q) := walk_four hd hfs hn hF0.le D (hl.trans (ha i)) hΛ.le ((hb i hi).trans hr)
    (hFi i hi) (by rw [mul_div_assoc', le_div_iff₀ hD0]; linarith)
    (by rw [mul_div_assoc', div_le_iff₀ hD0]; rw [pow_succ] at hD2; linarith)
  let Y : (Fin n → ℝ) → ℝ := fun X => ∑ i ∈ Finset.range q, w i X ^ 4
  have hYi : Integrable Y (sampling f n) := integrable_finsetSum _ fun i hi => (hw i (Finset.mem_range.mp hi)).1
  have hY : ∫ X, Y X ∂sampling f n ≤ A * (u / n) ^ 2 / q := by
    simp only [Y]
    rw [integral_finsetSum _ fun i hi => (hw i (Finset.mem_range.mp hi)).1]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => (hw i (Finset.mem_range.mp hi)).2).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, hu]; field_simp; rfl
  have hY0 (X) : 0 ≤ Y X := Finset.sum_nonneg fun i _ => by positivity
  set τ : ℝ := u / (n * √q)
  have hτ : 0 < τ := by positivity
  let g : (Fin n → ℝ) → ℝ := fun X => (c1 * u)⁻¹ * rest X f v ^ 2 - (4 * B * (c1 * u) ^ 2)⁻¹ * rest X f v ^ 4 -
    (c1 * u)⁻¹ * (2 * K ^ 2) * (2⁻¹ * (τ + τ⁻¹ * Y X))
  have i1 := m1.const_mul (c1 * u)⁻¹
  have i2 := m2.const_mul (4 * B * (c1 * u) ^ 2)⁻¹
  have i12 : Integrable (fun X => (c1 * u)⁻¹ * rest X f v ^ 2 - (4 * B * (c1 * u) ^ 2)⁻¹ * rest X f v ^ 4)
    (sampling f n) := i1.sub i2
  have i4 : Integrable (fun X => τ + τ⁻¹ * Y X) (sampling f n) := (integrable_const _).add (hYi.const_mul _)
  have i3 := (i4.const_mul 2⁻¹).const_mul ((c1 * u)⁻¹ * (2 * K ^ 2))
  refine ⟨g, i12.sub i3, ?_, ?_⟩
  · simp only [g]
    rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_add (integrable_const _) (hYi.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have t1 : 3 * (μ * κ) / 4 / (c1 * n) ≤ (c1 * u)⁻¹ * ∫ X, rest X f v ^ 2 ∂sampling f n := by
      calc _ = (c1 * u)⁻¹ * (3 * (μ * κ) / 4 * (u / n)) := by field_simp
        _ ≤ _ := by gcongr
    have t2 : (4 * B * (c1 * u) ^ 2)⁻¹ * ∫ X, rest X f v ^ 4 ∂sampling f n ≤ μ * κ / 4 / (c1 * n) := by
      calc _ ≤ (4 * B * (c1 * u) ^ 2)⁻¹ * (c1 * (μ * κ) * (n * B) * (u / n) ^ 2) := by
            gcongr; exact m4.trans (by gcongr)
        _ = _ := by field_simp
    have t3 : (c1 * u)⁻¹ * (2 * K ^ 2) * (2⁻¹ * (τ + τ⁻¹ * ∫ X, Y X ∂sampling f n)) ≤ μ * κ / 4 / (c1 * n) := by
      have hqq : (q:ℝ) = √q * √q := (Real.mul_self_sqrt (by positivity)).symm
      calc _ ≤ (c1 * u)⁻¹ * (2 * K ^ 2) * (2⁻¹ * (τ + τ⁻¹ * (A * (u / n) ^ 2 / q))) := by gcongr
        _ = (2 * K ^ 2 * (1 + A)) / (2 * c1 * n * √q) := by
            simp only [τ]
            nth_rewrite 3 [hqq]
            field_simp
        _ ≤ (μ * κ * √q / 2) / (2 * c1 * n * √q) := by gcongr
        _ = _ := by field_simp; norm_num
    have t4 : lowConst s μ / n = μ * κ / 4 / (c1 * n) := by
      change μ * κ / (8 * (1 + K) ^ 2) / n = _
      simp only [c1]; field_simp; norm_num
    rw [t4]
    have t5 : 3 * (μ * κ) / 4 / (c1 * n) = 3 * (μ * κ / 4 / (c1 * n)) := by ring
    linarith
  · intro X hX Z V hV hVZ h hh
    set I := ∫ x in l..l + u, (h x - f x) ^ 2
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    set S := √√(Y X)
    have hS2 : S ^ 2 = √(Y X) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hS4 : √(Y X) ≤ 2⁻¹ * (τ + τ⁻¹ * Y X) := by
      have h5 := Real.sq_sqrt (hY0 X)
      have h6 : τ + τ⁻¹ * Y X - 2 * √(Y X) = τ⁻¹ * (τ - √(Y X)) ^ 2 := by
        rw [sub_sq, h5]; field_simp; ring
      have h7 : 0 ≤ τ⁻¹ * (τ - √(Y X)) ^ 2 := by positivity
      linarith
    have hwS (i : ℕ) (hi : i < q) : w i X ≤ S := by
      have h5 : w i X ^ 4 ≤ Y X := Finset.single_le_sum (f := fun i => w i X ^ 4) (fun i _ => by positivity)
        (Finset.mem_range.mpr hi)
      refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
      rw [← pow_mul]; exact h5
    set Q := (c1 * u)⁻¹ * rest X f v ^ 2
    have hQ : g X = Q - Q ^ 2 / (4 * B) - (c1 * u)⁻¹ * (2 * K ^ 2) * (2⁻¹ * (τ + τ⁻¹ * Y X)) := by
      simp only [g, Q]; congr 2; rw [mul_inv, mul_inv]; ring
    rw [hQ]
    have h0 : 0 ≤ (c1 * u)⁻¹ * (2 * K ^ 2) := by positivity
    refine two_cases hB (mul_nonneg h0 (Real.sqrt_nonneg (Y X))) (mul_le_mul_of_nonneg_left hS4 h0) ?_
    refine (window_bound hs hV hVZ hX hh hf hq hl hδ hu hr (S := S) (fun i hi x hx =>
      (le_walk hd hfs D (hl.trans (ha i)) hΛ.le ((hb i hi).trans hr) (hFi i hi) X x hx).trans (hwS i hi)) he).imp
      id fun h5 => ?_
    have h6 : |rest X f v| ≤ (1 + K) * √(u * I) + K * S := by
      rw [rest_smul, abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]; exact h5
    have h7 := sq_two_le h6
    rw [hS2, Real.sq_sqrt (by positivity)] at h7
    calc Q ≤ (c1 * u)⁻¹ * (2 * (1 + K) ^ 2 * (u * I) + 2 * K ^ 2 * √(Y X)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = (c1 * u)⁻¹ * (c1 * u) * I + (c1 * u)⁻¹ * (2 * K ^ 2) * √(Y X) := by simp only [c1]; ring
      _ = _ := by rw [inv_mul_cancel₀ (by positivity), one_mul]

end SplineRule
