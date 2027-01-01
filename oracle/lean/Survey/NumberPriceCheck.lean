import Survey.NumberPrice

/-! The hypotheses of `Survey.NumberPrice` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/NumberPriceCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

private theorem pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < line x := fun x hx => by unfold line; linarith [hx.1]

example {c : ℝ} (h0 : 0 < c) :=
  number_price line_density (by unfold line; fun_prop) pos line_notUniform h0

/-- Widths (n+1)^(-1/3), a tolerance 1/(n+1), and for every price p fits and a choice of k at that price. -/
example (p : ℝ) : ∃ (d : ∀ n : ℕ, Survey.Fits (((n:ℝ)+1)^(-(1/3):ℝ)) n)
    (K : ∀ n, Sample n → Survey.Numbers (((n:ℝ)+1)^(-(1/3):ℝ))),
    NearFits 1 (fun n => ((n:ℝ)+1)^(-(1/3):ℝ)) (fun n => 1/((n:ℝ)+1)) d ∧
    ∀ n, Minimizes (fun k X => score X (fitted (d n k) X) + p / n * k) (K n) := by
  have hw (n : ℕ) : 0 < ((n:ℝ)+1)^(-(1/3):ℝ) := by positivity
  have hw1 (n : ℕ) : ((n:ℝ)+1)^(-(1/3):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  choose d K h1 h2 using fun n : ℕ => OracleCount.CountCurve.exists_priced n (hw n) (hw1 n)
    (τ := 1/((n:ℝ)+1)) (by positivity) p
  have h3 : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h4 : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ⟨d, K, ⟨?_, fun n => by positivity, ?_, fun n => fits_iff.mpr (h1 n)⟩, fun n => ⟨(h2 n).meas, fun X k => ?_⟩⟩
  · have h5 := h3.rpow_const (p := 1/3) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h5
    refine h5.congr fun n => ?_
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
  · have h5 := h3.mul h4
    rw [mul_zero] at h5
    exact h5.congr fun n => by ring
  · have := (h2 n).best X k
    simp only [fitted, score_hist, div_mul_eq_mul_div]
    exact this

#print axioms number_price
