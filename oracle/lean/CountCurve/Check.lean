import CountCurve.CriticalRegime
import CountCurve.Exists

/-! # Axiom audit for the perfect correction at least widths from order n^(-1/3) -/

open OracleCount OracleCount.CountCurve OracleCount.BinNumber GeneralPilot MeasureTheory Set Filter
open scoped Topology

/-- The definitions, written out. -/
example {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (k : Numbers w) : meanGap f c k =
      ∫ X, ((∫ x in (0:ℝ)..1, (histogram X (cutBins (c k X)) x - f x) ^ 2) -
        (∫ x in (0:ℝ)..1, f x ^ 2) -
        ((∫ x in (0:ℝ)..1, histogram X (cutBins (c k X)) x ^ 2) -
          2 * ((∑ i, histogram X (cutBins (c k X)) (X i)) / n))) ∂sampleLaw f n := rfl

example {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (X : Fin n → ℝ) : hindsight f c X = ⨅ k, listLoss f c k X := rfl

/-- All hypotheses hold together for f = 1/2 + x, w = (n+1)^(-1/4) and τ = 1/(n+1). -/
example : ∃ (w : ℕ → ℝ) (c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : ∀ n, (Fin n → ℝ) → Numbers (w n)), (∀ n, PerfectChoice (fun x => 1/2 + x) (c n) (K n)) ∧
    Tendsto (fun n => (∫ X, listLoss (fun x => 1/2 + x) (c n) (K n X) X
        ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 1) := by
  let w : ℕ → ℝ := fun n => ((n:ℝ)+1)^(-(1/4):ℝ)
  have h0 (n : ℕ) : (0:ℝ) < n+1 := by positivity
  have hw (n) : 0 < w n := Real.rpow_pos_of_pos (h0 n) _
  have hw1 (n) : w n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hw0 : Tendsto w atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp hn
  choose c K hc hK using fun n => exists_perfect (fun x => 1/2 + x) n (hw n) (hw1 n)
    (τ := 1/((n:ℝ)+1)) (by positivity)
  refine ⟨w, c, K, hK, perfect_wide linear_density.1 linear_density.2 hw hw0 ?_
    (fun n => by positivity) ?_ hc hK⟩
  · have h1 : Tendsto (fun n : ℕ => (1/2:ℝ) * (n:ℝ)^(1/12:ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have p : (0:ℝ) < n := by exact_mod_cast hn1
    have p1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have e : (n:ℝ)^(1/12:ℝ) = (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(-(1/4):ℝ) := by
      rw [← Real.rpow_add p]; norm_num
    have e2 : (1/2:ℝ) * (n:ℝ)^(-(1/4):ℝ) ≤ w n := by
      have h2 : (2*(n:ℝ))^(-(1/4):ℝ) ≤ w n :=
        Real.rpow_le_rpow_of_nonpos (h0 n) (by linarith) (by norm_num)
      refine le_trans ?_ h2
      rw [Real.mul_rpow (by norm_num) p.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (1/2:ℝ) = (2:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [e]
    calc _ = (n:ℝ)^(1/3:ℝ) * ((1/2:ℝ) * (n:ℝ)^(-(1/4):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
  · refine squeeze_zero (fun n => by have := hw n; positivity) (fun n => ?_) hw0
    have := hw n
    rw [mul_one_div, div_le_iff₀ (h0 n)]
    linarith [mul_comm (n:ℝ) (w n)]

#check @perfect_wide
#check @ratio_critical

#print axioms perfect_wide
#print axioms exists_perfect
#print axioms linear_density
#print axioms ratio_wide
#print axioms ratio_critical
