import DropCuts.Main

/-! # Examples and axioms for dropping cuts -/
open OracleCount OracleCount.DropCuts Penalised.Local MeasureTheory Filter Topology SharpRisk
noncomputable section

/-- An exact fit exists for every path, for example on [0,2) with bins of width at least 1 and price 1. -/
example (W : Path) : ∃ l, IsFit 1 1 2 W l := exists_fit one_pos (by norm_num) 1 W

/-- The least width 1/2 for bins and the path 0. Dropping the middle cut of two bins of width 1 is allowed. -/
example : Drops 2 [(0,1),(1,2)] [(0,2)] := .single (by norm_num) ⟨(1,2),by simp,rfl⟩

/-- Half the critical price Λ = 2 log(1/d). For some width the statement holds with the error 1/100, there
are fits, and they are bounded by one integrable function. -/
example : ∃ d > 0, ∃ p > 0, ∃ L > 0, ∃ G : Path → ℝ, Integrable G wiener ∧ ∫ W, G W ∂wiener ≤ 1/100 ∧
    ∀ W, ∃ l, IsFit d p L W l ∧ |dropRisk L W l/L-sharpC| ≤ G W := by
  obtain ⟨d,h,hd0,hd1⟩ := ((drop_ratio (ρ := 1/2) (by norm_num) le_rfl (show (0:ℝ) < 1/100 by norm_num)).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  obtain ⟨L,⟨G,h1,h2,h3⟩,hL⟩ := (h.and (eventually_ge_atTop d)).exists
  have hp : 0 < Real.log (1/d) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hd0).mpr hd1)
  refine ⟨d,hd0,1/2*(2*Real.log (1/d)),by positivity,L,hd0.trans_le hL,G,h1,h2,fun W => ?_⟩
  obtain ⟨l,hl⟩ := exists_fit hd0 hL (1/2*(2*Real.log (1/d))) W
  exact ⟨l,hl,h3 W l hl⟩

#print axioms IsFit.cut_in
#print axioms drop_l1
#print axioms drop_cuts
#print axioms drop_cuts_prob
#print axioms drop_ratio
