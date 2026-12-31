import WidthLog
import Penalised.Homogeneous

/-! Checks for the order of the best constant at widths of order n^(-1/3). Run with
`lake env lean oracle/lean/WidthLogCheck.lean`. -/
open OracleCount OracleCount.Penalised OracleCount.WidthLog

/-- The linear density 1/2 + x meets both hypotheses. -/
example : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
    b*(steep density*Real.log (Real.exp 1*rough density^(1/3:ℝ)/steep density)^(2/3:ℝ)) ≤
      bestMise density ∧
    bestMise density ≤
      B*(steep density*Real.log (Real.exp 1*rough density^(1/3:ℝ)/steep density)^(2/3:ℝ)) := by
  obtain ⟨b,B,hb,hB,h⟩ := bestMise_order
  exact ⟨b,B,hb,hB,h density density_h1
    ⟨0,by norm_num,1,by norm_num,by norm_num [density]⟩⟩

#check @bestMise_order
#check @order_lower
#check @order_upper
#print axioms bestMise_order
#print axioms order_lower
#print axioms order_upper
