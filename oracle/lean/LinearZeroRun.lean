import LinearZero

/-! Small executable regression checks. The rational sample has optimal
counts one and two. Both routes must survive the finite generator. -/

open LinearZero

private def tie : Fin 2 → ℚ := ![1/5, 7/12]

private def witnesses : Bool :=
  let E := Scan.Q.edges tie
  decide (((0,0),(1,2),[]) ∈ E ∧ ((0,0),(7/12,1),[]) ∈ E ∧ ((7/12,1),(1,2),[]) ∈ E)

#guard witnesses

/-! Equal masses with squared heights 81/16 and 49/16 give widths
2/9 and 2/7. Only their total is passed to the bisection. -/

private def run : Approx.Data 2 where
  p := fun _ => 1/2
  c := ![2,0]
  mass := by intro i; norm_num
  offset := by intro i; fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

private def accurate (b : ℕ) : Bool :=
  let w := run.widths b (32/63)
  let δ := 4 / Approx.Data.scale 2 b
  decide (|w 0 - 2/9| ≤ δ ∧ |w 1 - 2/7| ≤ δ ∧ |w 0 + w 1 - 32/63| ≤ δ)

#guard accurate 0 && accurate 24 && accurate 80
