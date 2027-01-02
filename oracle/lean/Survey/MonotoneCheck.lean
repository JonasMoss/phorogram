import Survey.Monotone

/-! The hypotheses of `Survey.Monotone` hold for the density ½ + x, which increases, and the axioms. Run with
`lake env lean oracle/lean/Survey/MonotoneCheck.lean`. -/

open MeasureTheory Set Filter Survey

theorem line_monotone : MonotoneOn line (Icc 0 1) := fun x _ y _ h => by unfold line; linarith

/-- For ½ + x a demand for increasing histograms costs the oracle nothing. -/
example {n : ℕ} (X : Sample n) : best (increasing partitions X) line X = oracle line X :=
  (monotone_free joins_partitions subset_rfl line X).1 line_monotone

/-- The same with at most K bins. -/
example {n : ℕ} (K : ℕ) (X : Sample n) : best (increasing (atMost K) X) line X = best (atMost K) line X :=
  (monotone_free (joins_atMost K) (fun _ h => h.1) line X).1 line_monotone

/-- A function that decreases. -/
example {n : ℕ} (X : Sample n) : best (decreasing partitions X) (fun x => -x) X = best partitions (fun x => -x) X :=
  (monotone_free joins_partitions subset_rfl _ X).2 fun _ _ _ _ h => neg_le_neg h

example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ (∀ n X, IsMonotone X (B n X)) ∧
    HasRisk line (fun n X => loss line (hist X (B n X))) (C * J line) := by
  obtain ⟨B, h1, h2, h3⟩ := monotone_rule
  exact ⟨B, h1, h2, (h3 line line_density (.inl line_monotone)).1⟩

#print axioms closest_monotone
#print axioms monotone_free
#print axioms monotone_rule
