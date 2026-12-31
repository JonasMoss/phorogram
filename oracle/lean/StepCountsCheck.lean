import StepCounts

/-! Axiom audit for the step-density counts. -/

#print axioms OracleCount.step_thin
#print axioms OracleCount.step_oracle_count
#print axioms OracleCount.uniform_greatest
#print axioms OracleCount.meet_counts
#print axioms OracleCount.uniform_oracle_law
#print axioms OracleCount.uniform_oracle_tail
#print axioms OracleCount.uniform_oracle_birthday
#print axioms OracleCount.uniform_oracle_mean
#print axioms OracleCount.uniform_oracle_second
#print axioms OracleCount.uniform_oracle_variance
#print axioms OracleCount.ramanujanQ_tendsto
#print axioms OracleCount.uniform_oracle_mean_tendsto
#print axioms OracleCount.uniform_oracle_variance_tendsto
#check @OracleCount.step_thin
#check @OracleCount.step_oracle_count
#check @OracleCount.uniform_greatest
#check @OracleCount.uniform_oracle_law
#check @OracleCount.uniform_oracle_tail
#check @OracleCount.uniform_oracle_mean
#check @OracleCount.uniform_oracle_second
#check @OracleCount.uniform_oracle_variance
#check @OracleCount.ramanujanQ_tendsto
#check @OracleCount.uniform_oracle_mean_tendsto
#check @OracleCount.uniform_oracle_variance_tendsto

/-! Bins are trees. -/

#print axioms OracleCount.rooted_card
#print axioms OracleCount.exists_finest
#print axioms OracleCount.finest_ae
#print axioms OracleCount.finest_greatest
#print axioms OracleCount.bins_are_trees
#print axioms OracleCount.bins_law
#print axioms OracleCount.bins_count_trees
#print axioms OracleCount.first_bin_law
#print axioms OracleCount.first_bin_borel
#check @OracleCount.bins_are_trees
#check @OracleCount.bins_law
#check @OracleCount.bins_count_trees
#check @OracleCount.first_bin_borel

/-- Three observations: a bin with two and then a bin with one, with probability 6/27. Of the 27 maps
12 have such trees, and half of the orders put the larger tree first. -/
example : (OracleCount.iidLaw OracleCount.uniformLaw 3).real {X | ∃ B,
    OracleCount.IsFinest OracleCount.flat X B ∧ OracleCount.HasContents X B ![2, 1]} = 6/27 := by
  rw [OracleCount.bins_law (by norm_num) (by decide) (by decide)]
  norm_num [Fin.prod_univ_two, Nat.factorial]
