module

public import LineSteps.Count
public import LineSteps.Example

/-! # Step densities on the whole line

* `Merge`: merging bins where the density is constant, and counting the bins that remain.
* `Count`: for k adjacent constant pieces and zero outside, `step_line_count` gives an attainable
  count of at most 2k+1 for every sample in the closed support.
* `Example`: two pieces and four observations with smallest count 4, so 2k-1 fails on the line.

Whether 2k+1 can be lowered to 2k is not settled here. -/
