module

public import MenuStrict.Strict

/-! # More split fractions always help

Let S be a proper subset of a finite set T of split fractions in (0,1), S nonempty.

* `strict_risk`: in the white noise model the risk with T is below that with S by a constant κ > 0
  at all large scales.
* `strict_profile`: the same for the periodic limit profiles, at every phase.
* `strict_price`: for every density in H¹[0,1] that is not uniform, the exact risk of the recursive
  oracle with T is eventually below that with S by at least κ J(f), and κ depends on S and T alone.
* `strict_constant`: if the log-steps of S are dense, both have a limit constant, and that of T is
  smaller.

The proof: S cannot make a certain partition of four bins that a fraction p outside S can make
(`miss`). In a block where the noise is flat, one of finitely many paths forces that partition
(`gain`). By a Gaussian shift this has positive probability in every block (`block_prob`), and the
gains add up when p is allowed in one block after the other (`strict_risk`). -/
