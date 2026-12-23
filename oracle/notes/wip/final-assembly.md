# S11 and S12 (Theorems 1, 2 and 3 (b)): finished

Files in `lean/AlmostSure`, in order of import:

| File | Content |
|---|---|
| `FinalKind` | bins with an up-crossing in a set Z and gap in (α,β]: shifts, measurability, `isCount_kind`, `isCount_size` |
| `FinalBins` | bins and up-crossings of full partitions (`kind_card`), sums over blocks |
| `FinalUps` | `weight_ae`, `kind_ae` from Theorem U, and Theorem 3 (b), `ups_ae` |
| `FinalContents` | `size_ae`, `shares_summable`, `shares_of_completion` |
| `FinalWindows` | the count `winCount` for windows chosen after the sample |
| `FinalRobust` | `windows_ae`, `interval_ae` |
| `FinalDeficit`, `FinalPath` | `PathClose`, `near_excess_path`, `deficit_ae` |
| `FinalMain` | Theorems 1 and 2 |
| `FinalSpline` | `spline_pathClose`, `cvSpline_ae` |

## Measurability of the kind of a bin

Let e = [l,r) have N observations and length w, and Y(x) = N[l,x) - N(x-l)/w. For fixed l, r and N = m the condition Y(x) ∈ (α,β] with N[l,x) = j says that x lies in a Borel set S ⊂ [l,r). So it is enough that the event R, some observation x ∈ S has N[l,x) = j, is measurable for the counts in the block. Let u = 1/(M+1) and y_k = min(l+ku, r). R holds if and only if for all large M there is k with N[l,y_k) = j and N(S ∩ [l+ku, l+(k+1)u)) > 0.

* *Forward.* For large M different observations have distance more than u. If x lies in the cell k, then no observation lies in [y_k,x), so N[l,y_k) = N[l,x) = j.
* *Backward.* Take one such M. An observation x of S in the cell k has no observation in [y_k,x), so N[l,x) = j.

## The count A_J of S12 satisfies `IsCount`

This count replaces Σ_j (S_j - λT)^+. Let 𝒮 run over the sets of grid windows, a_S(b) ∈ {0,1} say that the bin b has an up-crossing in the windows of S, and A_J(P) = max over S of ( Σ_{b∈P} a_S(b) - λT|S| ), λ ≥ 0.

* *Empty.* A_J(∅) = max_S(-λT|S|) = 0, attained at the empty set.
* *Lipschitz.* For each S the sum changes by at most #(P△P'). The prices cancel. A maximum keeps the bound.
* *Shift.* For given data and P each S has some δ_S > 0. The smallest of finitely many works for the maximum.
* *Measurable.* For fixed P each sum is measurable for the counts in the block, and so is the maximum of finitely many.

The use of A_J is in section 9 of [almost-sure-lean.md](../almost-sure-lean.md).

## Open

For the cross-validated spline the limit n^{2/3}‖ĝ_n - f‖² → 0 is known in mean and in probability, without a rate. Theorem 2 needs it almost surely.
