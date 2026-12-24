# The Komlós–Major–Tusnády theorem

Excerpts of two libraries, reduced to what the proof of one theorem uses:
`ProbabilityTheory.tusnady_empirical_bridge_coupling`. It couples iid uniforms with
Brownian bridges so that the empirical process of $n$ observations is within
$(A\log n+x)/\sqrt n$ of the bridge at all rational times, except with probability at most
$Ke^{-cx}$ (Komlós, Major and Tusnády 1975, Theorem 3).

| Source | Pinned commit | Modules | Lines |
|---|---|--:|--:|
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib` | `34b8ab7b22fb242b9f2c1223dc133ab3a39783ef` | 17 | 9,842 |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), `TauCeti` | `8da081f38942c3b2b4930ac863f772106d6ef9d8` (v4.37.0) | 53 | 5,060 |

The full import closure of the theorem has 1,207 modules. Both sources are under the Apache
License 2.0, see [LICENSE](LICENSE). Each file keeps its copyright header where it had one and
says that it was modified.

**Changes.** Unused declarations and modules are gone, and so are the module docstrings,
because they describe the full files. Imports of a dropped module are replaced by the imports it
passed on. No proof and no statement was edited. Both libraries were written largely by AI
systems, so read the statement, not only the name.

**Checks.** The unmodified sources build with Lean and Mathlib 4.37.1 (upstream uses 4.37.0),
with each library's own options. There and here the theorem has the same statement and uses only
`propext`, `Classical.choice` and `Quot.sound`. The line is in
[HaarRiskCheck.lean](../../oracle/lean/HaarRiskCheck.lean). The bridge to this repository is
[PaperKmt.lean](../../oracle/lean/HaarRisk/PaperKmt.lean).

## Regenerate

Check out both repositories at the commits above. Make a Lake project with Mathlib v4.37.1 and
the two libraries, with the options of `PaperLib` in our [lakefile](../../lakefile.toml) and
none for `TauCeti`. Build the module below. This takes about 25 minutes on four shared cores.
Then

    M=PaperLib.Probability.Concentration.TusnadyDyadicCoupling
    lake env lean --run tools/Used.lean $M ProbabilityTheory.tusnady_empirical_bridge_coupling used.tsv PaperLib TauCeti
    python3 tools/slice.py FORMAL_PAPERS TAUCETI used.tsv OUT

`Used.lean` lists the declarations that the proof term uses. `slice.py` keeps the pieces of
source that contain them. A lemma that leaves no trace in a proof term would be missed, and the
build would then fail. This did not happen. [manifest.tsv](manifest.tsv) has, for each module,
the declarations kept, the declarations in the original, and the lines.
