# Empirical process bounds in Lean

Excerpts of two libraries, reduced to the declarations used for KMT and DKW.

**KMT.** `ProbabilityTheory.tusnady_empirical_bridge_coupling` couples iid uniforms with
Brownian bridges so that the empirical process of $n$ observations is within
$(A\log n+x)/\sqrt n$ of the bridge at all rational times, except with probability at most
$Ke^{-cx}$ (Komlós, Major and Tusnády 1975, Theorem 3).

**DKW.** `ProbabilityTheory.two_sided_dkw_general` proves the sharp two-sided
Dvoretzky–Kiefer–Wolfowitz–Massart inequality for iid real random variables, including
atoms. [Penalised/DKW.lean](../../oracle/lean/Penalised/DKW.lean) uses it to control
a measurable envelope of discrepancies for strict-left cuts and half-open bins.
The theorem is in `DvoretzkyKieferWolfowitzExt`. This route avoids the larger
Birnbaum–Tingey development in the similarly named file without the Ext suffix.

| Source | Pinned commit | Modules | Lines |
|---|---|--:|--:|
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib` | `34b8ab7b22fb242b9f2c1223dc133ab3a39783ef` | 19 | 11,186 |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), `TauCeti` | `8da081f38942c3b2b4930ac863f772106d6ef9d8` (v4.37.0) | 55 | 5,278 |

The KMT source closure has 1,207 modules. The combined closure has 1,213.
Both sources are under the Apache
License 2.0, see [LICENSE](LICENSE). Each file keeps its copyright header where it had one and
says that it was modified.

**Changes.** Unused declarations and modules are gone, and so are the module docstrings,
because they describe the full files. Imports of a dropped module are replaced by the imports it
passed on. No proof and no statement was edited. Both libraries were written largely by AI
systems, so read the statement, not only the name.

**Checks.** The unmodified sources build with Lean and Mathlib 4.37.1 (upstream uses 4.37.0),
with each library's own options. There and here the KMT theorem has the same statement and uses only
`propext`, `Classical.choice` and `Quot.sound`. The line is in
[HaarRiskCheck.lean](../../oracle/lean/HaarRiskCheck.lean). The bridge to this repository is
[PaperKmt.lean](../../oracle/lean/HaarRisk/PaperKmt.lean).

The DKW adapter built against the pinned full sources and the extracted subset.
In the repository, `#print axioms` on `ProbabilityTheory.two_sided_dkw_general` and the
histogram theorems `dkw`, `dkw_intervals` and `discrepancy_second` gives only
`propext`, `Classical.choice` and `Quot.sound`.

## Regenerate

Check out both repositories at the commits above. Make a Lake project with Mathlib v4.37.1 and
the two libraries, with the options of `PaperLib` in our [lakefile](../../lakefile.toml) and
none for `TauCeti`. Build the three root modules below, then run the following in that project.

    M=PaperLib.Probability.Concentration.TusnadyDyadicCoupling
    D=PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitzExt
    E=PaperLib.Statistics.Nonparametric.EmpiricalCdf
    lake build "$M" "$D" "$E"
    lake env lean --run tools/Used.lean "$M" ProbabilityTheory.tusnady_empirical_bridge_coupling used.tsv PaperLib TauCeti
    collect() {
        lake env lean --run tools/Used.lean "$1" "$2" extra.tsv PaperLib TauCeti &&
            cat extra.tsv >> used.tsv
    }
    collect "$D" ProbabilityTheory.two_sided_dkw_general
    collect "$D" MeasureTheory.Measure.leftLim_cdf
    collect "$E" TauCeti.Probability.empiricalMeasureOfFintype_apply
    for name in empiricalCdfOfFintype_apply empiricalCdfOfFintype_def \
        kolmogorovSmirnovDist_nonneg kolmogorovSmirnovDist_le_one \
        abs_cdf_sub_le_kolmogorovSmirnovDist \
        measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype
    do
        collect "$E" "ProbabilityTheory.$name"
    done
    python3 tools/slice.py FORMAL_PAPERS TAUCETI used.tsv OUT "$D" "$E"

`Used.lean` lists the declarations that the proof term uses. `slice.py` keeps the pieces of
source that contain them. A lemma that leaves no trace in a proof term would be missed, and the
build would then fail. This did not happen. [manifest.tsv](manifest.tsv) has, for each module,
the declarations kept, the declarations in the original, and the lines.
