# ![Phorogram](assets/phorogram.png)

Four projects on density estimation share a [reference library](literature/README.md) and a Lean workspace.

| Project | Question | Start here |
| --- | --- | --- |
| [Splines](splines/README.md) | How does the choice of approximation family determine the number and density of knots? | [Knot allocation manuscript](splines/paper/main.pdf) |
| [Oracle](oracle/README.md) | How do histogram risk and bin counts change when the partition can depend on the sample? | [Before and after sampling](oracle/note/histograms.pdf) · [Entries by topic](oracle/README.md#entries) · [Bin counts](oracle/note/count-growth.pdf) · [Pseudo-regular histograms](oracle/note/pseudo-regular.pdf) |
| [Forest](forest/README.md) | How should we randomize and average irregular histograms, including at the ends? | [Forests of irregular histograms](forest/notes/forests.md) |
| [Cantor](cantor/README.md) | How well can translated Cantor staircases approximate a smooth density? | [Research notebook](cantor/notes/cantor-histograms.md) |

The notes are being cleaned up, see the [plan](CONSOLIDATION.md).
Open questions, and what we mean to do about each, are in [Open threads](THREADS.md).
Work that was stopped halfway is listed in [Handoffs](HANDOFFS.md).

## Working directories

Run simulation commands from the project containing the script. For example, run
`Rscript sim/spline_knots_check.R` from `splines/`. The oracle comparisons
load estimators from the adjacent spline project. Keep both directories together.

Compile manuscripts from `splines/paper/` or `oracle/note/`. Run Lake from
the repository root. See the [spline proof guide](splines/LEAN.md) and
[oracle proof guide](oracle/COUNT-LEAN.md) for targets and checks.

[Research tasks](todo.md) records progress across projects. Local reference
PDFs, draft archives, temporary downloads and build caches stay outside Git.

The [title screen](assets/logo.cjs) uses the [Colodore C64 palette](https://lospec.com/palette-list/colodore).
Rebuild it with `node assets/logo.cjs`.
