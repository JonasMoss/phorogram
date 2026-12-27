# Oracle histogram research

Read the [repository instructions](../AGENTS.md) first. The current
priority is to consolidate the notes, see the
[clean-up plan](../CONSOLIDATION.md) and the [ledger](ledger.tsv) of all notes.

The risk paper (`note/histograms.tex` and its PDF) is an older draft. Its
examples, grid sizes, pilot choices and organization do not set the agenda.
Leave manuscript revisions for a specific request.

Check the current notes, open issues and Lean theorem statements when
assessing a claim. Distinguish formal proofs, paper arguments, sketches,
simulations and conjectures. If sources disagree, flag the discrepancy
and check the hypotheses and quantifiers.

## Git commits

Commit each coherent change as soon as it is ready and push your branch
after every commit, including proofs, notes, and verification scripts. During
long investigations, commit working milestones as you go. Before ending
a turn, check Git status and commit any remaining work you produced.

Review the staged diff, run relevant checks, and use a descriptive
commit message. Keep unrelated edits, secrets, and build artifacts out
of your commits. If a check fails or work is incomplete, label the
checkpoint clearly and report what remains. For pushing, follow the
[general rules](../AGENTS.md#committing-and-pushing).
