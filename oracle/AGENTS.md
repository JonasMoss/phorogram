# Oracle histogram research

The current priority is to clean up and unify the theory. The risk paper
(`note/histograms.tex` and its PDF) is an older draft. Its examples, grid
sizes, pilot choices and organization do not set the research agenda.
Treat them as examples when useful. Leave manuscript revisions for a
specific request.

Check the current notes, open issues and Lean theorem statements when
assessing a claim. Distinguish formal proofs, paper arguments, sketches,
simulations and conjectures. If sources disagree, flag the discrepancy
and check the hypotheses and quantifiers.

## Git commits

Always commit your work locally. Commit each coherent change as soon as
it is ready, including proofs, notes, and verification scripts. During
long investigations, commit working milestones as you go. Before ending
a turn, check Git status and commit any remaining work you produced.

Review the staged diff, run relevant checks, and use a descriptive
commit message. Keep unrelated edits, secrets, and build artifacts out
of your commits. If a check fails or work is incomplete, label the
checkpoint clearly and report what remains. Push only when requested.
