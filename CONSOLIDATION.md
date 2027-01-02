# Consolidation

**Status: approved by Jonas on 27 December 2026.** Step 1 is done. The pilot entry of
step 2, [`width-and-price`](oracle/entries/width-and-price.md), is written and its absorbed notes are deleted.
Step 3 has drafts of [`oracle-loss`](oracle/entries/oracle-loss.md) and
[`attainment`](oracle/entries/attainment.md) awaiting review by Jonas, and so has
[`bin-number`](oracle/entries/bin-number.md), split from the pilot entry. From step 4,
[`greedy`](oracle/entries/greedy.md), [`fitted-trees`](oracle/entries/fitted-trees.md), [`taut-string`](oracle/entries/taut-string.md), [`freedom`](oracle/entries/freedom.md) and [`regular`](oracle/entries/regular.md) have
drafts too. Most source notes remain in place, as written proofs.
On 31 December 2026 agents added an entry that was not in the approved list, [`fixed-bins`](oracle/entries/fixed-bins.md), on a fixed number of fitted bins. It awaits review by Jonas. So does [`roughness`](oracle/entries/roughness.md), from 1 January 2027, which Jonas asked for.
Step 5 has a draft of [`best-partition`](oracle/entries/best-partition.md). Its notes have been sorted, and the written proofs stay.
The step "absorb and delete" is done for all entries (31 December 2026). No row of the ledger is waiting to be absorbed or retired. Plans, handoffs and
Lean contracts that had been carried out are deleted, and the [front page of the oracle project](oracle/README.md) lists the entries.
On 31 December 2026 agents started on the entries that are missing, on `Survey.lean`, on one notation for all entries, and on a [proposal](oracle/simplify/natural-length.md) for the outline of the survey.
Step 6 has begun. The [survey](oracle/survey.md) has its opening and all eight sections, which await review by Jonas.

**Goal.** One readable entry per topic, then one survey over histogram results
that refers to Lean for proofs. No new series of papers.

## What we have

On 31 December 2026 `oracle/notes` has 361 notes with about 1.5 million words. There are 157 files of
referee reports and 133 Lean libraries. The proofs are in better shape than the text around them.
Four things needed repair first:

| Problem | Repair |
|---|---|
| Seven notes were cited but not in git, among them `width-optimal-price.md`, `h1-fixed-width.md` and `global-risk.md` | Six were found in the workspace of another agent, with 28 more notes, and are now on `main`. `exact-pruning-lean.md` is still missing |
| `origin/work` had 13 commits on CART that were not on `main` | Merged, after a build of `HaarRisk.CartTwo` and a run of `CartCheck` |
| 37 `PENALISED-*` pages are not linked from any overview | All are deleted. The content is in `width-and-price`, and for the six on the critical window in [critical-geometry.md](oracle/notes/critical-geometry.md#the-estimates-in-lean) |
| `price-per-bin.md`, `least-squares-count.md` and `adaptive-splitting.md` called results open that Lean has for samples | Corrected. Issue 12 is not |

## The entries

One Markdown file each in `oracle/entries/`. *Notes* counts the files in
`oracle/notes`, `oracle/note` and the top of `oracle` that the ledger assigns to the entry (31 December 2026). The first three carry the main story.

| Entry | Question it answers | Notes |
|---|---|--:|
| `oracle-loss` | What does the best partition for the sample gain, and with how many bins, knots or allowed edges? | 21 |
| `width-and-price` | What does fitting to the data itself cost, given a least width and a price per bin? | 57 |
| `bin-number` | How should AIC be corrected to choose the number of fitted bins? Split from `width-and-price` | 4 |
| `fixed-bins` | With a fixed number of bins, how far are the fitted cuts and heights from the best ones? Added by agents, not in the list that Jonas approved | 16 |
| `attainment` | When does a rule computed from the sample match the oracle? | 33 |
| `regular` | Choosing the width and origin of a regular grid after seeing the sample | 14 |
| `freedom` | How much freedom does hindsight need? Limits on information, on changes of bin width and on the allowed cuts, with the best pruning. Holds the planned entries `split-trees`, `information` and `runs` | 32 |
| `greedy` | Greedy splitting when the density is known | 30 |
| `fitted-trees` | CART and penalized trees, grown from the data | 53 |
| `taut-string` | A data-driven tree without a price per bin | 10 |
| `best-partition` | What does the best partition look like, and how random is it? The number of bins and their contents, normal limits, ties, and edges on a grid. Replaces the planned `bin-counts`, `fluctuations` and `grid-counts` | 112 |

Another 16 files are project pages and older manuscripts. The seven notes on
computing the ramp oracle stay parked. Splines, forests and Cantor histograms are
already separate projects. The [pseudo-regular paper](oracle/note/pseudo-regular.pdf) and the
[table of selectors](oracle/notes/regular-results.md) stay as they are, behind the entries `freedom` and `regular`.

A front page, `oracle/README.md`, connects the entries by one idea. The loss is
bias plus noise, and the training score is roughly bias minus noise. A larger family
of partitions helps the oracle avoid noise and helps a raw fit find it.

## What happens to the old notes

The ledger gives every note one entry and one role. The provisional roles
`base`, `absorb`, `retire` and `wip` are no longer in use.

| Role | Meaning |
|---|---|
| `entry` | The entry itself |
| `proof` | Stays where it is, as the written proof. The entry links to it |
| `keep` | Project page, data, code or an older text that stays |
| `deleted` | Gone. The last column of the ledger, `destination`, names the file and section that has the content. If it is empty, the entry in the first column has it |

Proof notes keep their paths, because Lean comments cite them. Before the first
deletion we tag commit `ab53043` as `before-consolidation`, so everything can be found.
A deleted note keeps its ledger row, with the role `deleted`, and the row names the entry that has the content.
To read one, use `git show ab53043:oracle/PENALISED-EDGE-LEAN.md`.
The notes deleted on 1 January 2027 are in commit `cfc6952c`. The [second audit](oracle/reviews/notes-audit-2.md) lists them,
says what each remaining note is for, and which can go next.
Referee reports are left alone.

## Order of work

1. **Repair.** The table at the top, plus the example for `Model` below.
2. **Pilot entry: `width-and-price`.** It is the worst case, with 96 notes. If the
   format works here, it works everywhere. Stop for a review by Jonas.
3. **The main story.** `oracle-loss`, `attainment`, then the new front page.
4. **Trees and limited oracles.** `freedom`, `regular`, `greedy`, `fitted-trees`, `taut-string`.
5. **Counts.** `best-partition`, one entry for the three that were planned. Mostly in good order, and
   last because it matters least for the main story.
6. **Survey.**

Run [`check_entries.py`](oracle/check_entries.py) with each entry. It checks that links resolve, that cited
Lean names exist, and that each note has a row in the ledger.

## The survey

Working title: *What can a histogram gain from its bins?*

**The question behind it: who picks the bins, and from which list of partitions?** Jonas chose this on 1 January 2027.
The argument is in [the proposal](oracle/simplify/natural-length.md#verdict). The natural length gives the coordinates.

| Section | Holds | Main entries |
|:--|:--|:--|
| 1. The natural length | the local model, one formula, what other losses change | [oracle-loss](oracle/entries/oracle-loss.md) |
| 2. The oracle before the data | bins fixed before the data: Scott, Kogure, few bins | [oracle-loss](oracle/entries/oracle-loss.md), [regular](oracle/entries/regular.md) |
| 3. The oracle after the data | the least loss, then the price of each limit: bins, edges, lists | [oracle-loss](oracle/entries/oracle-loss.md), [freedom](oracle/entries/freedom.md), [greedy](oracle/entries/greedy.md) |
| 4. A pilot picks | matching the oracle from the sample | [attainment](oracle/entries/attainment.md) |
| 5. The fit picks | width, price, number of bins, trees, greedy cuts, the taut string | [width-and-price](oracle/entries/width-and-price.md), [bin-number](oracle/entries/bin-number.md), [fitted-trees](oracle/entries/fitted-trees.md), [taut-string](oracle/entries/taut-string.md) |
| 6. Picking among few | equal bins and AIC at second order, a fixed number of bins | [regular](oracle/entries/regular.md), [fixed-bins](oracle/entries/fixed-bins.md) |
| 7. What the best histogram looks like | sizes, contents, grids, fluctuations | [best-partition](oracle/entries/best-partition.md) |
| 8. Rough densities | jumps and poles, a simple rule, rates for classes | [roughness](oracle/entries/roughness.md) |
| 9. Where the picture ends | tails, weak trends, extreme widths, what squared error leaves out, open problems | all |

Each result of ours gets its status, and a link to the Lean declaration at a fixed
commit. Results of others get a precise citation.

Two things decide whether readers can trust it:

* **One place for the statements.** [oracle/lean/Survey](oracle/lean/Survey/README.md) restates
  the main theorems in one vocabulary, gives an example density, and prints the axioms.
  A human reads this folder instead of the libraries. No human has read it yet.
* **The literature.** This is the weakest part now. Several notes say that the search
  was limited to arXiv or that sources were not opened
  ([issue 3](https://github.com/JonasMoss/phorogram/issues/3)).

The [sharp deterministic price](oracle/notes/critical-optimum.md) in
[width and price](oracle/entries/width-and-price.md) is **Lean**.
[SlopeSumOptimal.sharp](oracle/lean/Penalised/FastSlopeSumOptimal.lean)
includes the stochastic estimates for expected loss.

## Stragglers

All open threads are in [THREADS.md](THREADS.md), each with a verdict. An entry does not wait for them. It lists
those marked *State as open* and *Freeze*.

## Decisions

By Jonas, 27 December 2026:

1. The list of entries stands. `regular` stays an entry of its own.
2. The missing notes were first presumed lost. Most were found the same day.
3. Absorbed and retired notes may be deleted once the repository is tagged
   `before-consolidation` and the ledger says where the content went.
