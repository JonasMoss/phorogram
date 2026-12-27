# Consolidation

**Status: approved by Jonas on 27 December 2026.** Step 1 is done. The pilot entry of
step 2 is [written](oracle/entries/width-and-price.md) and waits for a review by Jonas.
No note has been deleted, and no other entry should be started before the review.

**Goal.** One readable entry per topic, then one survey over histogram results
that refers to Lean for proofs. No new series of papers.

## What we have

The oracle project has 384 notes and drafts with about a million words, 144 files of
referee reports, and 77 Lean libraries. The proofs are in better shape than the text around them.
Four things needed repair first:

| Problem | Repair |
|---|---|
| Six notes were cited but not in git: `width-optimal-price.md`, `h1-fixed-width.md`, `power-penalties.md`, `PENALISED-LEAN.md`, and in issue 12 `global-risk.md`, `homogeneous-gap.md` | Presumed lost. Links in the repository now go to the entry, where the results are restated from Lean. Issue 12 still names the last two |
| `origin/work` had 13 commits on CART that were not on `main` | Merged, after a build of `HaarRisk.CartTwo` and a run of `CartCheck` |
| 37 `PENALISED-*` pages are not linked from any overview | Folded into `width-and-price`. Delete after the review |
| `price-per-bin.md`, `least-squares-count.md` and `adaptive-splitting.md` called results open that Lean has for samples | Corrected. Issue 12 is not |

## The entries

One Markdown file each in `oracle/entries/`. *Notes* counts what the ledger
assigns to the entry. The first three carry the main story.

| Entry | Question it answers | Notes |
|---|---|--:|
| `oracle-loss` | What does the best partition for the sample gain, and with how many bins, knots or allowed edges? | 32 |
| `width-and-price` | What does fitting to the data itself cost, given a least width and a price per bin? | 62 |
| `attainment` | When does a rule computed from the sample match the oracle? | 39 |
| `regular` | Choosing the width and origin of a regular grid after seeing the sample | 15 |
| `runs` | Few changes of bin width | 10 |
| `split-trees` | Halving, Kakutani and finite menus of cuts, with the best pruning | 14 |
| `information` | How much must the partition learn about the sample? | 9 |
| `greedy` | Greedy splitting when the density is known | 31 |
| `fitted-trees` | CART and penalized trees, grown from the data | 16 |
| `taut-string` | A data-driven tree without a price per bin | 6 |
| `bin-counts` | How many bins the oracle has, and what is in them | 47 |
| `fluctuations` | Variance, normal limits, ties and uniqueness | 28 |
| `grid-counts` | The number of bins when edges lie on a grid | 49 |

Another 22 files are project pages and older manuscripts. The four notes on
computing the ramp oracle stay parked. Splines, forests and Cantor histograms are
already separate projects. `runs` and `regular` are nearly finished: the
[pseudo-regular paper](oracle/note/pseudo-regular.pdf) and the
[table of selectors](oracle/notes/regular-results.md) can serve as they are.

A front page, `oracle/README.md`, connects the entries by one idea. The loss is
bias plus noise, and the training score is roughly bias minus noise. A larger family
of partitions helps the oracle avoid noise and helps a raw fit find it.

## What happens to the old notes

The ledger gives every note one entry and one provisional role. The roles were
assigned by file name, length and mentions in Lean, so whoever writes an
entry must check them.

| Role | Meaning |
|---|---|
| `base` | The entry starts from this text |
| `proof` | Stays where it is, as the written proof. The entry links to it |
| `absorb` | Content goes into the entry, then the file is deleted |
| `retire` | An old plan, or replaced by another note. Deleted when its entry is written |
| `wip` | Scratch work. Decide file by file |
| `keep` | Project page |

Proof notes keep their paths, because Lean comments cite them. Before the first
deletion we tag the repository `before-consolidation`, so everything can be found.
Referee reports are left alone.

## Order of work

1. **Repair.** The table at the top, plus the example for `Model` below.
2. **Pilot entry: `width-and-price`.** It is the worst case, with 62 notes. If the
   format works here, it works everywhere. Stop for a review by Jonas.
3. **The main story.** `oracle-loss`, `attainment`, then the new front page.
4. **Trees.** `split-trees`, `information`, `greedy`, `fitted-trees`, `taut-string`.
5. **Counts.** `bin-counts`, `fluctuations`, `grid-counts`. Mostly in good order, and
   last because it matters least for the main story.
6. **Survey.**

Run [`check_entries.py`](oracle/check_entries.py) with each entry. It checks that links resolve, that cited
Lean names exist, and that each note has a row in the ledger.

## The survey

Working title: *What can a histogram gain from its bins?* In outline:

1. One local model, one functional $\int(f|f'|)^{2/3}$, and one table of constants
2. Bins fixed in advance, from Scott and Kogure on
3. Bins chosen with hindsight: free edges, budgets, grids, trees
4. Bins fitted to the data: width, price, CART, the taut string
5. Rules that match the oracle
6. What the best histogram looks like
7. Open problems

Each result of ours gets its status, and a link to the Lean declaration at a fixed
commit. Results of others get a precise citation.

Two things decide whether readers can trust it:

* **One file of statements.** `oracle/lean/Survey.lean` restates each cited theorem
  in readable form, gives an example density, and prints the axioms. A human then
  reads this one file instead of the libraries.
  The existing [statement audit](oracle/lean/StatementAudit.lean) is a start.
* **The literature.** This is the weakest part now. Several notes say that the search
  was limited to arXiv or that sources were not opened
  ([issue 3](https://github.com/JonasMoss/phorogram/issues/3)).

## Stragglers

New results worth finishing. An entry does not wait for them. It lists them as open.

| Question | Entry | State | Suggestion |
|---|---|---|---|
| An example of `Model` in Lean with several slopes or a flat piece | `width-and-price` | One slope is done ([`price_jump`](oracle/lean/Penalised/FastExample.lean)) | Leave |
| Penalized best fit against equal bins when the least width is of order $n^{-1/3}$: is the best constant above $3/(2\sqrt[3]6)\approx0.826$? | `width-and-price` | Open. The older notes on it are lost. New [simulations](oracle/sim/fixed_width/README.md) give about 1.06 to 1.08, with a possible proof | Finish |
| The best price, $L+\frac{11}3\log L$ plus a constant, $L=2\log(n^{-1/3}/w)$ | `width-and-price` | Lean has the expected endpoint counts. The step to the loss is on paper | Finish if short, otherwise leave on paper |
| Does CART with cuts in the middle half lose to equal bins from one long interval? | `fitted-trees` | One split per block is in Lean, any depth per block is computer-assisted | Finish |
| Is the constant of plain greedy splitting constant? | `greedy` | Open. A possible first harmonic is below about $3\cdot10^{-5}$ in simulations | State as open |
| Penalized likelihood with least width $1/n$ | `width-and-price` | Open | State as open |
| Rigorous useful intervals for $C$, $\kappa$ and $v$ | `oracle-loss` | Simulation only | Hard and appealing |
| Normal limit of the count for general $f\in H^1[0,1]$ | `fluctuations` | Open | Hard and appealing |

## Decisions

By Jonas, 27 December 2026:

1. The list of entries stands. `regular` stays an entry of its own.
2. The six missing notes are presumed lost.
3. Absorbed and retired notes may be deleted once the repository is tagged
   `before-consolidation` and the ledger says where the content went.
