# Phorogram: instructions for agents

## Where the project is

The phase of collecting new results is ending. The job now is to clean up:
make what exists findable, correct and stated once. The route is
[CONSOLIDATION.md](CONSOLIDATION.md). Its status line says what is approved and what is done.

Do not open new lines of research unless asked. Every open thread is
listed in [THREADS.md](THREADS.md) with a verdict. Work only on those marked *Finish*.
If you notice something new and interesting, add one row there and go on with the task.

## What we are writing

* **Entries.** Each topic has one note of its own, written like a detailed
  wiki entry that can be read alone. It is not a journal paper.
* **One survey** of histogram results, ours and the literature's. It states
  results, explains them, and refers to Lean for the proofs. Do not plan or
  draft separate papers unless asked.

## Rules for entries

1. One home per topic. Extend the entry instead of adding a note beside it.
   A new file needs a row in the [ledger](oracle/ledger.tsv).
2. Give the answer first, then the setting, the results, the idea behind each
   proof, what is open, and earlier work. Leave out the history of the work.
3. State each theorem once, with all its hypotheses. Elsewhere, link to it.
4. When a result replaces another, change the old text in the same commit.
   Search for the old claim in notes, READMEs and issues.
5. Do not add files such as `SOMETHING-LEAN.md`. What Lean proves belongs in
   the entry.
6. Run `python3 oracle/check_entries.py`. It checks links, cited Lean names and
   the ledger.

## Status of a result

Mark every result with exactly one of these:

| Mark | Meaning |
|---|---|
| **Lean** | The stated theorem is proved in Lean. Give the declaration and link the file. |
| **Lean, conditional** | As above, but a hypothesis is not shown to hold for any density of interest. Name the hypothesis. |
| **Paper** | Written proof. Say if an AI agent refereed it. |
| **Computer-assisted** | The proof depends on numerical bounds not checked in Lean. |
| **Simulation** | Numerical evidence only. |
| **Conjecture** | None of the above. |

If the text says more than the Lean statement, mark the extra part separately.
A clean axiom report says nothing about whether the hypotheses can be met.
Say "no human has read this" unless one has. Do not call a result new before
the literature check for its entry is done.

## Lean

* A theorem cited in the survey needs a short, readable statement, and an
  example showing that its hypotheses hold for a concrete density.
* Lean comments cite notes by path and section. Before moving, renaming,
  deleting or renumbering a note, search the `.lean` files for its name.

## Committing and pushing

Notes have been lost, or found days later, because an agent pushed its Lean files
and left its notes and simulations uncommitted in its own workspace. Another agent lost 69
commits when its machine failed, because it had never pushed them.

* **Push your own branch after every commit.** Create and push the branch before you start
  working. A commit that is only on your machine counts as lost. This needs no permission.
  Pushing to `main` does.
* Commit everything you make: notes, code, data and proofs. Work that exists only in
  your workspace counts as lost.
* "Push" means all of it. When asked to push to `main`, push every commit and every new file,
  not a selection. If something should stay out, ask or say so.
* Then check, and give the result in your answer:

      git fetch origin
      git status --short                      # must be empty
      git log --oneline origin/main..HEAD     # must be empty after a push to main

* If you stop halfway, write how to go on in the topic's own note, and add one row to
  [HANDOFFS.md](HANDOFFS.md). Do not add a separate handoff file.
* If a push fails, say so at once and try again before you go on. Name your branch in
  your answer.
* `git status` hides ignored files. If a file you want to keep is ignored, say so.

## Files

* Commit every file that a committed file links to, or remove the link. PDFs
  under `literature/` are the exception: they stay local, so link the source.
* Delete rather than archive once the content has a home. Git keeps the rest.
* Do not delete a note until its ledger row says where the content went.
* Merge finished branches promptly.

Projects may have further instructions, see [oracle/AGENTS.md](oracle/AGENTS.md).
