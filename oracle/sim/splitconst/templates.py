"""Decide whether adding the base split helps. See split-patterns.md §8.

A dot is a leaf. Parentheses list the ordered children of one base split.
For example, run python3 templates.py "((..).)" "(.(..))" "((..)(..))".
Omit the arguments for the examples and checks.
"""

from itertools import product
import sys


def parse(word):
    tokens = iter(word)

    def read(token):
        if token == ".":
            return ()
        if token != "(":
            raise ValueError(f"Expected a dot or opening parenthesis in {word!r}")
        children = []
        for token in tokens:
            if token == ")":
                if len(children) < 2:
                    raise ValueError("Every split needs at least two children")
                return tuple(children)
            children.append(read(token))
        raise ValueError(f"Unclosed parenthesis in {word!r}")

    tree = read(next(tokens, None))
    if next(tokens, None) is not None or not tree:
        raise ValueError(f"Expected one nontrivial template in {word!r}")
    return tree


def render(tree):
    return "(" + "".join(map(render, tree)) + ")" if tree else "."


def subtrees(tree):
    yield tree
    for child in tree:
        yield from subtrees(child)


def forbidden(words):
    """Return a missing rooted subtree, or None if every tree can occur."""
    menu = {parse(word) for word in words}
    if not menu:
        raise ValueError("Provide at least one template")
    shapes = {part for tree in menu for part in subtrees(tree) if part}
    arity = len(next(iter(menu)))
    if any(len(part) != arity for part in shapes):
        raise ValueError("Use one common arity throughout the templates")

    # The empty tuple marks a complete old tree. Each other shape is a
    # template suffix with complete old trees plugged into its leaves.
    examples = {frozenset({()}): ()}
    while True:
        start = len(examples)
        for states in product(tuple(examples), repeat=arity):
            matches = {part for part in shapes
                       if all(child in state for child, state in zip(part, states))}
            if matches & menu:
                matches.add(())
            key = frozenset(matches)
            # A smaller reachable state suffices. Matching is monotone.
            if any(state <= key for state in examples):
                continue
            tree = tuple(examples[state] for state in states)
            if not key:
                return render(tree)
            examples[key] = tree
        if len(examples) == start:
            return None


def check():
    left, right, both = "((..).)", "(.(..))", "((..)(..))"
    assert forbidden([left, right]) == both
    assert forbidden([left, right, both]) is None
    assert forbidden(["(..)"]) is None
    assert forbidden(["(...)"]) is None
    assert forbidden(["((...)(...)(...))"]) is not None

    # Check the 21-pattern example and every proper nonempty subfamily
    # of the three-pattern example.
    by_size = {1: ["."]}
    for n in range(2, 6):
        by_size[n] = ["(" + a + b + ")" for i in range(1, n)
                      for a in by_size[i] for b in by_size[n-i]]
    menu = by_size[3] + by_size[4] + by_size[5]
    assert len(menu) == 21 and forbidden(menu) is None
    for keep in product((False, True), repeat=3):
        if any(keep) and not all(keep):
            subset = [t for t, yes in zip((left, right, both), keep) if yes]
            assert forbidden(subset) is not None
    print("Checks passed. Both 3 and 21 templates give equality.")
    print("With just the left and right templates the missing tree is", both)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check()
    else:
        witness = forbidden(sys.argv[1:])
        print("Equal profiles" if witness is None else f"Strict gain. Missing subtree {witness}")
