module

public import SlopeBudget.Strings
public import SlopeBudget.Mean

/-! # Slope fits under a bin budget

A histogram with at most l n^{1/3} bins, chosen with a consistent estimate of f', attains the budget
curve G(l) for every density in H¹[0,1] and every l > 0. See notes/slope-budget.md. -/
