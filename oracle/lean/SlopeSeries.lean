module

public import SlopeSeries.Rule

/-! # Orthonormal series for the slope, with cross-validation

The derivative of an orthonormal series estimate is a consistent estimate of f' if the series contains the cosines
and satisfies a Bernstein inequality. Applied to 1, x, x² and up to c n^{1/3} cosines.
See notes/slope-series.md. -/
