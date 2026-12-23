module

public import GeneralPilot.Spline

/-! # Histograms fitted to general pilots on [0,1]

`projected_fitsWell` (Main): any estimate with risk o(n^{-2/3}), projected once onto linear splines
with about n^{1/3} cells, gives a histogram with the risk of the oracle up to o(n^{-2/3}) and
O(n^{2/3}) occupied bins. `cvSpline_fitsWell` and `data_driven_histogram` (Spline): the same for
a rule computed from one sample, for every density in H¹[0,1]. See
`oracle/notes/general-pilots-lean.md`. -/
