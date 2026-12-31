module

public import MenuLower.Main
public import MenuLower.Sharp
public import MenuLower.Order

/-! # No menu of allowed knots beats the order l^{-1/2}

A menu is a set of at most l n^{1/3} allowed knots in [0,1], fixed before the sample is seen. It may
depend on f and n. `menu_lower` (Main): for large l, then for large n, the best histogram on any such
menu has mean loss at least n^{-2/3} (O + (c J^{3/2} - ε)/√l). Here O n^{-2/3} is the loss with free
knots and J = ∫ f^{1/3}|f'|^{2/3}. The constant c does not depend on f. Together with `menu_order`
in MeshExcess this order cannot be improved.

* `Bar`, `Compare`, `Cells`, `Limit`: from the sample to Gaussian blocks with a set of allowed cells.
* `Group`, `Mesh`, `Model`: the Gaussian block, with `mean_excess` from MeshExcess.
* `Integral`: the integral over [0,1].
* `Sharp`: a lower bound for menus of a normal walk, with a constant c, gives the bound for
  histograms with the same c.
* `Order`: the excess over free knots has the order (nG)^{-1/2} for G = l n^{1/3} knots, l fixed. -/
