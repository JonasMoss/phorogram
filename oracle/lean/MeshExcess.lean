module

public import MeshExcess.Order

/-! # The excess of a mesh over free knots

φ(r) is the least mean cost per unit length with r equally spaced allowed knots per unit length, and
`sharpC` the one with free knots.

* `mesh_excess_order` (Order): φ(r) - `sharpC` has the exact order r^{-1/2} for r ≥ 1.
* `menu_order` (Order): the price of a menu with about l n^{1/3} allowed knots has order l^{-1/2},
  for every way to spread them, and the score weight attains this order.
* `mesh_excess_upper` (UpperMain): knots next to large increments are taxed, and a fresh path shows
  that they are rare. Files `Basic` and `Upper*`.
* `mesh_excess_lower` (LowerMain): midpoints that every good partition needs. Files `Lower*`. The
  main steps `swap_all`, `peak_prob` and `mean_excess` hold for uneven meshes. -/
