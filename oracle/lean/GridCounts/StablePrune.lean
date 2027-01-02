module
public import GridCounts.StableTurnDef
public import GridCounts.PricePsi
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # Pruning a near-optimal route

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Minimize the negative-price cost on the route's own sites.
The resulting subsequence cannot cost more at zero price. Each
deleted knot requires savings of at least one price unit.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real

variable {S : Set ℝ} {l r γ u t : ℝ} {x y : ℕ → ℝ} {j m : ℕ} {W : ℝ → ℝ}

theorem Route.subcount (hx : Route S l r x j) (hy : Route S l r y m)
    (h : ∀ i ≤ m, y i ∈ x '' Iic j) : m ≤ j := by
  have hsub : y '' Iic m ⊆ x '' Iic j := image_subset_iff.mpr h
  have hc := ncard_le_ncard hsub ((finite_Iic _).image _)
  rw [hy.mono.injOn.ncard_image,hx.mono.injOn.ncard_image,ncard_Iic_nat,ncard_Iic_nat] at hc
  exact Nat.le_of_succ_le_succ hc

private theorem prune_price (ht : 0 < t) (hut : u*t^5 = 1) :
    linePrice u (-1) = -(1/t^6) := by
  have hu : u = 1/t^5 := (eq_div_iff (by positivity)).mpr hut
  rw [linePrice,neg_one_mul,hu,one_div,inv_pow,inv_rpow (by positivity),
    ← rpow_natCast_mul (by positivity),← rpow_natCast_mul ht.le,
    show ((5:ℕ):ℝ)*(↑(3:ℕ)*((2:ℝ)/5)) = ↑(6:ℕ) by norm_num,rpow_natCast,one_div]

theorem Route.best_on_sites (hx : Route S l r x j) (F : ℝ → ℝ → ℝ) :
    ∃ y m, Route S l r y m ∧ BestPath (x '' Iic j) F y m ∧ m ≤ j ∧
      pathCost F y 0 m ≤ pathCost F x 0 j := by
  have hx' : Route (x '' Iic j) l r x j :=
    ⟨hx.left,hx.right,fun i hi => ⟨i,hi,rfl⟩,hx.inc⟩
  have hmin := hx'.minimum (P := fun _ _ => True) trivial
    (((finite_Iic j).image x).inter_of_left _) F
  obtain ⟨y,m,hy,_,he⟩ := mem_routeCosts.mp hmin.1
  have hb : BestPath (x '' Iic j) F y m := by
    refine ⟨hy.mem,hy.inc,?_⟩
    intro z n hz₀ hzn hm hi
    rw [he]
    exact hmin.2 (mem_routeCosts.mpr
      ⟨z,n,⟨hz₀.trans hy.left,hzn.trans hy.right,hm,hi⟩,trivial,rfl⟩)
  have hy' : Route S l r y m := by
    refine ⟨hy.left,hy.right,?_,hy.inc⟩
    intro i hi
    obtain ⟨a,ha,e⟩ := hy.mem i hi
    exact e ▸ hx.mem a ha
  have hmj := hx.subcount hy' hy.mem
  exact ⟨y,m,hy',hb,hmj,hb.best x j (hx.left.trans hy.left.symm)
    (hx.right.trans hy.right.symm) hx'.mem hx'.inc⟩

theorem turnNear.prune_zero (hx : turnNear S l r γ W x j) :
    ∃ y m, turnNear S l r γ W y m ∧ BestPath (x '' Iic j) (fee W id 0) y m ∧ m ≤ j := by
  obtain ⟨y,m,hy,hb,hm,hc⟩ := hx.1.best_on_sites (fee W id 0)
  exact ⟨y,m,⟨hy,hc.trans hx.2⟩,hb,hm⟩

theorem turnNear.prune (hx : turnNear S l r γ W x j) (hs : (S ∩ Icc l r).Finite)
    (ht : 0 < t) (hut : u*t^5 = 1) :
    ∃ y m, turnNear S l r γ W y m ∧ BestPath (x '' Iic j) (fee W id (linePrice u (-1))) y m ∧
      m ≤ j ∧ (j:ℝ) - m ≤ γ*t^6 := by
  obtain ⟨y,m,hy',hb,hmj,hc⟩ := hx.1.best_on_sites (fee W id (linePrice u (-1)))
  have hd : 0 ≤ ((j:ℝ)-m)/t^6 :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmj)) (by positivity)
  rw [fee_path_price,fee_path_price _ _ (linePrice u (-1)),prune_price ht hut] at hc
  have hcost : pathCost (fee W id 0) y 0 m + ((j:ℝ)-m)/t^6 ≤ pathCost (fee W id 0) x 0 j := by
    rw [div_eq_mul_one_div]
    linarith only [hc]
  refine ⟨y,m,⟨hy',(le_add_of_nonneg_right hd).trans (hcost.trans hx.2)⟩,hb,hmj,?_⟩
  have hl := (hy'.minimum (P := fun _ _ => True) trivial hs (fee W id 0)).2
    (mem_routeCosts.mpr ⟨y,m,hy',trivial,rfl⟩)
  exact (div_le_iff₀ (by positivity : 0 < t^6)).mp (by linarith only [hl,hcost,hx.2])

end OracleCount.GridCone
