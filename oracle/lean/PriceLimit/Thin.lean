module

public import PriceLimit.Defs
import Mathlib.Tactic

/-! # Thinning costs: first bounds

Everything here is about one finite set of mesh points. `pen_le` compares two sets cell by cell: a
smaller set has wider bins. `mrg_nonneg` and `mrg_le` are the trivial bounds for the cost of
thinning. `best_pcst` identifies the least cost on the mesh with the optimum in `priceRisk`. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {s d : ℝ} {K Z : Finset ℕ} {p q x : ℕ} {W : ℕ → ℝ}

/-! ### Values of one bin -/

/-- The price of a bin is spread over its cells. -/
theorem sum_share (s : ℝ) {i j : ℕ} (h : i < j) :
    ∑ _x ∈ Finset.Ico i j, s / ((j:ℝ) - i) = s := by
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h.le]
  field_simp

theorem stepOf_pcst (s d : ℝ) (W : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    stepOf (pcst s d W) i j = stepOf (cst d W) i j + s := by
  unfold stepOf pcst
  rw [Finset.sum_add_distrib, sum_share s h]

theorem stepOf_pen (s d : ℝ) {i j : ℕ} (h : i < j) :
    stepOf (pen s d) i j = wid d i j ^ 3 / 12 + s := by
  unfold stepOf pen
  rw [Finset.sum_add_distrib, sum_share s h, sum_const_cells h.le]
  ring

theorem tot_pcst (s d : ℝ) (W : ℕ → ℝ) (π : Finset ℕ) (p q : ℕ) : tot (pcst s d W) π p q =
    tot (cst d W) π p q + ∑ x ∈ Finset.Ico p q, s / ((hi π x : ℝ) - lo π x) :=
  Finset.sum_add_distrib

theorem tot_pen (s d : ℝ) (π : Finset ℕ) (p q : ℕ) : tot (pen s d) π p q =
    cub d π p q + ∑ x ∈ Finset.Ico p q, s / ((hi π x : ℝ) - lo π x) := by
  unfold cub tot pen
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [zero_div, add_zero]

/-- The least priced cost on the mesh is the optimum behind `priceRisk`. -/
theorem best_pcst (hd : 0 < d) (s : ℝ) (g : ℕ → ℝ) (m : ℕ) :
    best (pcst s d (path d g)) 0 m = opt (Budget.costP s 1 1 d g) m := by
  rw [best_zero]
  have h (i j : ℕ) (hij : i < j) :
      stepOf (pcst s d (path d g)) i j = Budget.costP s 1 1 d g i j := by
    rw [stepOf_pcst _ _ _ hij, Budget.costP, modelCost_eq hd g hij]
  exact le_antisymm (opt_mono fun i j hij _ => (h i j hij).le)
    (opt_mono fun i j hij _ => (h i j hij).ge)

theorem best_cst (hd : 0 < d) (g : ℕ → ℝ) (m : ℕ) :
    best (cst d (path d g)) 0 m = opt (Budget.costP 0 1 1 d g) m := by
  rw [← best_pcst hd]
  congr 1
  funext i j x
  simp [pcst]

/-! ### Comparison cell by cell -/

/-- Length of a bin, at least one cell. -/
theorem one_le_len (hq : q ∈ Z) (h : x < q) : (1:ℝ) ≤ (hi Z x : ℝ) - lo Z x := by
  have h1 := lo_le Z x
  have h2 := lt_hi hq h
  have h3 : lo Z x + 1 ≤ hi Z x := by omega
  have h4 : ((lo Z x + 1 : ℕ) : ℝ) ≤ hi Z x := Nat.cast_le.2 h3
  push_cast at h4; linarith

/-- The share of the price in a cell is between 0 and s. -/
theorem share_nonneg (hs : 0 ≤ s) (hq : q ∈ Z) (h : x < q) :
    0 ≤ s / ((hi Z x : ℝ) - lo Z x) :=
  div_nonneg hs (zero_le_one.trans (one_le_len hq h))

theorem share_le (hs : 0 ≤ s) (hq : q ∈ Z) (h : x < q) :
    s / ((hi Z x : ℝ) - lo Z x) ≤ s := div_le_self hs (one_le_len hq h)

/-- A smaller set has wider bins. -/
theorem wid_mono (hd : 0 < d) (hKZ : K ⊆ Z) (hp : p ∈ K) (hq : q ∈ K) (h1 : p ≤ x) (h2 : x < q) :
    wid d (lo Z x) (hi Z x) ≤ wid d (lo K x) (hi K x) :=
  wid_le hd (le_lo (hKZ (lo_mem hp h1)) (lo_le K x)) (hi_le (hKZ (hi_mem hq h2)) (lt_hi hq h2))

theorem wid_cell_nonneg (hd : 0 < d) (hq : q ∈ Z) (h : x < q) :
    0 ≤ wid d (lo Z x) (hi Z x) :=
  wid_nonneg hd ((lo_le Z x).trans (lt_hi hq h).le)

theorem cub_mono (hd : 0 < d) (hKZ : K ⊆ Z) (hp : p ∈ K) (hq : q ∈ K) :
    cub d Z p q ≤ cub d K p q := by
  unfold cub tot
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mem_Ico] at hx
  have h1 := wid_mono hd hKZ hp hq hx.1 hx.2
  have h2 := wid_cell_nonneg hd (hKZ hq) hx.2
  unfold pen
  simp only [zero_div, add_zero]
  gcongr

theorem cub_nonneg (hd : 0 < d) (Z : Finset ℕ) (p q : ℕ) : 0 ≤ cub d Z p q := by
  unfold cub tot pen
  exact Finset.sum_nonneg fun x _ => by rw [zero_div, add_zero]; positivity

theorem cub_le_tot (hs : 0 ≤ s) (hq : q ∈ K) : cub d K p q ≤ tot (pen s d) K p q := by
  rw [tot_pen]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x hx =>
    share_nonneg hs hq (Finset.mem_Ico.1 hx).2)

/-! ### The cost of thinning -/

/-- Every subset gives an upper bound. -/
theorem mrg_le_of (hKZ : K ⊆ Z) (hp : p ∈ K) (hq : q ∈ K) :
    mrg s d Z p q ≤ tot (pen s d) K p q - cub d Z p q := by
  have h := Finset.inf'_le (s := Z.powerset)
    (fun K => tot (pen s d) (insert p (insert q K)) p q) (Finset.mem_powerset.2 hKZ)
  rw [Finset.insert_eq_of_mem hq, Finset.insert_eq_of_mem hp] at h
  exact sub_le_sub_right h _

/-- An optimal subset. -/
theorem exists_mrg (s d : ℝ) (hp : p ∈ Z) (hq : q ∈ Z) : ∃ K ⊆ Z, p ∈ K ∧ q ∈ K ∧
    mrg s d Z p q = tot (pen s d) K p q - cub d Z p q := by
  obtain ⟨K, hK, he⟩ := Finset.exists_mem_eq_inf' (s := Z.powerset)
    ⟨∅, Finset.empty_mem_powerset Z⟩ (fun K => tot (pen s d) (insert p (insert q K)) p q)
  refine ⟨insert p (insert q K), ?_, by simp, by simp, by rw [mrg, he]⟩
  exact Finset.insert_subset hp (Finset.insert_subset hq (Finset.mem_powerset.1 hK))

theorem mrg_nonneg (hs : 0 ≤ s) (hd : 0 < d) (hp : p ∈ Z) (hq : q ∈ Z) : 0 ≤ mrg s d Z p q := by
  obtain ⟨K, hK, h1, h2, he⟩ := exists_mrg s d hp hq
  rw [he]
  linarith [cub_mono hd hK h1 h2, cub_le_tot (d := d) (p := p) hs h2]

/-- Keeping everything costs at most s per cell. -/
theorem mrg_le (hs : 0 ≤ s) (hp : p ∈ Z) (hq : q ∈ Z) (h : p ≤ q) :
    mrg s d Z p q ≤ s * ((q:ℝ) - p) := by
  refine (mrg_le_of (Finset.Subset.refl Z) hp hq).trans ?_
  rw [tot_pen, add_sub_cancel_left]
  refine (Finset.sum_le_sum fun x hx => share_le hs hq (Finset.mem_Ico.1 hx).2).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h, mul_comm]

theorem left_mem_zer (e : ℕ → ℝ) (j p q : ℕ) : p ∈ zer e j p q := by simp [zer]

theorem right_mem_zer (e : ℕ → ℝ) (j p q : ℕ) : q ∈ zer e j p q := by simp [zer]

/-- The curve of a partition has at most the energy of its cost. -/
theorem ene_itp (hd : 0 < d) (π : Finset ℕ) (hq : q ∈ π) :
    ene d (Itp d W π) p q ≤ tot (cst d W) π p q := by
  refine le_trans (Finset.sum_le_sum fun x hx => ?_) (energy_le hd π p q)
  rw [Itp_succ hd hq (Finset.mem_Ico.1 hx).2, add_sub_cancel_left]
  exact le_of_eq (by field_simp)

theorem tot_cst_le (hs : 0 ≤ s) (hq : q ∈ Z) : tot (cst d W) Z p q ≤ tot (pcst s d W) Z p q := by
  rw [tot_pcst]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x hx =>
    share_nonneg hs hq (Finset.mem_Ico.1 hx).2)

theorem rem_mono {ζ θ F F' : ℝ} {m : ℕ} (hd : 0 < d) (hζ : 0 < ζ) (h : F ≤ F') :
    rem ζ θ d W m F ≤ rem ζ θ d W m F' := by
  unfold rem; gcongr

theorem rem_nonneg {ζ θ F : ℝ} {m : ℕ} (hd : 0 < d) (hζ : 0 < ζ) (hθ : 0 < θ) (h : 0 ≤ F) :
    0 ≤ rem ζ θ d W m F := by
  have h1 : 0 ≤ ∑ x ∈ Finset.range m, (W (x+1) - W x)^4 :=
    Finset.sum_nonneg fun x _ => by positivity
  unfold rem; positivity

end OracleCount.PriceLimit
