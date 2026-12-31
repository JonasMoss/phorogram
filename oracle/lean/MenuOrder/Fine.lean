import MenuOrder.Energy
import MenuOrder.Knots

/-! # Fine grids: cell means and heights

For grids with many more than n cells. `mea` is the mean of f on a cell and `exc` the height of the
histogram minus that mean. `cnt` counts observations. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {i j k a b : ℕ} {X : Fin n → ℝ}

def mea (f : ℝ → ℝ) (N l : ℕ) : ℝ := N * (prim f (gp N (l+1)) - prim f (gp N l))

def exc (f : ℝ → ℝ) (X : Fin n → ℝ) (N l : ℕ) : ℝ := N/n * dev f X (gp N l) (gp N (l+1))

/-- Number of observations in the cells a, …, b-1. -/
def cnt (X : Fin n → ℝ) (N a b : ℕ) : ℝ := ∑ i, (Ico (gp N a) (gp N b)).indicator (fun _ => (1:ℝ)) (X i)

theorem cnt_nonneg (X : Fin n → ℝ) (N a b : ℕ) : 0 ≤ cnt X N a b :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem psum_mea (f : ℝ → ℝ) (N j : ℕ) : psum (mea f N) j = N * prim f (gp N j) := by
  induction j with
  | zero => simp [psum_zero, gp_zero, prim_zero]
  | succ j ih => rw [psum_succ, ih, mea]; ring

theorem psum_exc (X : Fin n → ℝ) (N j : ℕ) : psum (exc f X N) j = N/n * dev f X 0 (gp N j) := by
  induction j with
  | zero =>
    have e : dev f X 0 0 = 0 := by have := dev_add (f := f) X (le_refl (0:ℝ)) le_rfl; linarith
    rw [psum_zero, gp_zero, e, mul_zero]
  | succ j ih =>
    rw [psum_succ, ih, exc, dev_add X (gp_nonneg N j) (gp_mono N j.le_succ)]; ring

/-- The excess over some cells. -/
theorem exc_sub (hn : 0 < n) (X : Fin n → ℝ) (N : ℕ) (h : i ≤ j) :
    psum (exc f X N) j - psum (exc f X N) i =
      N/n * cnt X N i j - (psum (mea f N) j - psum (mea f N) i) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [psum_exc, psum_exc, psum_mea, psum_mea, dev_add X (gp_nonneg N i) (gp_mono N h)]
  have : dev f X (gp N i) (gp N j) = cnt X N i j - n*(prim f (gp N j) - prim f (gp N i)) := by
    rw [dev_eq hn, Finset.sum_sub_distrib, cnt]; simp; ring
  rw [this]; field_simp; ring

theorem mea_nonneg (hD : Dens f f') (N l : ℕ) : 0 ≤ mea f N l := by
  have := sub_nonneg.2 (hD.mono (gp_mono N l.le_succ)); unfold mea; positivity

theorem mea_eq (hn : 0 < n) (hN : 0 < N) : mea f N = fun l => lev f n N l / nu n N := by
  have := nu_pos hn hN
  funext l; unfold mea lev; field_simp

theorem mea_le (hD : Dens f f') {l : ℕ} (hl : l < N) : mea f N l ≤ top f' := by
  rw [mea_eq (n := 1) one_pos (by omega)]; exact (lev_le hD one_pos hl).2

theorem var_smul (c : ℝ) (α : ℕ → ℝ) (j : ℕ) : var (fun l => c * α l) j = |c| * var α j := by
  unfold var; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [← abs_mul]; congr 1; ring

theorem var_mea (hD : Dens f f') (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0) :
    var (mea f N) N ≤ 2 * top f' := by
  have hν := nu_pos (n := 1) one_pos hN
  have h2 := var_lev (n := 1) hD hN h1
  have e : mea f N = fun l => (nu 1 N)⁻¹ * lev f 1 N l := by
    rw [mea_eq (n := 1) one_pos hN]; funext l; rw [div_eq_inv_mul]
  rw [e, var_smul, abs_of_pos (inv_pos.2 hν), inv_mul_le_iff₀ hν]
  linarith

theorem psum_scale (r : ℝ) (g : ℕ → ℝ) (j : ℕ) : psum (fun l => r * g l) j = r * psum g j := by
  unfold psum; rw [Finset.mul_sum]

theorem base_scale (r : ℝ) (α g : ℕ → ℝ) (i j : ℕ) :
    base (fun l => r * α l) (fun l => r * g l) i j = r^2 * base α g i j := by
  unfold base
  simp only [mul_pow]
  rw [psum_scale, psum_scale, psum_scale, psum_scale, psum_scale, psum_scale]
  ring

theorem lev_mea (f : ℝ → ℝ) (n N : ℕ) : lev f n N = fun l => nu n N * mea f N l := rfl

theorem noi_exc (hn : 0 < n) (hN : 0 < N) (X : Fin n → ℝ) :
    noi f X N = fun l => nu n N * exc f X N l := by
  have hν := nu_pos hn hN
  have hν2 := nu_sq n N
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  funext l
  unfold noi exc
  rw [div_eq_iff hν.ne']
  have : (n:ℝ) = nu n N ^ 2 * N := by rw [hν2]; field_simp
  have h : (N:ℝ)/n * nu n N ^ 2 = 1 := by rw [hν2]; field_simp
  calc _ = dev f X (gp N l) (gp N (l+1)) * ((N:ℝ)/n * nu n N ^ 2) := by rw [h, mul_one]
    _ = _ := by ring

/-- The loss on the grid. -/
theorem fine_opt (hf : Continuous f) (hn : 0 < n) (hN : 0 < N) (X : Fin n → ℝ) :
    n * gridLoss f X N = n/N * opt (base (mea f N) (exc f X N)) N + rest f n N N := by
  rw [grid_opt hf hn hN X, lev_mea, noi_exc hn hN, ← opt_smul _ (by positivity)]
  congr 2
  funext i j
  rw [base_scale, nu_sq]

theorem fine_opt_even {m : ℕ} (hf : Continuous f) (hn : 0 < n) (hm : 0 < m) (X : Fin n → ℝ) :
    n * gridLoss f X m = n/((2*m:ℕ):ℝ) * opt (fun i j => base (mea f (2*m)) (exc f X (2*m)) (2*i) (2*j)) m +
      rest f n (2*m) (2*m) := by
  rw [grid_opt_even hf hn hm X, lev_mea, noi_exc hn (by omega), ← opt_smul _ (by positivity)]
  congr 2
  funext i j
  rw [base_scale, nu_sq]

/-- All observations lie in [0,1). -/
def Unit (X : Fin n → ℝ) : Prop := ∀ i, X i ∈ Ico (0:ℝ) 1

theorem cnt_all (hN : 0 < N) (h : Unit X) : cnt X N 0 N = n := by
  unfold cnt
  rw [gp_zero, gp_self hN, Finset.sum_congr rfl fun i _ => indicator_of_mem (h i) _]
  simp

theorem exc_total (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h : Unit X) :
    psum (exc f X N) N = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := exc_sub (f := f) hn X N (Nat.zero_le N)
  rw [psum_zero, psum_zero, sub_zero, sub_zero, cnt_all hN h, psum_mea, gp_self hN, hD.prim_one] at h1
  rw [h1]; field_simp; ring

theorem cnt_mono (h1 : i ≤ a) (h2 : b ≤ j) (X : Fin n → ℝ) (N : ℕ) : cnt X N a b ≤ cnt X N i j :=
  Finset.sum_le_sum fun _ _ => indicator_le_indicator_of_subset
    (Ico_subset_Ico (gp_mono N h1) (gp_mono N h2)) (fun _ => zero_le_one) _

theorem cnt_add (h1 : i ≤ k) (h2 : k ≤ j) (X : Fin n → ℝ) (N : ℕ) :
    cnt X N i j = cnt X N i k + cnt X N k j := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : Ico (gp N i) (gp N j) = Ico (gp N i) (gp N k) ∪ Ico (gp N k) (gp N j) :=
    (Ico_union_Ico_eq_Ico (gp_mono N h1) (gp_mono N h2)).symm
  rw [e, indicator_union_of_disjoint]
  exact disjoint_left.2 fun x h h' => (h.2.trans_le h'.1).false

/-- Occupied cells on both sides of k. -/
def occ (X : Fin n → ℝ) (N l : ℕ) : Prop := ∃ i, X i ∈ Ico (gp N l) (gp N (l+1))

theorem occ_cnt {l : ℕ} (h : occ X N l) : 1 ≤ cnt X N l (l+1) := by
  obtain ⟨i, hi⟩ := h
  have := Finset.single_le_sum (f := fun i => (Ico (gp N l) (gp N (l+1))).indicator
    (fun _ => (1:ℝ)) (X i)) (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (Finset.mem_univ i)
  rwa [indicator_of_mem hi] at this

end OracleCount.MenuOrder
