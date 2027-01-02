import MenuOrder.Tame
import MenuOrder.Tax
import GridGeneral.LongProb

/-! # The loss on a grid in units of cells

The grid has N cells. With ν² = n/N, `lev` is ν times the density on a cell and `noi` is the centred
count of the cell over ν. Then n times the least loss on the grid is the optimum for `base`, plus a
number that does not depend on the partition (`grid_opt`, and `grid_opt_even` for half as many
cells). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N m : ℕ} {l r t : ℝ}

theorem dev_add (X : Fin n → ℝ) (h1 : l ≤ t) (h2 : t ≤ r) :
    dev f X l r = dev f X l t + dev f X t r := by
  unfold dev massErr
  rw [← sampleMass_split X h1 h2]; ring

def nu (n N : ℕ) : ℝ := √((n:ℝ)/N)

theorem nu_pos (hn : 0 < n) (hN : 0 < N) : 0 < nu n N := Real.sqrt_pos.2 (by positivity)

theorem nu_sq (n N : ℕ) : nu n N ^ 2 = n/N := Real.sq_sqrt (by positivity)

/-- Scaled mean of f on the cell l. -/
def lev (f : ℝ → ℝ) (n N l : ℕ) : ℝ := nu n N * (N * (prim f (gp N (l+1)) - prim f (gp N l)))

/-- Scaled centred count of the cell l. -/
def noi (f : ℝ → ℝ) (X : Fin n → ℝ) (N l : ℕ) : ℝ := dev f X (gp N l) (gp N (l+1)) / nu n N

theorem gp_mono (N : ℕ) : Monotone (gp N) := fun _ _ h => by unfold gp; gcongr

theorem gp_zero (N : ℕ) : gp N 0 = 0 := by simp [gp]

theorem gp_self (hN : 0 < N) : gp N N = 1 := by unfold gp; field_simp

theorem psum_lev (f : ℝ → ℝ) (n N j : ℕ) :
    psum (lev f n N) j = nu n N * (N * prim f (gp N j)) := by
  induction j with
  | zero => simp [psum_zero, gp_zero, prim_zero]
  | succ j ih => rw [psum_succ, ih, lev]; ring

theorem psum_noi (X : Fin n → ℝ) (N j : ℕ) :
    psum (noi f X N) j = dev f X 0 (gp N j) / nu n N := by
  induction j with
  | zero =>
    have e : dev f X 0 0 = 0 := by have := dev_add (f := f) X (le_refl (0:ℝ)) le_rfl; linarith
    rw [psum_zero, gp_zero, e, zero_div]
  | succ j ih =>
    rw [psum_succ, ih, noi, dev_add X (gp_nonneg N j) (gp_mono N j.le_succ)]; ring

theorem psum_noi_sub (X : Fin n → ℝ) (N : ℕ) {i j : ℕ} (h : i ≤ j) :
    psum (noi f X N) j - psum (noi f X N) i = dev f X (gp N i) (gp N j) / nu n N := by
  rw [psum_noi, psum_noi, dev_add X (gp_nonneg N i) (gp_mono N h)]; ring

theorem bias_expand (hf : Continuous f) (h : l < r) :
    SharpRisk.bias f l r = (∫ x in l..r, f x ^ 2) - (prim f r - prim f l)^2/(r-l) := by
  have hw : r - l ≠ 0 := (sub_pos.2 h).ne'
  set c := (prim f r - prim f l)/(r-l) with hc
  have i1 : IntervalIntegrable (fun x => f x ^ 2) volume l r := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 2*c*f x) volume l r := (by fun_prop : Continuous _).intervalIntegrable _ _
  have e : ∀ x, (f x - c)^2 = f x ^ 2 - 2*c*f x + c^2 := fun x => by ring
  rw [SharpRisk.bias, ← hc]
  simp only [e]
  rw [intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, ← prim_sub hf, intervalIntegral.integral_const, smul_eq_mul]
  have : prim f r - prim f l = c*(r-l) := by rw [hc]; field_simp
  rw [this]; field_simp; ring

/-- The part of the cost that no partition of the grid can change. -/
def rest (f : ℝ → ℝ) (n N j : ℕ) : ℝ :=
  n * (∫ x in (0:ℝ)..gp N j, f x ^ 2) - psum (fun l => lev f n N l ^ 2) j

theorem cost_eq (hf : Continuous f) (hn : 0 < n) (hN : 0 < N) (X : Fin n → ℝ) {i j : ℕ}
    (h : i < j) : n * binLossOf f X (gp N i) (gp N j) =
      base (lev f n N) (noi f X N) i j + (rest f n N j - rest f n N i) := by
  have hlt := (gp_lt hN).2 h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hν := nu_pos hn hN
  have hν2 := nu_sq n N
  have hij : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (by exact_mod_cast h)
  have hc : Continuous fun x => f x ^ 2 := by fun_prop
  have e1 : (∫ x in (0:ℝ)..gp N j, f x ^ 2) - (∫ x in (0:ℝ)..gp N i, f x ^ 2) =
      ∫ x in gp N i..gp N j, f x ^ 2 :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have e2 : gp N j - gp N i = ((j:ℝ) - i)/N := by unfold gp; ring
  rw [binLossOf_bias hf X hlt, bias_expand hf hlt, base, rest, rest, psum_noi_sub X N h.le,
    psum_lev, psum_lev, e2, ← e1, dev]
  set a := prim f (gp N j)
  set b := prim f (gp N i)
  set D := massErr f X (gp N i) (gp N j)
  have e3 : (n * D / nu n N)^2 = n*N*D^2 := by
    rw [div_pow, hν2]; field_simp
  have e4 : (nu n N * (N*a) - nu n N * (N*b))^2 = n*N*(a-b)^2 := by
    rw [← mul_sub, mul_pow, hν2]; field_simp
  rw [e3, e4]
  field_simp
  ring

theorem grid_cost (hf : Continuous f) (X : Fin n → ℝ) (hN : 0 < N) :
    n * gridLoss f X N = opt (fun i j => n * binLossOf f X (gp N i) (gp N j)) N := by
  have e : cellCost f X (gp N 0) (1/N) = fun i j => n * binLossOf f X (gp N i) (gp N j) := by
    funext i j; rw [cost_gp, zero_add, zero_add]
  refine le_antisymm ?_ ?_
  · have := gridLoss_le_opt hf X hN
    rwa [show ((0:ℕ):ℝ)/N = gp N 0 from rfl, e] at this
  · have : Nonempty ↥(gridPartitions N) :=
      ⟨⟨_, mem_gridPartitions.mpr (unit_partition hN)⟩⟩
    rw [gridLoss, Real.mul_iInf_of_nonneg n.cast_nonneg]
    refine le_ciInf fun B => ?_
    have hB := mem_gridPartitions.mp B.2
    have h := opt_le_Q (f := f) (X := X) (k := 0) (p := 0) (q := N) hf hN hB (Nat.zero_le _)
      (by omega) (by
        intro d hd h0; exact absurd h0 (by rw [zero_add, gp_zero]; exact (hB.proper d hd).1.not_gt))
      (by intro d hd _; rw [zero_add, gp_self hN]; exact (hB.proper d hd).2.2)
    rw [opt_shift, Nat.sub_zero, zero_add, e, Q, zero_add, zero_add, gp_zero, gp_self hN] at h
    refine h.trans (le_of_eq ?_)
    rw [histLoss, sqErr]

theorem opt_shift_rest (c : ℕ → ℕ → ℝ) (U : ℕ → ℝ) (h0 : U 0 = 0) (m : ℕ) :
    opt (fun i j => c i j + (U j - U i)) m = opt c m + U m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero, h0]
    · refine le_antisymm ?_ ?_
      · obtain ⟨i, hi, he⟩ := opt_eq c hm
        have := opt_le (fun i j => c i j + (U j - U i)) hi
        rw [ih i hi] at this; linarith
      · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c i j + (U j - U i)) hm
        rw [he, ih i hi]
        have := opt_le c hi
        linarith

theorem opt_congr' {c c' : ℕ → ℕ → ℝ} {m : ℕ} (h : ∀ i j, i < j → c i j = c' i j) :
    opt c m = opt c' m :=
  le_antisymm (opt_mono fun i j a _ => (h i j a).le) (opt_mono fun i j a _ => (h i j a).ge)

theorem rest_zero (f : ℝ → ℝ) (n N : ℕ) : rest f n N 0 = 0 := by
  simp [rest, gp_zero, psum_zero]

/-- **The loss on the grid.** -/
theorem grid_opt (hf : Continuous f) (hn : 0 < n) (hN : 0 < N) (X : Fin n → ℝ) :
    n * gridLoss f X N = opt (base (lev f n N) (noi f X N)) N + rest f n N N := by
  rw [grid_cost hf X hN, ← opt_shift_rest _ _ (rest_zero f n N)]
  exact opt_congr' fun i j h => cost_eq hf hn hN X h

theorem gp_two (m i : ℕ) : gp m i = gp (2*m) (2*i) := by
  unfold gp; push_cast; rw [mul_div_mul_left _ _ two_ne_zero]

/-- **The loss on the grid with cells of twice the width.** -/
theorem grid_opt_even (hf : Continuous f) (hn : 0 < n) (hm : 0 < m) (X : Fin n → ℝ) :
    n * gridLoss f X m = opt (fun i j => base (lev f n (2*m)) (noi f X (2*m)) (2*i) (2*j)) m +
      rest f n (2*m) (2*m) := by
  rw [grid_cost hf X hm, ← opt_shift_rest _ (fun j => rest f n (2*m) (2*j))
    (by rw [mul_zero, rest_zero])]
  refine opt_congr' fun i j h => ?_
  have h1 := cost_eq hf hn (show 0 < 2*m by omega) X (show 2*i < 2*j by omega)
  rw [← gp_two, ← gp_two] at h1
  exact h1

/-- The mean square on a cell is at least the square of the mean. -/
theorem rest_nonneg (hf : Continuous f) (hn : 0 < n) (hN : 0 < N) (j : ℕ) : 0 ≤ rest f n N j := by
  induction j with
  | zero => rw [rest_zero]
  | succ j ih =>
    have h1 := bias_expand hf ((gp_lt hN).2 j.lt_succ_self)
    have h2 : 0 ≤ SharpRisk.bias f (gp N j) (gp N (j+1)) :=
      intervalIntegral.integral_nonneg (gp_mono N j.le_succ) fun _ _ => sq_nonneg _
    have hc : Continuous fun x => f x ^ 2 := by fun_prop
    have e1 : (∫ x in (0:ℝ)..gp N (j+1), f x ^ 2) - (∫ x in (0:ℝ)..gp N j, f x ^ 2) =
        ∫ x in gp N j..gp N (j+1), f x ^ 2 :=
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have e2 : gp N (j+1) - gp N j = 1/N := by unfold gp; push_cast; ring
    have e3 : lev f n N j ^ 2 = n * ((prim f (gp N (j+1)) - prim f (gp N j))^2/(1/N)) := by
      rw [lev, mul_pow, nu_sq]; field_simp
    rw [h1, e2, ← e1] at h2
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h2
    unfold rest at ih ⊢
    rw [psum_succ, e3]
    linarith

end OracleCount.MenuOrder
