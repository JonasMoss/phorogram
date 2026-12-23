module

public import SampleMenu.Chain

/-! # Windows whose points are close to each other

Two windows a and b of m cells, with |a i - b i| ≤ τ d and cells of length at least d/2. If f is
nearly linear there, the best costs differ by a factor 1 + 3ε and by the count errors between
a i and b i. The same holds for the end errors. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n m : ℕ} {a b : ℕ → ℝ} {d τ ε e α β L : ℝ} {W : ℕ → ℝ}

/-- The hypotheses. W i bounds the squared count error between a i and b i. -/
structure Close (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (a b : ℕ → ℝ) (m : ℕ)
    (d τ ε e α β L : ℝ) (W : ℕ → ℝ) : Prop where
  wa : Win a m
  wb : Win b m
  d_pos : 0 < d
  ε_pos : 0 < ε
  ε_le : ε ≤ 1/3
  τε : 8*τ ≤ ε
  near : ∀ i ≤ m, |a i - b i| ≤ τ * d
  cell_a : ∀ i j, i < j → j ≤ m → d/2 ≤ a j - a i
  cell_b : ∀ i j, i < j → j ≤ m → d/2 ≤ b j - b i
  len_a : a m - a 0 ≤ L
  len_b : b m - b 0 ≤ L
  lin_a : ∀ y ∈ Icc (a 0) (a m), |f y - (α + β*y)| ≤ e
  lin_b : ∀ y ∈ Icc (b 0) (b m), |f y - (α + β*y)| ≤ e
  err : ∀ i ≤ m, (n * (cdfErr f X (a i) - cdfErr f X (b i)))^2 ≤ W i

/-- The bias error of one bin. -/
def linErr (β e L : ℝ) : ℝ := L * (2*|β| * L*(2*e) + (2*e)^2)

variable {X : Fin n → ℝ}

theorem Close.symm (h : Close f X a b m d τ ε e α β L W) : Close f X b a m d τ ε e α β L W :=
  { wa := h.wb, wb := h.wa, d_pos := h.d_pos, ε_pos := h.ε_pos, ε_le := h.ε_le, τε := h.τε,
    near := fun i hi => by rw [abs_sub_comm]; exact h.near i hi
    cell_a := h.cell_b, cell_b := h.cell_a, len_a := h.len_b, len_b := h.len_a
    lin_a := h.lin_b, lin_b := h.lin_a
    err := fun i hi => le_of_eq_of_le (by ring) (h.err i hi) }

theorem Close.W_nonneg (h : Close f X a b m d τ ε e α β L W) {i : ℕ} (hi : i ≤ m) : 0 ≤ W i :=
  (sq_nonneg _).trans (h.err i hi)

theorem Close.length (h : Close f X a b m d τ ε e α β L W) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    |(a j - a i) - (b j - b i)| ≤ ε/2 * (b j - b i) := by
  have h1 := abs_le.1 (h.near i (hij.le.trans hj))
  have h2 := abs_le.1 (h.near j hj)
  have h3 := h.cell_b i j hij hj
  have h4 := mul_le_mul_of_nonneg_right h.τε h.d_pos.le
  have h5 := mul_le_mul_of_nonneg_left h3 h.ε_pos.le
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The charge of one bin. -/
theorem Close.charge (h : Close f X a b m d τ ε e α β L W) (hn : 0 < n) {i j : ℕ} (hij : i < j)
    (hj : j ≤ m) : n * massErr f X (a i) (a j) ^ 2 / (a j - a i) ≤
      (1+3*ε) * (n * massErr f X (b i) (b j) ^ 2 / (b j - b i)) +
        16/(ε*(n*d)) * W i + 16/(ε*(n*d)) * W j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hε := h.ε_pos
  have hd := h.d_pos
  have hi := hij.le.trans hj
  have h1 := h.cell_b i j hij hj
  have hv : 0 < b j - b i := by linarith
  have hv' : 0 < a j - a i := by linarith [h.cell_a i j hij hj]
  have h2 := (abs_le.1 (h.length hij hj)).1
  have h3 := h.W_nonneg hi
  have h4 := h.W_nonneg hj
  set x := (n:ℝ) * (cdfErr f X (a j) - cdfErr f X (b j))
  set y := (n:ℝ) * (cdfErr f X (a i) - cdfErr f X (b i))
  set A := (n:ℝ) * massErr f X (b i) (b j)
  have e1 : (n:ℝ) * massErr f X (a i) (a j) = A + x - y := by
    simp only [A, x, y]
    rw [massErr_cdf f X (h.wa.lt i j hij hj).le, massErr_cdf f X (h.wb.lt i j hij hj).le]; ring
  have e2 (z v : ℝ) : n * z^2 / v = (n*z)^2/(n*v) := by field_simp
  have e3 : W i + W j = (W i + W j) * (n*(1/n)) := by field_simp
  have h5 := charge_round (A := A) (a := x) (b := y) (n := n) (U := 1/n) (v := b j - b i)
    (v' := a j - a i) (ω := W i + W j) hn' hv hε h.ε_le (by nlinarith)
    (by rw [← e3]; linarith [h.err j hj]) (by rw [← e3]; linarith [h.err i hi])
  rw [e2, e2, e1]
  refine h5.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have h6 : 1/(n:ℝ)/(b j - b i) ≤ 2/(n*d) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc 8*(W i + W j)/ε * (1/n/(b j - b i)) ≤ 8*(W i + W j)/ε * (2/(n*d)) := by gcongr
    _ = _ := by field_simp; ring

/-- The bias of one bin. -/
theorem Close.bias_le (h : Close f X a b m d τ ε e α β L W) (hf : Continuous f) (he : 0 ≤ e)
    {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    SharpRisk.bias f (a i) (a j) ≤ (1+3*ε) * SharpRisk.bias f (b i) (b j) + 3 * linErr β e L := by
  have hε := h.ε_pos
  have hi := hij.le.trans hj
  have key {q : ℕ → ℝ} (hq : Win q m) (hL : q m - q 0 ≤ L)
      (hl : ∀ y ∈ Icc (q 0) (q m), |f y - (α + β*y)| ≤ e) :
      |SharpRisk.bias f (q i) (q j) - β^2*(q j - q i)^3/12| ≤ linErr β e L := by
    have h1 := hq.lt i j hij hj
    have h0 := hq.le (Nat.zero_le i) hi
    have h2 := hq.le hj le_rfl
    refine (bias_near hf h1 fun y hy => hl y ⟨h0.trans hy.1, hy.2.trans h2⟩).trans ?_
    have h3 : q j - q i ≤ L := by linarith
    have h4 : 0 ≤ q j - q i := by linarith
    have h5 : 0 ≤ L := h4.trans h3
    unfold linErr
    gcongr
  have ha := abs_le.1 (key h.wa h.len_a h.lin_a)
  have hb := abs_le.1 (key h.wb h.len_b h.lin_b)
  have hE : 0 ≤ linErr β e L := by linarith [ha.1, ha.2]
  have h1 := (abs_le.1 (h.length hij hj)).2
  have hv : 0 < b j - b i := by linarith [h.cell_b i j hij hj, h.d_pos]
  have hv' : 0 < a j - a i := by linarith [h.cell_a i j hij hj, h.d_pos]
  have h2 : (a j - a i)^3 ≤ (1+3*ε) * (b j - b i)^3 := by
    have h3 : a j - a i ≤ (1+ε/2) * (b j - b i) := by linarith
    refine (pow_le_pow_left₀ hv'.le h3 3).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := h.ε_le
    nlinarith [mul_pos hε hε]
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
  have h5 : (1+3*ε) * linErr β e L ≤ 2 * linErr β e L :=
    mul_le_mul_of_nonneg_right (by linarith [h.ε_le]) hE
  have h6 := mul_le_mul_of_nonneg_left hb.1 (by linarith : 0 ≤ 1+3*ε)
  linarith [ha.2]

/-- **The best costs of two close windows.** -/
theorem Close.opt_le (h : Close f X a b m d τ ε e α β L W) (hf : Continuous f) (hn : 0 < n)
    (he : 0 ≤ e) : opt (meshCost f X a) m ≤ (1+3*ε) * opt (meshCost f X b) m +
      (32/(ε*(n*d)) * ∑ i ∈ Finset.range (m+1), W i + 3*(m+1)*(n*linErr β e L)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hε := h.ε_pos
  have hd := h.d_pos
  have hL : 0 ≤ L := by linarith [h.wa.le (Nat.zero_le m) le_rfl, h.len_a]
  have hE : 0 ≤ linErr β e L := by unfold linErr; positivity
  let E (i : ℕ) : ℝ := if i ≤ m then 16/(ε*(n*d)) * W i + 3/2*(n*linErr β e L) else 0
  have hE0 (i : ℕ) : 0 ≤ E i := by
    simp only [E]; split_ifs with hi
    · have := h.W_nonneg hi; positivity
    · exact le_rfl
  have h1 := opt_ends (c := meshCost f X b) (c' := meshCost f X a) (A := 1+3*ε) (m := m) hE0
    fun i j hij hj => by
      have hi := hij.le.trans hj
      rw [meshCost_split hf X (h.wa.lt i j hij hj), meshCost_split hf X (h.wb.lt i j hij hj)]
      have h2 := h.charge hn hij hj
      have h3 := mul_le_mul_of_nonneg_left (h.bias_le hf he hij hj) hn'.le
      simp only [E, hi, hj, ite_true]
      linarith
  refine h1.trans (add_le_add le_rfl (le_of_eq ?_))
  have h2 : ∑ i ∈ Finset.range (m+1), E i =
      ∑ i ∈ Finset.range (m+1), (16/(ε*(n*d)) * W i + 3/2*(n*linErr β e L)) :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range_succ_iff.1 hi)
  rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  push_cast; ring

/-- **The end errors of two close windows.** -/
theorem Close.winErr_le (h : Close f X a b m d τ ε e α β L W) (hn : 0 < n) (hm : 0 < m) :
    winErr f X a m ≤ 2 * winErr f X b m +
      32/(ε*(n*d)) * ∑ i ∈ Finset.range (m+1), W i := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hε := h.ε_pos
  have hd := h.d_pos
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hp := winErr_parts f X h.wb
  set Q := 16/(ε*(n*d)) * ∑ i ∈ Finset.range (m+1), W i
  have hW {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
      16/(ε*(n*d)) * W i + 16/(ε*(n*d)) * W j ≤ Q := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_pair hij.ne]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun k hk _ =>
      h.W_nonneg (Finset.mem_range_succ_iff.1 hk)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact Finset.mem_range_succ_iff.2 (by omega)
  have hc {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
      n * massErr f X (a i) (a j) ^ 2 / (a j - a i) ≤
        2 * (n * massErr f X (b i) (b j) ^ 2 / (b j - b i)) + Q := by
    have h1 : 0 ≤ n * massErr f X (b i) (b j) ^ 2 / (b j - b i) :=
      div_nonneg (by positivity) (sub_nonneg.2 (h.wb.lt i j hij hj).le)
    have h2 : (1+3*ε) * (n * massErr f X (b i) (b j) ^ 2 / (b j - b i)) ≤
        2 * (n * massErr f X (b i) (b j) ^ 2 / (b j - b i)) :=
      mul_le_mul_of_nonneg_right (by linarith [h.ε_le]) h1
    linarith [h.charge hn hij hj, hW hij hj]
  have e : 32/(ε*(n*d)) * ∑ i ∈ Finset.range (m+1), W i = Q + Q := by simp only [Q]; ring
  rw [e, winErr, winErr]
  have h1 : (⨆ j : Fin m, n * massErr f X (a 0) (a (j+1)) ^ 2 / (a (j+1) - a 0)) ≤
      2 * (⨆ j : Fin m, n * massErr f X (b 0) (b (j+1)) ^ 2 / (b (j+1) - b 0)) + Q :=
    ciSup_le fun j => (hc (Nat.succ_pos _) j.isLt).trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range fun j : Fin m =>
        n * massErr f X (b 0) (b (j+1)) ^ 2 / (b (j+1) - b 0)) j) zero_le_two) le_rfl)
  have h2 : (⨆ i : Fin m, n * massErr f X (a i) (a m) ^ 2 / (a m - a i)) ≤
      2 * (⨆ i : Fin m, n * massErr f X (b i) (b m) ^ 2 / (b m - b i)) + Q :=
    ciSup_le fun i => (hc i.isLt le_rfl).trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range fun i : Fin m =>
        n * massErr f X (b i) (b m) ^ 2 / (b m - b i)) i) zero_le_two) le_rfl)
  linarith

end OracleCount.SampleMenu
