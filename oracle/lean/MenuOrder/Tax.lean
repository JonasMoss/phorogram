import MeshExcess.UpperCompare

/-! # Penalty and tax on the knots of a grid, for a general density

The upper bound for the equal grid, in units of cells. The density has the values α l on the cells
and the noise is g l. `osc α i j` is the range of α on i, …, j.

* `base`: the cost of the bin i, …, j-1, that is squared bias and squared noise.
* `taxed`: the base cost, a penalty 1/(j-i), and a tax `osc α i j` for each flagged end.
* `taxed_knot`: bins and slopes at the knots of the optimal chain.
* `taxed_price`: what penalty and tax cost. -/

open Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess

variable {α g : ℕ → ℝ} {i j k m : ℕ} {A : ℝ}

/-! ### The range of α -/

def osc (α : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if h : i ≤ j then (Finset.Icc i j).sup' ⟨i, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩ α -
    (Finset.Icc i j).inf' ⟨i, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩ α else 0

theorem sub_le_osc {l l' : ℕ} (h : l ∈ Finset.Icc i j) (h' : l' ∈ Finset.Icc i j) :
    α l - α l' ≤ osc α i j := by
  have hij : i ≤ j := (Finset.mem_Icc.1 h).1.trans (Finset.mem_Icc.1 h).2
  rw [osc, dite_eq_left hij]
  have := Finset.le_sup' α h
  have := Finset.inf'_le α h'
  linarith

theorem osc_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ l ∈ Finset.Icc i j, ∀ l' ∈ Finset.Icc i j, α l - α l' ≤ c) : osc α i j ≤ c := by
  unfold osc
  split_ifs with hij
  · have hne : (Finset.Icc i j).Nonempty := ⟨i, Finset.mem_Icc.2 ⟨le_rfl, hij⟩⟩
    obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_sup' hne α
    obtain ⟨l', hl', e'⟩ := Finset.exists_mem_eq_inf' hne α
    rw [e, e']; exact h l hl l' hl'
  · exact hc

theorem osc_nonneg (α : ℕ → ℝ) (i j : ℕ) : 0 ≤ osc α i j := by
  by_cases hij : i ≤ j
  · have h : i ∈ Finset.Icc i j := Finset.mem_Icc.2 ⟨le_rfl, hij⟩
    simpa using sub_le_osc (α := α) h h
  · rw [osc, dite_eq_right hij]

theorem osc_add (h1 : i ≤ k) (h2 : k ≤ j) : osc α i j ≤ osc α i k + osc α k j := by
  have n1 := osc_nonneg α i k
  have n2 := osc_nonneg α k j
  refine osc_le (by linarith) fun l hl l' hl' => ?_
  rw [Finset.mem_Icc] at hl hl'
  have k1 : k ∈ Finset.Icc i k := Finset.mem_Icc.2 ⟨h1, le_rfl⟩
  have k2 : k ∈ Finset.Icc k j := Finset.mem_Icc.2 ⟨le_rfl, h2⟩
  rcases le_total l k with a | a <;> rcases le_total l' k with b | b
  · linarith [sub_le_osc (α := α) (Finset.mem_Icc.2 ⟨hl.1, a⟩) (Finset.mem_Icc.2 ⟨hl'.1, b⟩)]
  · linarith [sub_le_osc (α := α) (Finset.mem_Icc.2 ⟨hl.1, a⟩) k1,
      sub_le_osc (α := α) k2 (Finset.mem_Icc.2 ⟨b, hl'.2⟩)]
  · linarith [sub_le_osc (α := α) k1 (Finset.mem_Icc.2 ⟨hl'.1, b⟩),
      sub_le_osc (α := α) (Finset.mem_Icc.2 ⟨a, hl.2⟩) k2]
  · linarith [sub_le_osc (α := α) (Finset.mem_Icc.2 ⟨a, hl.2⟩) (Finset.mem_Icc.2 ⟨b, hl'.2⟩)]

/-- Total variation of α up to j. -/
def var (α : ℕ → ℝ) (j : ℕ) : ℝ := ∑ l ∈ Finset.range j, |α (l+1) - α l|

theorem var_mono (α : ℕ → ℝ) : Monotone (var α) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => abs_nonneg _

theorem var_nonneg (α : ℕ → ℝ) (j : ℕ) : 0 ≤ var α j := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sub_le_var (h : i ≤ j) : |α j - α i| ≤ var α j - var α i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have e : var α (j+1) = var α j + |α (j+1) - α j| := Finset.sum_range_succ _ _
    have := abs_sub_le (α (j+1)) (α j) (α i)
    rw [e]; linarith

theorem osc_le_var (h : i ≤ j) : osc α i j ≤ var α j - var α i := by
  refine osc_le (sub_nonneg.2 (var_mono α h)) fun l hl l' hl' => ?_
  rw [Finset.mem_Icc] at hl hl'
  have a1 := var_mono α hl.1
  have a2 := var_mono α hl.2
  have a3 := var_mono α hl'.1
  have a4 := var_mono α hl'.2
  rcases le_total l l' with h | h
  · have := (abs_le.1 (sub_le_var (α := α) h)).1; linarith
  · have := (abs_le.1 (sub_le_var (α := α) h)).2; linarith

/-- The mean over a bin differs from a value on the bin by at most the range. -/
theorem slope_near (h : i < j) {l : ℕ} (hl : l ∈ Finset.Icc i j) :
    |slope α i j - α l| ≤ osc α i j := by
  have hp := len_pos h
  have e : slope α i j - α l = (∑ q ∈ Finset.Ico i j, (α q - α l))/((j:ℝ)-i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h.le,
      MeshExcess.slope, psum_sub _ h.le]
    field_simp
  rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ q ∈ Finset.Ico i j, |α q - α l| ≤ osc α i j := fun q hq => by
    have hq' : q ∈ Finset.Icc i j := Finset.Ico_subset_Icc_self hq
    exact abs_le.2 ⟨by linarith [sub_le_osc (α := α) hl hq'], sub_le_osc hq' hl⟩
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h.le, mul_comm]

/-! ### Costs -/

/-- Squared bias and squared noise of one bin, in units of cells. -/
def base (α g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (psum (fun l => α l ^ 2) j - psum (fun l => α l ^ 2) i) +
    ((psum g j - psum g i)^2 - (psum α j - psum α i)^2) / ((j:ℝ) - i)

/-- The flag of a point: large noise in one of the two cells next to it. -/
def mark (A : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if A < |g (k-1)| ∨ A < |g k| then 1 else 0

/-- Cost with penalty and tax. -/
def taxed (A : ℝ) (α g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  base α g i j + 1 / ((j:ℝ) - i) + osc α i j * (mark A g i + mark A g j)

theorem mark_nonneg (A : ℝ) (g : ℕ → ℝ) (k : ℕ) : 0 ≤ mark A g k := by
  unfold mark; split_ifs <;> norm_num

theorem mark_le_one (A : ℝ) (g : ℕ → ℝ) (k : ℕ) : mark A g k ≤ 1 := by
  unfold mark; split_ifs <;> norm_num

/-- The squared bias, as a sum of squares. -/
theorem bias_eq (α : ℕ → ℝ) (h : i < j) : ∑ l ∈ Finset.Ico i j, (α l - slope α i j)^2 =
    (psum (fun l => α l ^ 2) j - psum (fun l => α l ^ 2) i) -
      (psum α j - psum α i)^2 / ((j:ℝ) - i) := by
  have hp := len_pos h
  rw [psum_sub _ h.le]
  have e : ∑ l ∈ Finset.Ico i j, (α l - slope α i j)^2 = ∑ l ∈ Finset.Ico i j, α l ^ 2 -
      2*slope α i j * ∑ l ∈ Finset.Ico i j, α l + ((j:ℝ)-i) * slope α i j ^ 2 := by
    rw [Finset.mul_sum, ← Nat.cast_sub h.le, ← Nat.card_Ico, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e, ← psum_sub α h.le, MeshExcess.slope]; field_simp; ring

theorem base_eq (α g : ℕ → ℝ) (h : i < j) : base α g i j =
    ∑ l ∈ Finset.Ico i j, (α l - slope α i j)^2 + (psum g j - psum g i)^2 / ((j:ℝ) - i) := by
  rw [bias_eq α h, base]; ring

theorem base_nonneg (α g : ℕ → ℝ) (h : i < j) : 0 ≤ base α g i j := by
  have := len_pos h
  rw [base_eq α g h]; positivity

theorem base_le_taxed (A : ℝ) (α g : ℕ → ℝ) (h : i < j) : base α g i j ≤ taxed A α g i j := by
  have h1 := len_pos h
  have h2 := mark_nonneg A g i
  have h3 := mark_nonneg A g j
  have h4 := osc_nonneg α i j
  have : 0 ≤ 1 / ((j:ℝ) - i) + osc α i j * (mark A g i + mark A g j) := by positivity
  unfold taxed; linarith

/-! ### Knots -/

/-- The inequality at an optimal knot, with penalty e and tax τ. The jump of the means is at most
y. -/
theorem core {e τ a b P Q U W y : ℝ} (he : 0 ≤ e) (ha : 0 < a) (hb : 0 < b)
    (hy : |Q/b - P/a| ≤ y)
    (h : (U^2 - P^2)/a + (W^2 - Q^2)/b + e*(1/a + 1/b) ≤
      ((U+W)^2 - (P+Q)^2)/(a+b) + e*(1/(a+b)) + τ) :
    a*b/(a+b) * (W/b - U/a)^2 + e*(3/4 * ((a+b)/(a*b))) ≤ a*b/(a+b) * y^2 + τ := by
  have e1 : (U^2 - P^2)/a + (W^2 - Q^2)/b - ((U+W)^2 - (P+Q)^2)/(a+b) =
      a*b/(a+b) * (W/b - U/a)^2 - a*b/(a+b) * (Q/b - P/a)^2 := by field_simp; ring
  have e2 : 1/a + 1/b - 1/(a+b) - 3/4 * ((a+b)/(a*b)) = (a-b)^2 / (4*(a*b)*(a+b)) := by
    field_simp; ring
  have e3 : 0 ≤ (a-b)^2 / (4*(a*b)*(a+b)) := by positivity
  have h1 : (Q/b - P/a)^2 ≤ y^2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a*b/(a+b) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show 3/4 * ((a+b)/(a*b)) ≤ 1/a + 1/b - 1/(a+b) by linarith)
    he
  linarith

/-- The jump of the means of α at k. -/
theorem jump_le (h1 : i < k) (h2 : k < j) :
    |slope α k j - slope α i k| ≤ osc α i k + osc α k j := by
  have a := slope_near (α := α) h1 (Finset.mem_Icc.2 ⟨h1.le, le_rfl⟩)
  have b := slope_near (α := α) h2 (Finset.mem_Icc.2 ⟨le_rfl, h2.le⟩)
  calc |slope α k j - slope α i k| = |(slope α k j - α k) - (slope α i k - α k)| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

/-- Bins and slopes at the knots of the optimal chain. -/
theorem taxed_knot (h1 : i < k) (h2 : k < j)
    (h : taxed A α g i k + taxed A α g k j ≤ taxed A α g i j) :
    |slope g k j - slope g i k| ≤ 2 * (osc α i k + osc α k j) ∧
    1 / ((k:ℝ) - i) + 1 / ((j:ℝ) - k) ≤ 2 * (osc α i k + osc α k j) := by
  have ha := len_pos h1
  have hb := len_pos h2
  have hj := jump_le (α := α) h1 h2
  have o1 := osc_nonneg α i k
  have o2 := osc_nonneg α k j
  have o3 := osc_add (α := α) h1.le h2.le
  have f1 := mark_nonneg A g i
  have f2 := mark_nonneg A g j
  have f3 := mark_nonneg A g k
  have f4 := mark_le_one A g i
  have f5 := mark_le_one A g j
  unfold MeshExcess.slope at hj ⊢
  unfold taxed base at h
  have e1 : (j:ℝ) - i = ((k:ℝ) - i) + ((j:ℝ) - k) := by ring
  have e2 : psum g j - psum g i = (psum g k - psum g i) + (psum g j - psum g k) := by ring
  have e3 : psum α j - psum α i = (psum α k - psum α i) + (psum α j - psum α k) := by ring
  rw [e1, e2, e3] at h
  set a := (k:ℝ) - i
  set b := (j:ℝ) - k
  set y := osc α i k + osc α k j with hy
  have hy0 : 0 ≤ y := by positivity
  have ht : osc α i j * (mark A g i + mark A g j) ≤
      osc α i k * (mark A g i + mark A g k) + osc α k j * (mark A g k + mark A g j) + y := by
    have := mul_le_mul_of_nonneg_right o3 (add_nonneg f1 f2)
    have := mul_le_mul_of_nonneg_left f4 o2
    have := mul_le_mul_of_nonneg_left f5 o1
    have := mul_nonneg hy0 f3
    simp only [hy] at *
    nlinarith
  have hc := core (e := 1) (τ := y) zero_le_one ha hb hj (by linarith)
  set x := a*b/(a+b) with hx
  have hx0 : 0 < x := by positivity
  have ex : (a+b)/(a*b) = 1/x := by rw [hx]; field_simp
  rw [ex] at hc
  set κ := (psum g j - psum g k)/b - (psum g k - psum g i)/a
  have h5 : 1 ≤ 2*y*x := by
    by_contra hcon
    push Not at hcon
    have h6 : 1*(3/4*(1/x)) ≤ x*y^2 + y := by have := mul_nonneg hx0.le (sq_nonneg κ); linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hx0.le
    have h8 : 1*(3/4*(1/x))*x = 3/4 := by field_simp
    rw [h8] at h7
    have : 0 ≤ y*x := by positivity
    nlinarith
  have h6 : 1/x ≤ 2*y := by rw [div_le_iff₀ hx0]; exact h5
  constructor
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h7 : 0 ≤ 1*(3/4*(1/x)) := by positivity
    have h8 : κ^2 ≤ y^2 + y*(1/x) := by
      have : x*κ^2 ≤ x*(y^2 + y*(1/x)) := by
        have : x*(y^2 + y*(1/x)) = x*y^2 + y := by field_simp
        linarith
      exact le_of_mul_le_mul_left this hx0
    nlinarith
  · have : 1/a + 1/b = 1/x := by rw [hx]; field_simp; ring
    rw [this]; exact h6

/-! ### The price of penalty and tax -/

/-- Base cost with penalty e for each bin. -/
def pen (e : ℝ) (α g : ℕ → ℝ) (i j : ℕ) : ℝ := base α g i j + e * (1 / ((j:ℝ) - i))

/-- The ranges of the bins next to the knots add up to at most twice the variation. -/
theorem jumps_le (c : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (m : ℕ) :
    knotSum c (fun i k j => osc α i k + osc α k j) m ≤ 2 * var α m := by
  refine (knotSum_pair_le fun i j _ _ => osc_nonneg α i j).trans ?_
  have h : binSum c (osc α) m ≤ binSum c (fun i j => var α j - var α i) m :=
    binSum_mono fun i j h _ => osc_le_var h.le
  rw [binSum_telescope] at h
  have : var α 0 = 0 := by simp [var]
  linarith

theorem pen_inv {w : ℝ} (hw : 0 < w) (h1 : i < k) (h2 : k < j)
    (h : pen (w^2) α g i k + pen (w^2) α g k j ≤ pen (w^2) α g i j) :
    1 / ((k:ℝ) - i) + 1 / ((j:ℝ) - k) ≤ 2/w * (osc α i k + osc α k j) := by
  have ha := len_pos h1
  have hb := len_pos h2
  have hj := jump_le (α := α) h1 h2
  have o1 := osc_nonneg α i k
  have o2 := osc_nonneg α k j
  unfold MeshExcess.slope at hj
  unfold pen base at h
  have e1 : (j:ℝ) - i = ((k:ℝ) - i) + ((j:ℝ) - k) := by ring
  have e2 : psum g j - psum g i = (psum g k - psum g i) + (psum g j - psum g k) := by ring
  have e3 : psum α j - psum α i = (psum α k - psum α i) + (psum α j - psum α k) := by ring
  rw [e1, e2, e3] at h
  set a := (k:ℝ) - i
  set b := (j:ℝ) - k
  set y := osc α i k + osc α k j
  have hy0 : 0 ≤ y := by positivity
  have hc := core (e := w^2) (τ := 0) (sq_nonneg w) ha hb hj (by linarith)
  set x := a*b/(a+b) with hx
  have hx0 : 0 < x := by positivity
  have ex : (a+b)/(a*b) = 1/x := by rw [hx]; field_simp
  rw [ex] at hc
  have h6 : w^2*(3/4*(1/x)) ≤ x*y^2 := by
    have := mul_nonneg hx0.le (sq_nonneg ((psum g j - psum g k)/b - (psum g k - psum g i)/a))
    linarith
  have h7 := mul_le_mul_of_nonneg_right h6 hx0.le
  have h8 : w^2*(3/4*(1/x))*x = 3/4*w^2 := by field_simp
  rw [h8] at h7
  have h9 : w ≤ 2*(y*x) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg w]
  have : 1/a + 1/b = 1/x := by rw [hx]; field_simp; ring
  rw [this, div_le_iff₀ hx0, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hw]
  linarith

theorem pen_step {w : ℝ} (hw : 0 < w) (α g : ℕ → ℝ) (hm : 0 < m) :
    opt (pen (4*w^2) α g) m ≤ opt (pen (w^2) α g) m + 3*w^2 * (1/(m:ℝ)) + 12*w*var α m := by
  set c := pen (w^2) α g with hc
  have h1 := opt_le_binSum c (pen (4*w^2) α g) m
  have e : pen (4*w^2) α g = fun i j => c i j + 3*w^2 * (1 / ((j:ℝ) - i)) := by
    funext i j; simp only [hc, pen]; ring
  have h2 : binSum c (fun i j => 1 / ((j:ℝ) - i)) m ≤ 2/w * (2*var α m) + 1/(m:ℝ) := by
    refine (binSum_le_knotSum hm fun i j h _ => (one_div_pos.2 (len_pos h)).le).trans
      (add_le_add ?_ ?_)
    · refine (knotSum_mono' (h' := fun i k j => 2/w * (osc α i k + osc α k j))
        fun i k j h1 h2 _ h => pen_inv hw h1 h2 h).trans ?_
      rw [knotSum_mul c (fun i k j => osc α i k + osc α k j)]
      exact mul_le_mul_of_nonneg_left (jumps_le c α m) (by positivity)
    · split_ifs
      · simp
      · positivity
  rw [e, binSum_add, binSum_mul, binSum_self] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*w^2 by positivity)
  have h4 : 3*w^2 * (2/w * (2*var α m) + 1/(m:ℝ)) = 12*w*var α m + 3*w^2 * (1/(m:ℝ)) := by
    field_simp; ring
  rw [e]
  linarith

theorem pen_price (α g : ℕ → ℝ) (hm : 0 < m) :
    opt (pen 1 α g) m ≤ opt (base α g) m + 12*var α m + 1/(m:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv := var_nonneg α m
  have h1 (J : ℕ) : opt (pen 1 α g) m ≤ opt (pen (((1/2:ℝ)^J)^2) α g) m +
      (1 - ((1/2:ℝ)^J)^2) * (1/(m:ℝ)) + 12*(1 - (1/2:ℝ)^J)*var α m := by
    induction J with
    | zero => simp
    | succ J ih =>
      have h2 := pen_step (w := (1/2:ℝ)^(J+1)) (by positivity) α g hm
      have e : 4*((1/2:ℝ)^(J+1))^2 = ((1/2:ℝ)^J)^2 := by rw [pow_succ]; ring
      rw [e] at h2
      refine ih.trans ?_
      have e2 : (1/2:ℝ)^J = 2*(1/2:ℝ)^(J+1) := by rw [pow_succ]; ring
      set w := (1/2:ℝ)^(J+1)
      rw [e2] at h2 ⊢
      linarith
  have h2 (J : ℕ) : opt (pen 1 α g) m ≤
      (opt (base α g) m + 12*var α m + 1/(m:ℝ)) + (1/2:ℝ)^J * m := by
    refine (h1 J).trans ?_
    set w := (1/2:ℝ)^J with hw
    have hw0 : 0 < w := by positivity
    have hw1 : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 := opt_le_binSum (base α g) (pen (w^2) α g) m
    have h4 : binSum (base α g) (pen (w^2) α g) m ≤ opt (base α g) m + w^2 * m := by
      have h5 : binSum (base α g) (pen (w^2) α g) m ≤
          binSum (base α g) (fun i j => base α g i j + w^2 * ((j:ℝ) - i)) m := by
        refine binSum_mono fun i j h _ => ?_
        have h6 := one_le_len h
        unfold pen
        have : 1 / ((j:ℝ) - i) ≤ (j:ℝ) - i := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have := mul_le_mul_of_nonneg_left this (sq_nonneg w)
        linarith
      rw [binSum_add, binSum_mul, binSum_self, binSum_telescope _ (fun j => (j:ℝ))] at h5
      simpa using h5
    have h7 : w^2 ≤ w := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right h7 hm'.le
    have h9 : 0 ≤ w^2 * (1/(m:ℝ)) := by positivity
    have h10 : 0 ≤ 12*w*var α m := by positivity
    linarith
  have h3 : Tendsto (fun J : ℕ => (opt (base α g) m + 12*var α m + 1/(m:ℝ)) + (1/2:ℝ)^J * m)
      atTop (𝓝 ((opt (base α g) m + 12*var α m + 1/(m:ℝ)) + 0 * m)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).const_add _
  rw [zero_mul, add_zero] at h3
  exact ge_of_tendsto' h3 h2

theorem taxed_price (A : ℝ) (α g : ℕ → ℝ) (hm : 0 < m) :
    opt (taxed A α g) m ≤ opt (base α g) m + 14*var α m + 1/(m:ℝ) := by
  have h1 := opt_le_binSum (pen 1 α g) (taxed A α g) m
  have h2 : binSum (pen 1 α g) (taxed A α g) m ≤
      binSum (pen 1 α g) (fun i j => pen 1 α g i j + 2 * (var α j - var α i)) m := by
    refine binSum_mono fun i j h _ => ?_
    have h4 := mark_le_one A g i
    have h5 := mark_le_one A g j
    have h6 := osc_nonneg α i j
    have h7 := osc_le_var (α := α) h.le
    unfold pen taxed
    nlinarith
  rw [binSum_add, binSum_mul _ (fun i j => var α j - var α i), binSum_self,
    binSum_telescope _ (var α)] at h2
  have h3 := pen_price α g hm
  have : var α 0 = 0 := by simp [var]
  linarith

end OracleCount.MenuOrder
