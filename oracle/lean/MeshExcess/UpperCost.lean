module

public import MeshExcess.Basic
public import SharpRisk.FewBins

/-! # Penalty and tax on the knots

`oracle/notes/wip/mesh-upper.md`, section 3. In units of cells the cost depends on one number η.

* `baseCost`: η² n³/12 + S²/n for a bin of n cells with noise S. It is `modelCost 1 1 δ` if
  η² = δ³ (`baseCost_eq`).
* `flag g k`: 1 if the cell to the left of k has noise above 8, else 0.
* `taxCost`: the base cost, a penalty 1/n for each bin, and a tax η n for each flagged end.
* `tax_knot`: Lemma 2, the bins and slopes at the knots of the optimal chain of `taxCost`.
* `tax_price`: Lemma 3, penalty and tax cost at most a constant times η per cell. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {η : ℝ} {g : ℕ → ℝ} {i j k m : ℕ}

/-- Sum of the noise of the first k cells. -/
def psum (g : ℕ → ℝ) (k : ℕ) : ℝ := ∑ l ∈ Finset.range k, g l

theorem psum_zero (g : ℕ → ℝ) : psum g 0 = 0 := by simp [psum]

theorem psum_succ (g : ℕ → ℝ) (k : ℕ) : psum g (k+1) = psum g k + g k := by
  rw [psum, Finset.sum_range_succ, psum]

theorem psum_sub (g : ℕ → ℝ) (h : i ≤ j) : psum g j - psum g i = ∑ l ∈ Finset.Ico i j, g l :=
  (Finset.sum_Ico_eq_sub g h).symm

theorem psum_measurable (k : ℕ) : Measurable fun g : ℕ → ℝ => psum g k := by
  unfold psum; fun_prop

/-- Cost of one bin in units of cells. -/
def baseCost (η : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  η^2 * ((j:ℝ) - i)^3 / 12 + (psum g j - psum g i)^2 / ((j:ℝ) - i)

/-- The tax flag of a point. -/
def flag (g : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else if 8 < |g (k-1)| then 1 else 0

/-- Cost with penalty and tax. -/
def taxCost (η : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  baseCost η g i j + 1 / ((j:ℝ) - i) + η * ((j:ℝ) - i) * (flag g i + flag g j)

/-- Slope of a bin. -/
def slope (g : ℕ → ℝ) (i j : ℕ) : ℝ := (psum g j - psum g i) / ((j:ℝ) - i)

theorem flag_nonneg (g : ℕ → ℝ) (k : ℕ) : 0 ≤ flag g k := by
  unfold flag; split_ifs <;> norm_num

theorem flag_le_one (g : ℕ → ℝ) (k : ℕ) : flag g k ≤ 1 := by
  unfold flag; split_ifs <;> norm_num

theorem flag_measurable (k : ℕ) : Measurable fun g : ℕ → ℝ => flag g k := by
  unfold flag
  split_ifs
  · exact measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      measurable_const

theorem baseCost_measurable (η : ℝ) (i j : ℕ) : Measurable fun g => baseCost η g i j := by
  unfold baseCost
  exact (((((psum_measurable j).sub (psum_measurable i)).pow_const 2).div_const _).const_add _)

theorem taxCost_measurable (η : ℝ) (i j : ℕ) : Measurable fun g => taxCost η g i j := by
  unfold taxCost
  exact ((baseCost_measurable η i j).add_const _).add
    (((flag_measurable i).add (flag_measurable j)).const_mul _)

theorem baseCost_eq {δ : ℝ} (hη : η^2 = δ^3) (g : ℕ → ℝ) (h : i ≤ j) :
    modelCost 1 1 δ g i j = baseCost η g i j := by
  unfold modelCost baseCost
  rw [← psum_sub g h, mul_pow, ← hη]; ring

theorem len_pos (h : i < j) : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)

theorem one_le_len (h : i < j) : (1:ℝ) ≤ (j:ℝ) - i := by
  have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  linarith

theorem baseCost_nonneg (η : ℝ) (g : ℕ → ℝ) (h : i < j) : 0 ≤ baseCost η g i j := by
  have := len_pos h
  unfold baseCost; positivity

theorem base_le_tax (hη : 0 ≤ η) (g : ℕ → ℝ) (h : i < j) : baseCost η g i j ≤ taxCost η g i j := by
  have h1 := len_pos h
  have h2 := flag_nonneg g i
  have h3 := flag_nonneg g j
  have : 0 ≤ 1 / ((j:ℝ) - i) + η * ((j:ℝ) - i) * (flag g i + flag g j) := by positivity
  unfold taxCost; linarith

/-! ### Optimal knots -/

/-- The change of the cost if a bin is cut into lengths a and b with noise A and B. -/
theorem cut_change (η : ℝ) {a b : ℝ} (A B : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (η^2 * a^3 / 12 + A^2 / a) + (η^2 * b^3 / 12 + B^2 / b) -
      (η^2 * (a+b)^3 / 12 + (A+B)^2 / (a+b)) =
    (a + b) * (a*b * ((B/b - A/a) / (a+b))^2 - η^2 * (a*b) / 4) := by
  field_simp; ring

theorem inv_change {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) * (3/4 / (a*b)) ≤ 1/a + 1/b - 1/(a+b) := by
  have e : 1/a + 1/b - 1/(a+b) - (a + b) * (3/4 / (a*b)) = (a-b)^2 / (4*(a*b)*(a+b)) := by
    field_simp; ring
  have : 0 ≤ (a-b)^2 / (4*(a*b)*(a+b)) := by positivity
  linarith

/-- The inequality at an optimal knot with penalty e and tax τ. -/
theorem knot_core {e τ a b A B : ℝ} (he : 0 ≤ e) (ha : 0 < a) (hb : 0 < b)
    (h : (η^2 * a^3 / 12 + A^2 / a) + (η^2 * b^3 / 12 + B^2 / b) + e*(1/a + 1/b) ≤
      (η^2 * (a+b)^3 / 12 + (A+B)^2 / (a+b)) + e*(1/(a+b)) + τ*(a+b)) :
    a*b * ((B/b - A/a) / (a+b))^2 + e*(3/4 / (a*b)) ≤ η^2 * (a*b) / 4 + τ := by
  have h1 := cut_change η A B ha hb
  have h2 := mul_le_mul_of_nonneg_left (inv_change ha hb) he
  have h3 : 0 < a + b := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  linarith

/-- **Lemma 2.** Bins and slopes at the knots of the optimal chain. -/
theorem tax_knot (hη : 0 < η) (g : ℕ → ℝ) (h1 : i < k) (h2 : k < j)
    (h : taxCost η g i k + taxCost η g k j ≤ taxCost η g i j) :
    1 ≤ 2 * η * (((k:ℝ) - i) * ((j:ℝ) - k)) ∧
    |slope g k j - slope g i k| ≤ 3/2 * η * ((j:ℝ) - i) ∧
    1 / ((k:ℝ) - i) + 1 / ((j:ℝ) - k) ≤ 2 * η * ((j:ℝ) - i) := by
  have ha := len_pos h1
  have hb := len_pos h2
  unfold taxCost baseCost at h
  unfold slope
  have e1 : (j:ℝ) - i = ((k:ℝ) - i) + ((j:ℝ) - k) := by ring
  have e2 : psum g j - psum g i = (psum g k - psum g i) + (psum g j - psum g k) := by ring
  rw [e1, e2] at h
  rw [e1]
  set a := (k:ℝ) - i
  set b := (j:ℝ) - k
  set A := psum g k - psum g i
  set B := psum g j - psum g k
  have f1 := flag_nonneg g i
  have f2 := flag_nonneg g j
  have f3 := flag_nonneg g k
  have f4 := flag_le_one g i
  have f5 := flag_le_one g j
  have h3 : a*b * ((B/b - A/a) / (a+b))^2 + 1*(3/4 / (a*b)) ≤ η^2 * (a*b) / 4 + η := by
    refine knot_core zero_le_one ha hb ?_
    have h4 : 0 ≤ η * (b * (1 - flag g i) + a * (1 - flag g j) + (a + b) * flag g k) := by
      have := sub_nonneg.2 f4
      have := sub_nonneg.2 f5
      positivity
    linarith
  have hab : 0 < a*b := by positivity
  have hs : 0 ≤ a*b * ((B/b - A/a) / (a+b))^2 := by positivity
  have h5 : 1 ≤ 2*η*(a*b) := by
    by_contra hc
    push Not at hc
    have h6 : 3/4 ≤ (η^2 * (a*b) / 4 + η) * (a*b) := by
      rw [← div_le_iff₀ hab]; linarith
    have h7 : 0 < η * (a*b) := by positivity
    nlinarith
  refine ⟨h5, ?_, ?_⟩
  · have h6 : ((B/b - A/a) / (a+b))^2 ≤ (3/2*η)^2 := by
      have h7 : a*b * ((B/b - A/a) / (a+b))^2 ≤ a*b * (3/2*η)^2 := by
        have h8 : 0 ≤ 1*(3/4 / (a*b)) := by positivity
        nlinarith
      exact le_of_mul_le_mul_left h7 hab
    have h7 := abs_le_of_sq_le_sq h6 (by positivity)
    have h9 : 0 < a + b := by positivity
    rwa [abs_div, abs_of_pos h9, div_le_iff₀ h9] at h7
  · have h6 : 1/a + 1/b = (a+b)/(a*b) := by field_simp; ring
    rw [h6, div_le_iff₀ hab]
    have : 0 < a + b := by positivity
    nlinarith

/-! ### The price of penalty and tax -/

/-- Base cost with penalty e for each bin. -/
def penCost (η e : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ := baseCost η g i j + e * (1 / ((j:ℝ) - i))

theorem pen_knot (hη : 0 < η) {w : ℝ} (hw : 0 < w) (g : ℕ → ℝ) (h1 : i < k) (h2 : k < j)
    (h : penCost η (w^2) g i k + penCost η (w^2) g k j ≤ penCost η (w^2) g i j) :
    1 / ((k:ℝ) - i) + 1 / ((j:ℝ) - k) ≤ η / w * ((j:ℝ) - i) := by
  have ha := len_pos h1
  have hb := len_pos h2
  unfold penCost baseCost at h
  have e1 : (j:ℝ) - i = ((k:ℝ) - i) + ((j:ℝ) - k) := by ring
  have e2 : psum g j - psum g i = (psum g k - psum g i) + (psum g j - psum g k) := by ring
  rw [e1, e2] at h
  rw [e1]
  set a := (k:ℝ) - i
  set b := (j:ℝ) - k
  set A := psum g k - psum g i
  set B := psum g j - psum g k
  have h3 := knot_core (η := η) (e := w^2) (τ := 0) (A := A) (B := B)
    (by positivity) ha hb (by linarith)
  have hab : 0 < a*b := by positivity
  have hs : 0 ≤ a*b * ((B/b - A/a) / (a+b))^2 := by positivity
  have h4 : w^2 * (3/4) ≤ (η^2 * (a*b) / 4) * (a*b) := by
    rw [← div_le_iff₀ hab, mul_div_assoc]; linarith
  have h5 : w ≤ η * (a*b) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg w]
  have h6 : 1/a + 1/b = (a+b)/(a*b) := by field_simp; ring
  have h7 : 0 < a + b := by positivity
  rw [h6, div_le_iff₀ hab, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hw]
  nlinarith

theorem pen_step (hη : 0 < η) {w : ℝ} (hw : 0 < w) (g : ℕ → ℝ) (hm : 0 < m) :
    opt (penCost η (4*w^2) g) m ≤
      opt (penCost η (w^2) g) m + 3*w^2 * (1/(m:ℝ)) + 6*w*(η*m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set c := penCost η (w^2) g with hc
  have h1 := opt_le_binSum c (penCost η (4*w^2) g) m
  have e : penCost η (4*w^2) g = fun i j => c i j + 3*w^2 * (1 / ((j:ℝ) - i)) := by
    funext i j; simp only [hc, penCost]; ring
  have h2 : binSum c (fun i j => 1 / ((j:ℝ) - i)) m ≤ η/w * (2*m) + 1/(m:ℝ) := by
    refine (binSum_le_knotSum hm fun i j h _ => (one_div_pos.2 (len_pos h)).le).trans
      (add_le_add ?_ ?_)
    · refine (knotSum_mono' (h' := fun i _ j => η/w * ((j:ℝ) - i))
        fun i k j h1 h2 _ h => pen_knot hη hw g h1 h2 h).trans ?_
      rw [knotSum_mul]
      exact mul_le_mul_of_nonneg_left (knotSum_length c m) (by positivity)
    · split_ifs
      · simp
      · positivity
  rw [e, binSum_add, binSum_mul, binSum_self] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*w^2 by positivity)
  have h4 : 3*w^2 * (η/w * (2*m) + 1/(m:ℝ)) = 6*w*(η*m) + 3*w^2 * (1/(m:ℝ)) := by
    field_simp; ring
  rw [e]
  linarith

theorem pen_price (hη : 0 < η) (g : ℕ → ℝ) (hm : 0 < m) :
    opt (penCost η 1 g) m ≤ opt (baseCost η g) m + 6*(η*m) + 1/(m:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 (J : ℕ) : opt (penCost η 1 g) m ≤ opt (penCost η (((1/2:ℝ)^J)^2) g) m +
      (1 - ((1/2:ℝ)^J)^2) * (1/(m:ℝ)) + 6*(1 - (1/2:ℝ)^J)*(η*m) := by
    induction J with
    | zero => simp
    | succ J ih =>
      have h2 := pen_step hη (w := (1/2:ℝ)^(J+1)) (by positivity) g hm
      have e : 4*((1/2:ℝ)^(J+1))^2 = ((1/2:ℝ)^J)^2 := by rw [pow_succ]; ring
      rw [e] at h2
      refine ih.trans ?_
      have e2 : (1/2:ℝ)^J = 2*(1/2:ℝ)^(J+1) := by rw [pow_succ]; ring
      set w := (1/2:ℝ)^(J+1)
      rw [e2] at h2 ⊢
      linarith
  have h2 (J : ℕ) : opt (penCost η 1 g) m ≤
      (opt (baseCost η g) m + 6*(η*m) + 1/(m:ℝ)) + (1/2:ℝ)^J * m := by
    refine (h1 J).trans ?_
    set w := (1/2:ℝ)^J with hw
    have hw0 : 0 < w := by positivity
    have hw1 : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 := opt_le_binSum (baseCost η g) (penCost η (w^2) g) m
    have h4 : binSum (baseCost η g) (penCost η (w^2) g) m ≤ opt (baseCost η g) m + w^2 * m := by
      have h5 : binSum (baseCost η g) (penCost η (w^2) g) m ≤
          binSum (baseCost η g) (fun i j => baseCost η g i j + w^2 * ((j:ℝ) - i)) m := by
        refine binSum_mono fun i j h _ => ?_
        have h6 := one_le_len h
        unfold penCost
        have : 1 / ((j:ℝ) - i) ≤ (j:ℝ) - i := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have := mul_le_mul_of_nonneg_left this (sq_nonneg w)
        linarith
      rw [binSum_add, binSum_mul, binSum_self, binSum_telescope _ (fun j => (j:ℝ))] at h5
      simpa using h5
    have h7 : w^2 ≤ w := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right h7 hm'.le
    have h9 : 0 ≤ w^2 * (1/(m:ℝ)) := by positivity
    have h10 : 0 ≤ 6*w*(η*m) := by positivity
    linarith
  have h3 : Tendsto (fun J : ℕ => (opt (baseCost η g) m + 6*(η*m) + 1/(m:ℝ)) + (1/2:ℝ)^J * m)
      atTop (𝓝 ((opt (baseCost η g) m + 6*(η*m) + 1/(m:ℝ)) + 0 * m)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).const_add _
  rw [zero_mul, add_zero] at h3
  exact ge_of_tendsto' h3 h2

/-- **Lemma 3.** The price of penalty and tax. -/
theorem tax_price (hη : 0 < η) (g : ℕ → ℝ) (hm : 0 < m) :
    opt (taxCost η g) m ≤ opt (baseCost η g) m + 8*(η*m) + 1/(m:ℝ) := by
  have h1 := opt_le_binSum (penCost η 1 g) (taxCost η g) m
  have h2 : binSum (penCost η 1 g) (taxCost η g) m ≤
      binSum (penCost η 1 g) (fun i j => penCost η 1 g i j + 2*η * ((j:ℝ) - i)) m := by
    refine binSum_mono fun i j h _ => ?_
    have h3 := len_pos h
    have h4 := flag_le_one g i
    have h5 := flag_le_one g j
    have h6 : 0 ≤ η * ((j:ℝ) - i) := by positivity
    unfold penCost taxCost
    nlinarith
  rw [binSum_add, binSum_mul, binSum_self, binSum_telescope _ (fun j => (j:ℝ))] at h2
  have h3 := pen_price hη g hm
  simp only [Nat.cast_zero, sub_zero] at h2
  linarith

end OracleCount.MeshExcess
