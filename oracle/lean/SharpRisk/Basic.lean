module

public import GeneralPilot.Compact
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The sharp oracle risk: shared definitions

* `opt c m`: least cost of a chain 0 = i₀ < … < i_r = m with step costs c.
* `modelRisk`, `sharpC`: the Gaussian grid problem and the universal constant.
* `blockCost`, `blockOpt`: the scaled loss on one block of [0,1] with knots on a mesh.
* `BlockBounds`: the count errors that the comparison of partitions needs.

The proof is in `oracle/notes/sharp-risk-lean.md`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-! ### Chains -/

/-- Least cost of a chain 0 = i₀ < i₁ < … < i_r = m, where the step i → j costs c i j. -/
def opt (c : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => Finset.univ.inf' ⟨(0 : Fin (m+1)), Finset.mem_univ _⟩
      fun i : Fin (m+1) => opt c i + c i (m+1)
termination_by m => m
decreasing_by exact i.isLt

theorem opt_zero (c : ℕ → ℕ → ℝ) : opt c 0 = 0 := by rw [opt]

theorem opt_le (c : ℕ → ℕ → ℝ) {i j : ℕ} (h : i < j) : opt c j ≤ opt c i + c i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  rw [opt]
  exact Finset.inf'_le (f := fun i : Fin (m+1) => opt c i + c i (m+1)) (Finset.mem_univ ⟨i, h⟩)

theorem opt_eq (c : ℕ → ℕ → ℝ) {j : ℕ} (h : 0 < j) : ∃ i < j, opt c j = opt c i + c i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [opt]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' ⟨(0 : Fin (m+1)), Finset.mem_univ _⟩
    fun i : Fin (m+1) => opt c i + c i (m+1)
  exact ⟨i, i.isLt, hi⟩

theorem opt_mono {c c' : ℕ → ℕ → ℝ} {m : ℕ} (h : ∀ i j, i < j → j ≤ m → c i j ≤ c' i j) :
    opt c m ≤ opt c' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c' hm
      rw [he]
      exact (opt_le c hi).trans (add_le_add
        (ih i hi fun a b hab hb => h a b hab (hb.trans hi.le)) (h i m hi le_rfl))

theorem opt_nonneg {c : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → 0 ≤ c i j) (m : ℕ) : 0 ≤ opt c m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c hm
      rw [he]; exact add_nonneg (ih i hi) (h i m hi)

theorem opt_add (c : ℕ → ℕ → ℝ) (a b : ℕ) :
    opt c (a+b) ≤ opt c a + opt (fun i j => c (a+i) (a+j)) b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c (a+i) (a+j)) hb
      rw [he]
      linarith [opt_le c (show a+i < a+b by omega), ih i hi]

theorem opt_refine (c : ℕ → ℕ → ℝ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    opt c (q*m) ≤ opt (fun i j => c (q*i) (q*j)) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c (q*i) (q*j)) hm
      rw [he]
      linarith [opt_le c (Nat.mul_lt_mul_of_pos_left hi hq), ih i hi]

theorem opt_smul (c : ℕ → ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    opt (fun i j => r * c i j) m = r * opt c m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · refine le_antisymm ?_ ?_
      · obtain ⟨i, hi, he⟩ := opt_eq c hm
        have h := opt_le (fun i j => r * c i j) hi
        rw [ih i hi] at h
        rw [he, mul_add]; exact h
      · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => r * c i j) hm
        rw [he, ih i hi, ← mul_add]
        exact mul_le_mul_of_nonneg_left (opt_le c hi) hr

theorem opt_lip_one (c c' : ℕ → ℕ → ℝ) (m : ℕ) :
    opt c m ≤ opt c' m + ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
      |c p.1 p.2 - c' p.1 p.2| := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [opt_zero, zero_add]; positivity
    · obtain ⟨i, hi, he⟩ := opt_eq c' hm
      have h1 := opt_le c hi
      have h2 := ih i hi
      let F (p : ℕ × ℕ) : ℝ := |c p.1 p.2 - c' p.1 p.2|
      have h3 : F (i, m) + ∑ p ∈ Finset.range (i+1) ×ˢ Finset.range (i+1), F p ≤
          ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1), F p := by
        rw [← Finset.sum_insert (by simp; omega)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_product, Finset.mem_range] at hp ⊢
        rcases hp with rfl | hp
        · simp; omega
        · omega
      have h4 : c i m - c' i m ≤ F (i, m) := le_abs_self _
      simp only [F] at h3 h4
      linarith

/-- The optimum is Lipschitz in the costs. This gives continuity and measurability. -/
theorem opt_lip (c c' : ℕ → ℕ → ℝ) (m : ℕ) :
    |opt c m - opt c' m| ≤ ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
      |c p.1 p.2 - c' p.1 p.2| := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [opt_lip_one c c' m]
  · have h := opt_lip_one c' c m
    simp only [abs_sub_comm (c' _ _)] at h
    linarith

/-! ### The Gaussian model -/

/-- Independent standard normal variables. -/
def gaussLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

/-- The limiting cost of the cells i, …, j-1 of width δ, with slope a and density b. -/
def modelCost (a b δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  a^2 * (((j:ℝ) - i) * δ)^3 / 12 + b * (∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i)

/-- Expected optimum on m cells. -/
def modelRisk (a b δ : ℝ) (m : ℕ) : ℝ := ∫ g, opt (modelCost a b δ g) m ∂gaussLaw

/-- The universal constant. -/
def sharpC : ℝ := ⨅ p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2},
  modelRisk 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2)

/-! ### Blocks of [0,1] -/

/-- Squared bias of one bin. -/
def bias (f : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ x in l..r, (f x - (prim f r - prim f l) / (r - l))^2

theorem binLossOf_bias {f : ℝ → ℝ} (hf : Continuous f) {n : ℕ} (X : Fin n → ℝ) {l r : ℝ}
    (h : l < r) : binLossOf f X l r = bias f l r + massErr f X l r ^ 2 / (r - l) := by
  have hw := (sub_pos.mpr h).ne'
  rw [loss_centered hf h ((prim f r - prim f l)/(r-l)), bias]
  rw [div_mul_cancel₀ _ hw, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]

/-- Left end of cell i in block J, when [0,1] has N blocks of m cells. -/
def node (N m J i : ℕ) : ℝ := (J:ℝ)/N + i/((N:ℝ)*m)

/-- Scaled loss of the cells i, …, j-1 of block J in one bin. -/
def blockCost (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N m J i j : ℕ) : ℝ :=
  n * binLossOf f X (node N m J i) (node N m J j)

/-- Best scaled loss on block J, with knots at the ends and all knots on the mesh. -/
def blockOpt (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N m J : ℕ) : ℝ :=
  opt (blockCost f X N m J) m

/-- Observable bounds for the count errors in block J: inside single cells (ω), and between a
base point near an end and mesh points at distance at least one unit (R). -/
structure BlockBounds (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N T k J : ℕ) (ω R : ℝ) : Prop where
  cell : ∀ i < T*k, ∀ y ∈ Icc (node N (T*k) J i) (node N (T*k) J (i+1)),
    (n * massErr f X (node N (T*k) J i) y)^2 * (N*T) / n ≤ ω
  base : ∀ b ∈ ({0, k, T*k-k, T*k} : Finset ℕ), ∀ i ≤ T*k, ∀ j ≤ T*k, (i = b ∨ j = b) → i+k ≤ j →
    (n * massErr f X (node N (T*k) J i) (node N (T*k) J j))^2 * (N*T) * k / (n * ((j:ℝ)-i)) ≤ R/4

/-- Number of blocks at sample size n. -/
def blocks (T n : ℕ) : ℕ := ⌈(n:ℝ)^(1/3:ℝ) / T⌉₊

end OracleCount.SharpRisk
