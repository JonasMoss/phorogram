module
public import HistogramAIC.Clusters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Cluster scales for sparse widths. See oracle/notes/fit-then-count.md,
section 6, "Which clusters matter?". Here i counts observations in a tuple.
These are the deterministic normalisations before the factorial moment
calculation. The sample size is real so the results also apply along
subsequences of integer sample sizes tending to infinity. -/

open Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Clusters

/-- Order of the number of tight i-tuples in a block of length 1/d. -/
def level (n m d : ℝ) (i : ℕ) : ℝ := n * m ^ (i - 1) / d

theorem level_step (n m d : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    level n m d (i+1) = level n m d i * m := by
  unfold level
  rw [show i + 1 - 1 = (i - 1) + 1 by omega, pow_succ]
  ring

/-- The next larger clusters, including overlaps, vanish at a finite level. -/
theorem next_level {n m d : ℕ → ℝ} {i : ℕ} (hi : 1 ≤ i) {b : ℝ}
    (hm : Tendsto m atTop (𝓝 0))
    (hb : Tendsto (fun t => level (n t) (m t) (d t) i) atTop (𝓝 b)) :
    Tendsto (fun t => level (n t) (m t) (d t) (i+1)) atTop (𝓝 0) := by
  simp only [level_step _ _ _ hi]
  simpa only [mul_zero] using hb.mul hm

/-- The preceding level is dense whenever the exceptional intensity is positive. -/
theorem prev_level {n m d : ℕ → ℝ} {i : ℕ} (hi : 1 ≤ i) {b : ℝ} (hb : 0 < b)
    (hp : ∀ᶠ t in atTop, 0 < m t) (hm : Tendsto m atTop (𝓝 0))
    (hl : Tendsto (fun t => level (n t) (m t) (d t) (i+1)) atTop (𝓝 b)) :
    Tendsto (fun t => level (n t) (m t) (d t) i) atTop atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  have h := (hm.const_mul C).eventually_lt hl (by simpa only [mul_zero] using hb)
  filter_upwards [hp, h] with t ht hlt
  rw [level_step _ _ _ hi] at hlt
  exact (lt_of_mul_lt_mul_right hlt ht.le).le

/-- The degree of m in the cube of the i-th scale, for i ≥ 2. -/
def degree (i : ℕ) : ℕ := 3*i - 4

theorem level_cube {n m d : ℝ} (hn : 0 < n) (hm : 0 < m) (hd : d^3 = n*m)
    {i : ℕ} (hi : 2 ≤ i) :
    (level n m d i)^3 = n^2 * m ^ degree i := by
  have he : (i - 1) * 3 = degree i + 1 := by unfold degree; omega
  unfold level
  rw [div_pow, hd, mul_pow, ← pow_mul, he, pow_succ m (degree i)]
  field_simp <;> ring

/-- Exceptional exponent, used for i ≥ 3. At i = 2 this is the pair scale. -/
def critical (i : ℕ) : ℝ := 1 + 2 / (degree i : ℝ)

def exponent (β : ℝ) (i : ℕ) : ℝ := (2 + (1-β) * (degree i : ℝ)) / 3

def amplitude (c : ℝ) (i : ℕ) : ℝ := c ^ ((degree i : ℝ) / 3)

theorem degree_pos {i : ℕ} (hi : 2 ≤ i) : 0 < (degree i : ℝ) := by
  have : 0 < degree i := by unfold degree; omega
  exact_mod_cast this

theorem exponent_eq (β : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    exponent β i = (critical i - β) * (degree i : ℝ) / 3 := by
  have h := degree_pos hi
  unfold exponent critical
  field_simp <;> ring

private theorem third_cube {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ (a/3))^3 = x ^ a := by
  rw [← Real.rpow_mul_natCast hx, show a/3 * ((3 : ℕ) : ℝ) = a by norm_num <;> ring]

/-- Use the actual width c n^(-β) and d = (n² w)^(1/3). -/
def powerLevel (c β : ℝ) (i : ℕ) (n : ℝ) : ℝ :=
  let m := n * (c * n ^ (-β))
  level n m ((n*m) ^ ((1:ℝ)/3)) i

theorem powerLevel_eq {n c : ℝ} (hn : 0 < n) (hc : 0 < c) (β : ℝ)
    {i : ℕ} (hi : 2 ≤ i) :
    powerLevel c β i n = amplitude c i * n ^ exponent β i := by
  let m := n * (c * n ^ (-β))
  have hm : 0 < m := by unfold m; positivity
  have hd : ((n*m) ^ ((1:ℝ)/3))^3 = n*m := by
    rw [third_cube (mul_pos hn hm).le, Real.rpow_one]
  have hm' : m = c * n ^ (1 + -β) := by
    unfold m
    rw [Real.rpow_add hn, Real.rpow_one]
    ring
  have hcub : StrictMono (fun x : ℝ => x^3) :=
    (show Odd (3:ℕ) from ⟨1, rfl⟩).strictMono_pow
  apply hcub.injective
  change (level n m ((n*m) ^ ((1:ℝ)/3)) i)^3 = (amplitude c i * n ^ exponent β i)^3
  rw [level_cube hn hm hd hi, hm', mul_pow, ← Real.rpow_mul_natCast hn.le, mul_pow]
  unfold amplitude exponent
  rw [third_cube hc.le, Real.rpow_natCast, third_cube hn.le, Real.rpow_add hn 2,
      Real.rpow_two, sub_eq_add_neg]
  ring

theorem powerLevel_at {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 2 ≤ i) :
    Tendsto (powerLevel c (critical i) i) atTop (𝓝 (amplitude c i)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  simp [powerLevel_eq hn hc _ hi, exponent_eq _ hi]

theorem powerLevel_below {c β : ℝ} (hc : 0 < c) {i : ℕ} (hi : 2 ≤ i)
    (hβ : β < critical i) : Tendsto (powerLevel c β i) atTop atTop := by
  have h : 0 < exponent β i := by
    rw [exponent_eq _ hi]
    exact div_pos (mul_pos (sub_pos.mpr hβ) (degree_pos hi)) (by norm_num)
  have ha : 0 < amplitude c i := Real.rpow_pos_of_pos hc _
  apply ((tendsto_rpow_atTop h).const_mul_atTop ha).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  exact (powerLevel_eq hn hc β hi).symm

theorem powerLevel_above {c β : ℝ} (hc : 0 < c) {i : ℕ} (hi : 2 ≤ i)
    (hβ : critical i < β) : Tendsto (powerLevel c β i) atTop (𝓝 0) := by
  have h : exponent β i < 0 := by
    rw [exponent_eq _ hi]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hβ) (degree_pos hi))
      (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr h)).const_mul (amplitude c i)
  rw [neg_neg, mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  exact (powerLevel_eq hn hc β hi).symm

theorem critical_lt {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) : critical j < critical i := by
  have hd : degree i < degree j := by unfold degree; omega
  unfold critical
  have hd' : (degree i : ℝ) < (degree j : ℝ) := by exact_mod_cast hd
  linarith [div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 2) (degree_pos hi) hd']

/-- At a transition every smaller tuple size (from two up) is dense and
every larger size is negligible. The limiting middle scale is strictly positive. -/
theorem exceptional_levels {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : 3 ≤ j) :
    (∀ i : ℕ, 2 ≤ i → i < j → Tendsto (powerLevel c (critical j) i) atTop atTop) ∧
    0 < amplitude c j ∧
    Tendsto (powerLevel c (critical j) j) atTop (𝓝 (amplitude c j)) ∧
    (∀ i : ℕ, j < i → Tendsto (powerLevel c (critical j) i) atTop (𝓝 0)) := by
  have hj' : 2 ≤ j := by omega
  exact ⟨fun i hi hij => powerLevel_below hc hi (critical_lt hi hij),
    Real.rpow_pos_of_pos hc _, powerLevel_at hc hj',
    fun i hji => powerLevel_above hc (by omega) (critical_lt hj' hji)⟩

example : critical 2 = 2 ∧ critical 3 = 7/5 ∧ critical 4 = 5/4 := by
  norm_num [critical, degree]

end OracleCount.HistogramAIC.Clusters
