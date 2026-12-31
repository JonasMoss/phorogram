import Greedy.NoiseBad

/-!
# A sample has few bad places

`nice_prob`: with probability close to one, every window of about n^(1/6) steps holds observations,
and only a small share of the blocks of length Λ n^(-1/3) is bad. All conditions depend on the sample
only through the counts at the multiples of 1/n, so there are no questions of measurability.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GrownNoise
open OracleCount

/-- The centred counts, constant from n on. -/
def tal {n : ℕ} (u : Fin n → ℝ) (i : ℕ) : ℝ := tally u (min i n)

/-- Any property of the centred counts is an event. -/
theorem tal_measurable {n : ℕ} (hn : 0 < n) (Q : (ℕ → ℝ) → Prop) :
    MeasurableSet {u : Fin n → ℝ | Q (tal u)} := by
  let c : (Fin n → ℝ) → Fin (n+1) → ℕ := fun u i => ∑ k, if u k < (i:ℝ)/n then 1 else 0
  have hc : Measurable c := by
    refine measurable_pi_iff.mpr fun i => Finset.measurable_sum _ fun k _ => ?_
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply k) measurable_const)
      measurable_const measurable_const
  let φ : (Fin (n+1) → ℕ) → ℕ → ℝ := fun x i =>
    (x ⟨min i n, by omega⟩ : ℝ) - ((min i n : ℕ):ℝ)
  have e (u : Fin n → ℝ) : tal u = φ (c u) := by
    funext i
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [tal, tally, φ, c, leftCDF]
    rw [mul_div_cancel₀ _ hn']
    push_cast
    rfl
  have : {u : Fin n → ℝ | Q (tal u)} = c ⁻¹' {x | Q (φ x)} := by ext u; simp [e]
  rw [this]
  exact hc (MeasurableSet.of_discrete)

/-- If each of m events has probability at most p, more than y of them happen with probability at
most m p / y. -/
theorem many_events {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℕ → Set Ω) (m : ℕ) {p y : ℝ} (hy : 0 < y) (h : ∀ j < m, P.real (B j) ≤ p) :
    P.real {ω | ∃ F ⊆ Finset.range m, y < F.card ∧ ∀ j ∈ F, ω ∈ B j} ≤ m * p / y := by
  classical
  let B' (j : ℕ) := toMeasurable P (B j)
  have hB (j : ℕ) : MeasurableSet (B' j) := measurableSet_toMeasurable _ _
  let S : Ω → ℝ := fun ω => ∑ j ∈ Finset.range m, (B' j).indicator (fun _ => (1:ℝ)) ω
  have hi (j : ℕ) : Integrable ((B' j).indicator fun _ => (1:ℝ)) P :=
    (integrable_const _).indicator (hB j)
  have hS : Integrable S P := integrable_finsetSum _ fun j _ => hi j
  have h0 : ∀ ω, 0 ≤ S ω := fun ω =>
    Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h0) hS y
  have h2 : ∫ ω, S ω ∂P ≤ m * p := by
    rw [integral_finsetSum _ fun j _ => hi j]
    refine (Finset.sum_le_sum (g := fun _ => p) fun j hj => ?_).trans (by simp)
    rw [integral_indicator_const _ (hB j), smul_eq_mul, mul_one, Measure.real,
      measure_toMeasurable]
    exact h j (Finset.mem_range.mp hj)
  rw [le_div_iff₀ hy, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) hy.le)
    (h1.trans h2)
  rintro ω ⟨F, hF, hc, hm⟩
  refine hc.le.trans ?_
  calc (F.card:ℝ) = ∑ j ∈ F, (B' j).indicator (fun _ => (1:ℝ)) ω := by
        rw [Finset.sum_congr rfl fun j hj => indicator_of_mem (subset_toMeasurable _ _ (hm j hj)) _]
        simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hF fun j _ _ =>
        indicator_nonneg (fun _ _ => zero_le_one) _

/-! ### From counts to the Brownian path -/

/-- τ and x have nearly the same increments. -/
def Near (n : ℕ) (e : ℕ → ℝ) (τ x : ℕ → ℝ) : Prop :=
  ∀ i v, i + v ≤ n → |(τ (i+v) - τ i) - (x (i+v) - x i)| ≤ e v

variable {n s g K N j₀ J k i j : ℕ} {e : ℕ → ℝ} {τ x : ℕ → ℝ} {ε a b θ c M : ℝ}

theorem Swing.near (h : Swing n g K ε τ i j) (hn : Near n e τ x)
    (he : ∀ v ≤ 2*(K*2^i*g), e v ≤ ε/2 * (2^i*g)^2/n) : Swing n g K (ε/2) x i j := by
  obtain ⟨v, hv, hb, h⟩ := h
  refine ⟨v, hv, hb, ?_⟩
  have h1 := (hn _ v hb).trans (he v hv)
  have h2 := abs_sub_abs_le_abs_sub (τ (j*g - K*2^i*g + v) - τ (j*g - K*2^i*g))
    (x (j*g - K*2^i*g + v) - x (j*g - K*2^i*g))
  have h3 : ε * (2^i*g:ℝ)^2/n = ε/2 * (2^i*g)^2/n + ε/2 * (2^i*g)^2/n := by ring
  linarith

theorem BadCell.near (h : BadCell n s N j₀ J a (4*b) θ c τ k) (hs : 0 < s) (hj₀ : 0 < j₀)
    (hb : 1 ≤ b) (hn : Near n e τ x) (he : ∀ v ≤ N*s, e v ≤ √s) (hN : 0 < N) (hJ : j₀*4^J ≤ N) :
    BadCell n s N j₀ J (a+1) (3*b) θ (c+1) x k := by
  obtain ⟨h1, h2, h⟩ := h
  have hr : 0 < √(s:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  refine ⟨h1, h2, h.imp ?_ ?_⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    have h3 : k*s + i ≤ n := by nlinarith
    have h4 := (hn _ i h3).trans (he i (hi.trans (Nat.le_mul_of_pos_left _ hN)))
    have h5 := abs_sub_abs_le_abs_sub (τ (k*s+i) - τ (k*s)) (x (k*s+i) - x (k*s))
    nlinarith
  · rintro ⟨σ, hσ, h3, h4, h5⟩
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have right (j : ℕ) (hj : j ≤ N) : |σ*(τ ((k+j)*s) - τ (k*s))/√s - σ*(x ((k+j)*s) - x (k*s))/√s|
        ≤ 1 := by
      have a1 : k*s + j*s ≤ n := by nlinarith
      have a2 := (hn _ (j*s) a1).trans (he _ (Nat.mul_le_mul_right _ hj))
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, hσ1, one_mul, abs_of_pos hr, div_le_one hr, add_mul]
      exact a2
    have left (j : ℕ) (hj : j ≤ N) : |σ*(τ ((k-j)*s) - τ (k*s))/√s - σ*(x ((k-j)*s) - x (k*s))/√s|
        ≤ 1 := by
      have a0 : (k-j)*s + j*s = k*s := by rw [← add_mul, Nat.sub_add_cancel (hj.trans h1)]
      have a1 : (k-j)*s + j*s ≤ n := by rw [a0]; nlinarith
      have a2 := (hn _ (j*s) a1).trans (he _ (Nat.mul_le_mul_right _ hj))
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, hσ1, one_mul, abs_of_pos hr, div_le_one hr]
      rw [a0, abs_sub_comm] at a2
      refine le_trans (le_of_eq ?_) a2
      congr 1; ring
    have below {y z : ℕ → ℝ} (h : y ∈ Below N a θ) (h' : ∀ j ≤ N, |y j - z j| ≤ 1) :
        z ∈ Below N (a+1) θ := fun j j1 j2 => by
      have := h j j1 j2
      have := (abs_le.mp (h' j j2)).1
      linarith
    have quiet {y z : ℕ → ℝ} (h : y ∈ Calm j₀ J c) (h' : ∀ j ≤ N, |y j - z j| ≤ 1) :
        z ∈ Calm j₀ J (c+1) := fun i hi => by
      have b1 := h i hi
      have b2 := h' (j₀*4^i) ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)).trans hJ)
      have b3 := abs_sub_abs_le_abs_sub (z (j₀*4^i)) (y (j₀*4^i))
      rw [abs_sub_comm] at b3
      have b4 : 1 ≤ √((j₀*4^i : ℕ):ℝ) := Real.one_le_sqrt.mpr (by
        exact_mod_cast Nat.mul_pos hj₀ (by positivity))
      linarith
    exact ⟨σ, hσ, below h3 left, below h4 right, h5.imp (fun h => quiet h left)
      fun h => quiet h right⟩

end GrownNoise
