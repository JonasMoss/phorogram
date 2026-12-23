module

public import CountClt.LimitClt
public import CountClt.LimitNoise
import Mathlib.Tactic

/-! # The variance in a window with L units

Section 10.4 of `oracle/notes/clt-lean.md`. The input is `WindowNear`: with high probability the
scaled count X of a window is close to a function A of the scaled counts in k cells, and the
function is the same for all densities. So the means of bounded functions of X and of the number Z
of observations in the window have limits that do not depend on the density (`near_mean`). The
fourth moments are bounded, so X can be cut at a level M (`cut_mean`). The constant for the fourth
moment depends on the density. Therefore the proof compares two densities at a time (`pair_near`).
The result is `window_var_of`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure

/-- The scaled count of a window with L units is close to a function of the counts in k cells. This
is Lemma 12 of `oracle/notes/clt-lean.md`, in probability. -/
def WindowNear : Prop := ∀ L ϑ : ℝ, 0 < L → 0 < ϑ → ∃ a η : ℝ, 0 < a ∧ 0 < η ∧
  ∀ᶠ k : ℕ in atTop, ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v →
  ∀ win, IsWin win → ∀ᶠ n : ℕ in atTop,
    (iidLaw (densLaw f) n).real {X | ϑ < |win f n (u n) (v n) (draw n X)/√(unitMass f g n (u n)) -
      tiltUp a η (L/k) k (winNoise f g n (u n) (v n) k (draw n X))|} ≤ ϑ

/-- A density, a sequence of windows with L units, and one of the two counts. -/
structure WinCase (L : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  u : ℕ → ℝ
  v : ℕ → ℝ
  win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ
  smooth : Smooth f g
  seq : WinSeq f g L u v
  isWin : IsWin win

/-! ### The number of observations in the window -/

/-- The expected number of observations in the window. -/
def winMass (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ := n*∫ x in a..b, f x

/-- The standardized number of observations in the window, with the sign of the slope. -/
def winSize (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ :=
  SignType.sign (g a) * (cnt w a b - winMass f n a b)/√(winMass f n a b)

theorem sum_cells (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (w : Batch) (j : ℕ) : ∑ i ∈ Finset.range j,
      ((cnt w (winNode a b k i) (winNode a b k (i+1)) : ℝ) -
        n*∫ x in winNode a b k i..winNode a b k (i+1), f x) =
      cnt w a (winNode a b k j) - n*∫ x in a..winNode a b k j, f x := by
  induction j with
  | zero => simp [winNode_zero, cnt, countIn]
  | succ j ih =>
    have h1 : a ≤ winNode a b k j := by
      have := winNode_mono hab k (Nat.zero_le j); rwa [winNode_zero] at this
    have h2 : winNode a b k j ≤ winNode a b k (j+1) := winNode_mono hab k (Nat.le_succ j)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a (winNode a b k j))
      (hf.intervalIntegrable (winNode a b k j) (winNode a b k (j+1)))
    rw [Finset.sum_range_succ, ih, cnt_add h1 h2, ← h3]
    push_cast; ring

/-- The sum of the noise of the cells does not depend on their number, up to the factor √k. -/
theorem sum_noise {f : ℝ → ℝ} (g : ℝ → ℝ) (hf : Continuous f) (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    {k : ℕ} (hk : 0 < k) (w : Batch) :
    (∑ i ∈ Finset.range k, winNoise f g n a b k w i)/√k = winSize f g n a b w := by
  have hk' : 0 < √(k:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have h1 := sum_cells f hf n hab k w k
  rw [winNode_last a b hk] at h1
  have e (i : ℕ) : winNoise f g n a b k w i = SignType.sign (g a)/√(winMass f n a b/k) *
      ((cnt w (winNode a b k i) (winNode a b k (i+1)) : ℝ) -
        n*∫ x in winNode a b k i..winNode a b k (i+1), f x) := by
    simp only [winNoise, winNode, winMass]; push_cast; ring
  simp only [e]
  rw [← Finset.mul_sum, h1, Real.sqrt_div' _ k.cast_nonneg, winSize]
  change _ * ((cnt w a b:ℝ) - winMass f n a b)/_ = _
  rcases eq_or_ne (√(winMass f n a b)) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-! ### Cutting at a level -/

/-- A number cut at -M and M. -/
def cutAt (M x : ℝ) : ℝ := max (-M) (min x M)

theorem cutAt_cont (M : ℝ) : Continuous (cutAt M) := by unfold cutAt; fun_prop

theorem cutAt_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |cutAt M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem cutAt_neg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : cutAt M (-x) = -cutAt M x := by
  unfold cutAt
  have h0 : -M ≤ M := by linarith
  rcases le_total x M with h1 | h1 <;> rcases le_total (-x) M with h2 | h2 <;>
    rcases le_total (-M) x with h3 | h3 <;> rcases le_total (-M) (-x) with h4 | h4 <;>
    simp only [h0, h1, h2, h3, h4, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
    linarith

theorem cutAt_eq {M x : ℝ} (h : |x| ≤ M) : cutAt M x = x := by
  rw [cutAt, min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem cutAt_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |cutAt M x| ≤ |x| := by
  rcases le_total |x| M with h | h
  · rw [cutAt_eq h]
  · exact (cutAt_le hM x).trans h

theorem min_cut {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) : 0 ≤ min x M ∧ min x M ≤ M ∧ min x M ≤ x :=
  ⟨le_min hx hM, min_le_right _ _, min_le_left _ _⟩

/-- Above the level M a square is at most a fourth power divided by M. -/
theorem sq_le_four {M s : ℝ} (hM : 1 ≤ M) (h : M ≤ s) : s ≤ s^2/M := by
  rw [le_div_iff₀ (by linarith)]; nlinarith

theorem cut_one {M x : ℝ} (hM : 1 ≤ M) (hx : 0 ≤ x) (z : ℝ) :
    |x - min x M| ≤ 2*(x^4+z^4)/M := by
  have h0 : 0 ≤ 2*(x^4+z^4)/M := by positivity
  rcases le_total x M with h | h
  · rwa [min_eq_left h, sub_self, abs_zero]
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    have h1 : x ≤ x^2 := by nlinarith
    have h2 := sq_le_four hM (h.trans h1)
    have h3 : (x^2)^2/M ≤ 2*(x^4+z^4)/M := by
      gcongr; nlinarith [pow_nonneg hx 4, sq_nonneg (z^2)]
    linarith

theorem cut_two {M x : ℝ} (hM : 1 ≤ M) (hx : 0 ≤ x) (z : ℝ) :
    |x^2 - (min x M)^2| ≤ 2*(x^4+z^4)/M := by
  have h0 : 0 ≤ 2*(x^4+z^4)/M := by positivity
  rcases le_total x M with h | h
  · rwa [min_eq_left h, sub_self, abs_zero]
  · have h1 : x ≤ x^2 := by nlinarith
    rw [min_eq_right h, abs_of_nonneg (by nlinarith)]
    have h2 := sq_le_four hM (h.trans h1)
    have h3 : (x^2)^2/M ≤ 2*(x^4+z^4)/M := by
      gcongr; nlinarith [pow_nonneg hx 4, sq_nonneg (z^2)]
    nlinarith [sq_nonneg M]

theorem cut_mul {M x : ℝ} (hM : 1 ≤ M) (hx : 0 ≤ x) (z : ℝ) :
    |x*z - min x M * cutAt M z| ≤ 2*(x^4+z^4)/M := by
  have h0 : 0 ≤ 2*(x^4+z^4)/M := by positivity
  have hM0 : 0 ≤ M := by linarith
  by_cases h : x ≤ M ∧ |z| ≤ M
  · rwa [min_eq_left h.1, cutAt_eq h.2, sub_self, abs_zero]
  · have hz := sq_abs z
    have h1 : M ≤ x^2+z^2 := by
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · nlinarith [sq_nonneg z]
      · nlinarith [sq_nonneg x]
    have h2 := sq_le_four hM h1
    have h3 : (x^2+z^2)^2/M ≤ 2*(x^4+z^4)/M := by
      gcongr; nlinarith [sq_nonneg (x^2-z^2)]
    obtain ⟨m1, m2, m3⟩ := min_cut hM0 hx
    have h4 : |min x M * cutAt M z| ≤ x * |z| := by
      rw [abs_mul, abs_of_nonneg m1]
      exact mul_le_mul m3 (cutAt_abs hM0 z) (abs_nonneg _) hx
    have h5 : |x*z| = x * |z| := by rw [abs_mul, abs_of_nonneg hx]
    have h6 : 2*(x*|z|) ≤ x^2+z^2 := by rw [← hz]; linarith [two_mul_le_add_sq x |z|]
    exact (abs_sub _ _).trans (by linarith)

end OracleCount.CLT
