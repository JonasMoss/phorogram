module

public import TameBins.GapWindow
public import Rigid.CommonKnots
import Mathlib.Tactic

/-!
# A row of bins without a force

Let `E_j = H² - 2 H m + 2 H f(x_j)` be the energy of a bin at its end `x_j`, with the height `H` and the
mean `m` of `f`. Without a force the energies of neighbouring bins at a common knot are equal. In a
bin of length `h` the number `√E - f` changes by at most `K h³` (`step`). So in a row of bins with
lengths of at most `η` it is almost constant, and the numbers of observations between any two knots are
`n ∫ f + n g (x' - x)` up to an error of `K n η² (x' - x)`, with the same `g` (`free_row`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Base
open FreeCuts (Knot below upto height mean)
open Gap (err err_add)
open Rigid (edge force)

/-! ## One bin -/

/-- **One bin**, with the energies `u²` and `v²` at its two ends. The two ends have the same role. -/
theorem step {c H m a b u δ τ : ℝ} (hc : 0 < c) (hu : c ≤ u) (hδ : 0 ≤ δ) (hδc : 8 * δ ≤ c)
    (hH : 0 ≤ H) (hE : u ^ 2 = H ^ 2 - 2 * H * m + 2 * H * a) (h1 : |m - a| ≤ δ) (h2 : |b - a| ≤ δ)
    (h3 : |m - (a + b) / 2| ≤ τ) : ∃ v, 0 ≤ v ∧ v ^ 2 = H ^ 2 - 2 * H * m + 2 * H * b ∧
      |v - u - (b - a)| ≤ 2 * δ * (2 * τ + 2 * δ ^ 2 / c) / c ∧
      |H - (u + v) / 2| ≤ 2 * τ + 2 * δ ^ 2 / c := by
  rw [abs_le] at h1 h2
  have hτ : 0 ≤ τ := (abs_nonneg _).trans h3
  have H1 : H ≤ u + 2 * δ := by
    by_contra! k
    nlinarith
  have H2 : u - 2 * δ ≤ H := by
    by_contra! k
    nlinarith
  have hE' : (u - 3 * δ) ^ 2 ≤ H ^ 2 - 2 * H * m + 2 * H * b := by
    have : -(H * δ) ≤ H * (b - a) := by nlinarith
    nlinarith
  have hE'' : H ^ 2 - 2 * H * m + 2 * H * b ≤ (u + 3 * δ) ^ 2 := by
    have : H * (b - a) ≤ H * δ := by nlinarith
    nlinarith
  set v := √(H ^ 2 - 2 * H * m + 2 * H * b) with hv
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have v2 : v ^ 2 = H ^ 2 - 2 * H * m + 2 * H * b := Real.sq_sqrt ((sq_nonneg _).trans hE')
  rw [← v2] at hE' hE''
  have v3 : u - 3 * δ ≤ v := le_of_sq_le_sq hE' v0
  have v4 : v ≤ u + 3 * δ := le_of_sq_le_sq hE'' (by linarith)
  set A := (u + v) / 2 with hA
  have a1 : c / 2 ≤ A := by linarith
  have hHA : 0 < H + A := by linarith
  have key : (H - A) * (H + A) = 2 * H * (m - (a + b) / 2) + (v - u) ^ 2 / 4 := by
    rw [hA]; nlinarith
  have e0 : 0 ≤ 2 * δ ^ 2 / c := by positivity
  have k1 : |H - A| ≤ 2 * τ + 2 * δ ^ 2 / c := by
    have b1 : |H - A| * (H + A) ≤ (2 * τ + 2 * δ ^ 2 / c) * (H + A) := by
      rw [← abs_of_pos hHA, ← abs_mul, key, abs_of_pos hHA]
      have b2 : |2 * H * (m - (a + b) / 2)| ≤ 2 * H * τ := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
      have b3 : (v - u) ^ 2 / 4 ≤ 9 / 4 * δ ^ 2 := by nlinarith
      have b4 : 9 / 4 * δ ^ 2 ≤ 2 * δ ^ 2 / c * (H + A) := by
        have : 9 / 8 * c ≤ H + A := by linarith
        calc 9 / 4 * δ ^ 2 = 2 * δ ^ 2 / c * (9 / 8 * c) := by field_simp; ring
          _ ≤ _ := by gcongr
      calc _ ≤ |2 * H * (m - (a + b) / 2)| + |(v - u) ^ 2 / 4| := abs_add_le _ _
        _ ≤ 2 * H * τ + 2 * δ ^ 2 / c * (H + A) := by
          rw [abs_of_nonneg (by positivity : 0 ≤ (v - u) ^ 2 / 4)]; linarith
        _ ≤ _ := by nlinarith
    exact le_of_mul_le_mul_right b1 hHA
  refine ⟨v, v0, v2, ?_, k1⟩
  have k2 : (v - u - (b - a)) * A = (b - a) * (H - A) := by rw [hA]; nlinarith
  have k3 : |v - u - (b - a)| * A ≤ δ * (2 * τ + 2 * δ ^ 2 / c) := by
    have : 0 < A := by linarith
    rw [← abs_of_pos this, ← abs_mul, k2, abs_mul]
    exact mul_le_mul (abs_le.2 h2) k1 (abs_nonneg _) hδ
  rw [le_div_iff₀ hc]
  nlinarith [abs_nonneg (v - u - (b - a))]

/-! ## The row -/

/-- The sizes in a row of bins. `F` is `f` at the knots `x`. -/
structure Row (c K η : ℝ) (N : ℕ) (x H m F E : ℕ → ℝ) : Prop where
  c_pos : 0 < c
  K_one : 1 ≤ K
  low : ∀ j ≤ N, c ≤ F j
  step : ∀ j < N, x j < x (j + 1) ∧ x (j + 1) ≤ x j + η
  small : 48 * (K * η) ≤ c
  height : ∀ j < N, 0 ≤ H j
  left : ∀ j < N, E j = H j ^ 2 - 2 * H j * m j + 2 * H j * F j
  right : ∀ j < N, E (j + 1) = H j ^ 2 - 2 * H j * m j + 2 * H j * F (j + 1)
  dl : ∀ j < N, |m j - F j| ≤ K * (x (j + 1) - x j)
  dr : ∀ j < N, |m j - F (j + 1)| ≤ K * (x (j + 1) - x j)
  df : ∀ j < N, |F (j + 1) - F j| ≤ K * (x (j + 1) - x j)
  mid : ∀ j < N, |m j - (F j + F (j + 1)) / 2| ≤ K * (x (j + 1) - x j) ^ 2

variable {c K η : ℝ} {N : ℕ} {x H m F E : ℕ → ℝ}

/-- The error in a bin of length `h` is at most `rate c K * h²`. -/
def rate (c K : ℝ) : ℝ := 2 * K + 4 * K ^ 2 / c

theorem rate_nonneg (hc : 0 < c) (hK : 1 ≤ K) : 0 ≤ rate c K := by unfold rate; positivity

theorem Row.mono (h : Row c K η N x H m F E) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.step j (by omega)).1.le

/-- One step of the row to the right or to the left. -/
theorem Row.one (h : Row c K η N x H m F E) {j : ℕ} (hj : j < N) :
    (c / 2 ≤ √(E j) → 0 ≤ E j → 0 ≤ E (j + 1) ∧
      |√(E (j + 1)) - √(E j) - (F (j + 1) - F j)| ≤ 4 * K / c * rate c K * η ^ 2 * (x (j + 1) - x j) ∧
      |H j - (√(E j) + √(E (j + 1))) / 2| ≤ rate c K * η ^ 2) ∧
    (c / 2 ≤ √(E (j + 1)) → 0 ≤ E (j + 1) → 0 ≤ E j ∧
      |√(E (j + 1)) - √(E j) - (F (j + 1) - F j)| ≤ 4 * K / c * rate c K * η ^ 2 * (x (j + 1) - x j) ∧
      |H j - (√(E j) + √(E (j + 1))) / 2| ≤ rate c K * η ^ 2) := by
  have hc := h.c_pos
  have hK := h.K_one
  obtain ⟨s1, s2⟩ := h.step j hj
  set d := x (j + 1) - x j with hd
  have d0 : 0 < d := sub_pos.2 s1
  have d1 : d ≤ η := by linarith
  have h8 : 8 * (K * d) ≤ c / 2 := by
    have := h.small
    have : K * d ≤ K * η := by gcongr
    have : 0 ≤ K * d := by positivity
    linarith
  have r1 : 2 * (K * d ^ 2) + 2 * (K * d) ^ 2 / (c / 2) = rate c K * d ^ 2 := by
    unfold rate; field_simp; ring
  have r2 : 2 * (K * d) * (rate c K * d ^ 2) / (c / 2) = 4 * K / c * rate c K * d ^ 2 * d := by
    field_simp; ring
  have r0 := rate_nonneg hc hK
  have r3 : rate c K * d ^ 2 ≤ rate c K * η ^ 2 := by gcongr
  have r4 : 4 * K / c * rate c K * d ^ 2 * d ≤ 4 * K / c * rate c K * η ^ 2 * d := by gcongr
  constructor
  · intro h1 h2
    obtain ⟨v, v0, v1, v2, v3⟩ := Base.step (a := F j) (b := F (j + 1)) (half_pos hc) h1
      (by positivity) h8 (h.height j hj) (by rw [Real.sq_sqrt h2]; exact h.left j hj) (h.dl j hj)
      (h.df j hj) (h.mid j hj)
    rw [← h.right j hj] at v1
    have hv : √(E (j + 1)) = v := by rw [← v1, Real.sqrt_sq v0]
    rw [r1] at v2 v3
    rw [r2] at v2
    exact ⟨v1 ▸ sq_nonneg v, hv ▸ v2.trans r4, hv ▸ v3.trans r3⟩
  · intro h1 h2
    obtain ⟨v, v0, v1, v2, v3⟩ := Base.step (a := F (j + 1)) (b := F j) (half_pos hc) h1
      (by positivity) h8 (h.height j hj) (by rw [Real.sq_sqrt h2]; exact h.right j hj) (h.dr j hj)
      (by rw [abs_sub_comm]; exact h.df j hj)
      (τ := K * d ^ 2) (by rw [add_comm (F (j + 1))]; exact h.mid j hj)
    rw [← h.left j hj] at v1
    have hv : √(E j) = v := by rw [← v1, Real.sqrt_sq v0]
    rw [r1] at v2 v3
    rw [r2] at v2
    refine ⟨v1 ▸ sq_nonneg v, hv ▸ ?_, hv ▸ ?_⟩
    · rw [← abs_neg]; convert v2.trans r4 using 2; ring
    · rw [add_comm]; exact v3.trans r3

/-- **The energies in the row.** If one bin has at least the height `m - c/8`, the difference `H - m` is
almost the same in all bins. -/
theorem Row.flat (h : Row c K η N x H m F E)
    (hs : 4 * K / c * rate c K * η ^ 2 * (x N - x 0) ≤ c / 4) {i : ℕ} (hi : i < N)
    (hb : m i - c / 8 ≤ H i) : ∃ g, ∀ j < N,
      |H j - m j - g| ≤ (rate c K + K + 4 * K / c * rate c K * (x N - x 0)) * η ^ 2 := by
  have hc := h.c_pos
  have hK := h.K_one
  have hη : 0 ≤ η := by linarith [(h.step i hi).1, (h.step i hi).2]
  have r0 := rate_nonneg hc hK
  set P := 4 * K / c * rate c K * η ^ 2 with hP
  have P0 : 0 ≤ P := by positivity
  -- the start
  have start : 0 ≤ E i ∧ F i - c / 4 ≤ √(E i) := by
    have k1 := abs_le.1 (h.dl i hi)
    have k2 := h.left i hi
    have k3 := h.low i hi.le
    obtain ⟨s1, s2⟩ := h.step i hi
    have k4 : K * (x (i + 1) - x i) ≤ c / 48 := by
      have : K * (x (i + 1) - x i) ≤ K * η := by gcongr; linarith
      linarith [h.small]
    set e := K * (x (i + 1) - x i)
    have e0 : 0 ≤ e := (abs_nonneg _).trans (h.dl i hi)
    have k5 : (H i - 2 * e) ^ 2 ≤ E i := by
      have : H i * (m i - F i) ≤ H i * e := mul_le_mul_of_nonneg_left k1.2 (h.height i hi)
      nlinarith
    refine ⟨(sq_nonneg _).trans k5, ?_⟩
    have := Real.le_sqrt_of_sq_le k5
    linarith
  obtain ⟨st1, st2⟩ := start
  set g := √(E i) - F i with hg
  have room {j : ℕ} (hj : j ≤ N) (hd : |√(E j) - F j - g| ≤ P * |x j - x i|) : c / 2 ≤ √(E j) := by
    have l1 : |x j - x i| ≤ x N - x 0 := by
      have := h.mono (Nat.zero_le i) hi.le; have := h.mono hi.le le_rfl
      have := h.mono (Nat.zero_le j) hj; have := h.mono hj le_rfl
      rw [abs_le]; constructor <;> linarith
    have l2 : P * |x j - x i| ≤ P * (x N - x 0) := by gcongr
    have l3 := (abs_le.1 hd).1
    have := h.low j hj
    linarith
  have up : ∀ j, i ≤ j → j ≤ N → 0 ≤ E j ∧ |√(E j) - F j - g| ≤ P * |x j - x i| := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact ⟨st1, by simp [hg]⟩
    | succ j hj ih =>
      intro hN
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨j1, j2, -⟩ := (h.one (j := j) (by omega)).1 (room (by omega) i2) i1
      refine ⟨j1, ?_⟩
      have m1 := h.mono hj (by omega)
      have m2 := (h.step j (by omega)).1
      rw [abs_of_nonneg (sub_nonneg.2 m1)] at i2
      rw [abs_of_nonneg (show 0 ≤ x (j + 1) - x i by linarith)]
      have : √(E (j + 1)) - F (j + 1) - g =
        (√(E (j + 1)) - √(E j) - (F (j + 1) - F j)) + (√(E j) - F j - g) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ((add_le_add j2 i2).trans (le_of_eq ?_))
      ring
  have down : ∀ k ≤ i, 0 ≤ E (i - k) ∧ |√(E (i - k)) - F (i - k) - g| ≤ P * |x (i - k) - x i| := by
    intro k
    induction k with
    | zero => intro _; exact ⟨st1, by simp [hg]⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, i - k = j + 1 := ⟨i - k - 1, by omega⟩
      have hj' : i - (k + 1) = j := by omega
      rw [hj] at i1 i2
      rw [hj']
      obtain ⟨j1, j2, -⟩ := (h.one (j := j) (by omega)).2 (room (by omega) i2) i1
      refine ⟨j1, ?_⟩
      have m1 := h.mono (show j + 1 ≤ i by omega) hi.le
      have m2 := (h.step j (by omega)).1
      rw [abs_of_nonpos (sub_nonpos.2 m1)] at i2
      rw [abs_of_nonpos (show x j - x i ≤ 0 by linarith)]
      have : √(E j) - F j - g =
        -(√(E (j + 1)) - √(E j) - (F (j + 1) - F j)) + (√(E (j + 1)) - F (j + 1) - g) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      refine (add_le_add j2 i2).trans (le_of_eq ?_)
      ring
  have all : ∀ j ≤ N, 0 ≤ E j ∧ |√(E j) - F j - g| ≤ P * |x j - x i| := fun j hj => by
    rcases le_total i j with k | k
    · exact up j k hj
    · have := down (i - j) (by omega)
      rwa [show i - (i - j) = j by omega] at this
  refine ⟨g, fun j hj => ?_⟩
  obtain ⟨a1, a2⟩ := all j hj.le
  obtain ⟨b1, b2⟩ := all (j + 1) hj
  obtain ⟨-, -, c3⟩ := (h.one hj).1 (room hj.le a2) a1
  have len {l : ℕ} (hl : l ≤ N) : P * |x l - x i| ≤ P * (x N - x 0) := by
    have := h.mono (Nat.zero_le i) hi.le; have := h.mono hi.le le_rfl
    have := h.mono (Nat.zero_le l) hl; have := h.mono hl le_rfl
    refine mul_le_mul_of_nonneg_left ?_ P0
    rw [abs_le]; constructor <;> linarith
  have a3 := abs_le.1 (a2.trans (len hj.le))
  have b3 := abs_le.1 (b2.trans (len hj))
  have c4 := abs_le.1 c3
  have d1 : K * (x (j + 1) - x j) ^ 2 ≤ K * η ^ 2 := by
    obtain ⟨s1, s2⟩ := h.step j hj
    have : (x (j + 1) - x j) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    gcongr
  have d2 := abs_le.1 ((h.mid j hj).trans d1)
  have e : (rate c K + K + 4 * K / c * rate c K * (x N - x 0)) * η ^ 2 =
    rate c K * η ^ 2 + K * η ^ 2 + P * (x N - x 0) := by rw [hP]; ring
  rw [e, abs_le]
  constructor <;> linarith [a3.1, a3.2, b3.1, b3.2, c4.1, c4.2, d2.1, d2.2]

end TameBins.Base
