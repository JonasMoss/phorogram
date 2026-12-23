import PhiFinite.Corollary

/-! # Statements for stage 7 of `oracle/notes/phi-law-finite.md`: the loss at a maximum

Scratch file. All proofs are `sorry`. The place in the note is section 4. Everything is about steps
s : ℕ → ℝ and their sums `psum s j`. The units are those of `gaussLaw`, one step has variance one.

The drift is the sequence μ + g, the fixed end x after n steps is `bridge n x g`. Both are functions
of the free path g, so no conditional law is needed. `window_fresh` gives the conditional law of the
inside of a window: it is a bridge of a new path. It is used in stage 9 for the inside of a window
given the outside, and in Lemma 7 for the path after the first passage.

`loss r m s n` has the coarse times j ≡ r mod 2 and the floor m. The even start of the note is
r = 0.
The odd start at the height o ≥ 0 over the level is r = 1 with the floor m = -o. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ## Definitions -/

/-- The steps of g with the end moved to x after n steps. -/
def bridge (n : ℕ) (x : ℝ) (g : ℕ → ℝ) (l : ℕ) : ℝ := g l + (x - psum g n) / n

/-- The path g outside the window [a, a+n), the same increment over the window, and inside the
bridge made from the new path h. `bend a n g 0` is the straight inside. -/
def bend (a n : ℕ) (g h : ℕ → ℝ) (l : ℕ) : ℝ :=
  if a ≤ l ∧ l < a + n then bridge n (psum g (a+n) - psum g a) h (l - a) else g l

/-- The maximum of m and of the sums at all times j ≤ n. -/
def top (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ := (Finset.range (n+1)).fold max m (psum s)

/-- The maximum of m and of the sums at the times j ≤ n with j % 2 = r. -/
def topPar (r : ℕ) (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((Finset.range (n+1)).filter fun j => j % 2 = r).fold max m (psum s)

/-- The loss if only the times j % 2 = r are allowed. -/
def loss (r : ℕ) (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ := top m s n - topPar r m s n

/-- γ₂ = (2π)^(-1/2) Σ (-1)^(k+1)/√k, in pairs, since the series does not converge absolutely. -/
def gammaTwo : ℝ := (∑' j : ℕ, (1 / √(2*j+1) - 1 / √(2*j+2))) / √(2 * Real.pi)

/-- The walk is above m at some time j ≤ n. -/
def Live (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : Prop := ∃ j ≤ n, m < psum s j

/-- The first time above m. It is used only if there is one. -/
def firstUp (m : ℝ) (s : ℕ → ℝ) : ℕ := sInf {j | m < psum s j}

/-- The error q(n, y) of (4.2) without its constant, also for n = 0. The minimum in the note is not
needed, since the second term there is the smaller one for n ≥ 1. -/
def gapErr (n : ℕ) (y : ℝ) : ℝ := (1 + |y| / √(max n 1 : ℕ)) / √(max n 1 : ℕ)

/-- The mean error after the first passage: q(n-τ, x-S_τ) on the event that there is one. -/
def passErr (m x : ℝ) (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  open scoped Classical in
  let s := bridge n x g
  if Live m s n then gapErr (n - firstUp m s) (x - psum s (firstUp m s)) else 0

/-- The overshoot x - m, if the first passage is at the last time n and n is odd. Then there is no
later even time. -/
def lastErr (m x : ℝ) (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  open scoped Classical in
  let s := bridge n x g
  if Odd n ∧ Live m s n ∧ firstUp m s = n then x - m else 0

/-! ## The constant -/

theorem gammaTwo_tendsto : Tendsto
    (fun n : ℕ => (∑ k ∈ Finset.range n, (-1:ℝ)^k / √(k+1)) / √(2 * Real.pi)) atTop
      (𝓝 gammaTwo) := by
  sorry

theorem gammaTwo_pos : 0 < gammaTwo := by
  sorry

theorem gammaTwo_le : gammaTwo ≤ 1 := by
  sorry

/-! ## The bridge and the inside of a window -/

theorem bridge_psum (n : ℕ) (x : ℝ) (g : ℕ → ℝ) (j : ℕ) :
    psum (bridge n x g) j = psum g j + j * ((x - psum g n) / n) := by
  sorry

theorem bridge_end {n : ℕ} (hn : 0 < n) (x : ℝ) (g : ℕ → ℝ) : psum (bridge n x g) n = x := by
  sorry

/-- The path outside the window does not change. -/
theorem bend_out (a n : ℕ) (g h : ℕ → ℝ) {j : ℕ} (hj : j ≤ a ∨ a + n ≤ j) :
    psum (bend a n g h) j = psum g j := by
  sorry

/-- Inside of the window the path is the bridge. -/
theorem bend_in (a n : ℕ) (g h : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    psum (bend a n g h) (a+j) = psum g a + psum (bridge n (psum g (a+n) - psum g a) h) j := by
  sorry

/-- **The inside of a window is a new bridge.** With `MeasurePreserving.lintegral_comp` and Tonelli
the mean of F(g) is the mean over g of the mean over h of F(bend a n g h). A function of g that is
not changed by `bend a n · h` is a function of the outside, and is constant for the inner mean. -/
theorem window_fresh (a n : ℕ) :
    MeasurePreserving (fun x : (ℕ → ℝ) × (ℕ → ℝ) => bend a n x.1 x.2)
      (gaussLaw.prod gaussLaw) gaussLaw := by
  sorry

/-- A bend of a bridge at the time k is a bridge from the height at k to the end. -/
theorem bridge_bend {k n : ℕ} (hk : k ≤ n) (x : ℝ) (g h : ℕ → ℝ) {j : ℕ} (hj : j ≤ n - k) :
    psum (bridge n x (bend k (n-k) g h)) (k+j) = psum (bridge n x g) k +
      psum (bridge (n-k) (x - psum (bridge n x g) k) h) j := by
  sorry

/-! ## (4.1), (4.2), (4.4) -/

theorem loss_nonneg (r : ℕ) (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : 0 ≤ loss r m s n := by
  sorry

/-- A higher floor lowers the loss. -/
theorem loss_anti (r : ℕ) {m m' : ℝ} (h : m ≤ m') (s : ℕ → ℝ) (n : ℕ) :
    loss r m' s n ≤ loss r m s n := by
  sorry

theorem loss_measurable (r n : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) => loss r p.1 p.2 n := by
  sorry

theorem loss_memLp (r n : ℕ) (m x : ℝ) :
    MemLp (fun g => loss r m (bridge n x g) n) 2 gaussLaw := by
  sorry

/-- (4.1) for the fixed end. -/
theorem loss_sum (n : ℕ) (x : ℝ) : ∫ g, loss 0 0 (bridge n x g) n ∂gaussLaw =
    ∑ k ∈ Finset.range n, (-1:ℝ)^k / (k+1) *
      ∫ g, max 0 (psum (bridge n x g) (k+1)) ∂gaussLaw := by
  sorry

/-- (4.1) for the drift. -/
theorem loss_sum_drift (n : ℕ) (μ : ℝ) : ∫ g, loss 0 0 (fun l => μ + g l) n ∂gaussLaw =
    ∑ k ∈ Finset.range n, (-1:ℝ)^k / (k+1) * ∫ g, max 0 (drift μ g (k+1)) ∂gaussLaw := by
  sorry

/-- **(4.2)**, for every x and both starts. For r = 0 the floor m ≤ 0 has no effect. -/
theorem loss_mean : ∃ K : ℝ, 0 < K ∧ ∀ (n r : ℕ) (x m : ℝ), 1 ≤ n → r < 2 → m ≤ 0 →
    |∫ g, loss r m (bridge n x g) n ∂gaussLaw - gammaTwo| ≤ K * gapErr n x := by
  sorry

/-- (4.2) for the walk with drift. -/
theorem loss_mean_drift : ∃ K : ℝ, 0 < K ∧ ∀ (n r : ℕ) (μ m : ℝ), 1 ≤ n → r < 2 → m ≤ 0 →
    |∫ g, loss r m (fun l => μ + g l) n ∂gaussLaw - gammaTwo| ≤ K * (|μ| + 1 / √n) := by
  sorry

/-- **(4.4), the tail.** T depends on ε only. n = 0 is excluded because of r = 1. -/
theorem loss_tail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ (n r : ℕ) (x m : ℝ), 1 ≤ n → r < 2 →
    |x| ≤ n → ∫ g, {g | T < loss r m (bridge n x g) n}.indicator
      (fun g => loss r m (bridge n x g) n) g ∂gaussLaw ≤ ε := by
  sorry

/-- (4.4), the second moment. -/
theorem loss_sq : ∃ K : ℝ, 0 < K ∧ ∀ (n r : ℕ) (x m : ℝ), 1 ≤ n → r < 2 →
    ∫ g, (loss r m (bridge n x g) n)^2 ∂gaussLaw ≤ K * (1 + |x| / n)^2 := by
  sorry

/-! ## Lemma 7, with the threshold m ≥ 0 and the even start -/

theorem live_measurable (n : ℕ) : MeasurableSet {p : ℝ × (ℕ → ℝ) | Live p.1 p.2 n} := by
  sorry

theorem firstUp_measurable : Measurable fun p : ℝ × (ℕ → ℝ) => firstUp p.1 p.2 := by
  sorry

/-- In stage 9 the threshold m and the end x are functions of the outside. -/
theorem passErr_measurable (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) => passErr p.1.1 p.1.2 n p.2 := by
  sorry

theorem lastErr_measurable (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℕ → ℝ) => lastErr p.1.1 p.1.2 n p.2 := by
  sorry

theorem passErr_integrable (m x : ℝ) (n : ℕ) : Integrable (passErr m x n) gaussLaw := by
  sorry

theorem lastErr_integrable (m x : ℝ) (n : ℕ) : Integrable (lastErr m x n) gaussLaw := by
  sorry

/-- Before the first passage nothing is above m, and at it the walk is. -/
theorem firstUp_spec {m : ℝ} {s : ℕ → ℝ} {n : ℕ} (hm : 0 ≤ m) (h : Live m s n) :
    1 ≤ firstUp m s ∧ firstUp m s ≤ n ∧ m < psum s (firstUp m s) ∧
      ∀ j < firstUp m s, psum s j ≤ m := by
  sorry

/-- **Lemma 7.** The loss over a threshold is γ₂ times the probability to pass it. -/
theorem pass_mean : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m →
    |∫ g, loss 0 m (bridge n x g) n ∂gaussLaw -
        gammaTwo * gaussLaw.real {g | Live m (bridge n x g) n}| ≤
      K * ∫ g, passErr m x n g ∂gaussLaw + ∫ g, lastErr m x n g ∂gaussLaw := by
  sorry

/-- The second moment of the error. Stage 9 uses it for the windows that are not calm. -/
theorem passErr_sq : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m →
    ∫ g, (passErr m x n g)^2 ∂gaussLaw ≤ K * (1 + |x| / n)^2 := by
  sorry

/-- **Lemma 7, the windows that are not firm.** The even times stay below m + a. -/
theorem pass_firm : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m a : ℝ), 0 ≤ m → 0 ≤ a →
    gaussLaw.real {g | Live m (bridge n x g) n ∧ topPar 0 m (bridge n x g) n ≤ m + a} ≤
      K * (1 + a) * ∫ g, passErr m x n g ∂gaussLaw := by
  sorry

/-- **(4.4) after the first passage.** The tail of the loss on the paths with a moderate drift after
the first passage. The factor is the probability to pass the threshold. -/
theorem pass_tail : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m →
    ∫ g, {g | T < loss 0 m (bridge n x g) n ∧ Live m (bridge n x g) n ∧
        firstUp m (bridge n x g) < n ∧
        |x - psum (bridge n x g) (firstUp m (bridge n x g))| ≤
          ((n - firstUp m (bridge n x g) : ℕ) : ℝ)}.indicator
      (fun g => loss 0 m (bridge n x g) n) g ∂gaussLaw ≤
        ε * gaussLaw.real {g | Live m (bridge n x g) n} := by
  sorry

/-- The loss on the paths with a steep drift after the first passage at the time τ < n. The other
case τ = n is in `loss_last`. -/
theorem pass_steep : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m →
    let E : Set (ℕ → ℝ) := {g | Live m (bridge n x g) n ∧ firstUp m (bridge n x g) < n ∧
      ((n - firstUp m (bridge n x g) : ℕ) : ℝ) <
        |x - psum (bridge n x g) (firstUp m (bridge n x g))|}
    ∫ g, E.indicator (fun g => loss 0 m (bridge n x g) n) g ∂gaussLaw ≤
      K * ∫ g, E.indicator (fun g => |x - psum (bridge n x g) (firstUp m (bridge n x g))| /
        ((n - firstUp m (bridge n x g) : ℕ) : ℝ)) g ∂gaussLaw := by
  sorry

/-- If the first passage is at the end, the loss is the overshoot for odd n, and zero for even n. -/
theorem loss_last {m : ℝ} (hm : 0 ≤ m) {s : ℕ → ℝ} {n : ℕ} (h : Live m s n)
    (h1 : firstUp m s = n) : loss 0 m s n = if Odd n then psum s n - m else 0 := by
  sorry

end OracleCount.PhiFinite
