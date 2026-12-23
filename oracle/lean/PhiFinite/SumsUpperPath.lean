module

public import PhiFinite.SumsLower
import Mathlib.Tactic

/-! # The kinks counted by the level, from above, for one path

9.10 of `oracle/notes/phi-law-finite.md`. A window that passes u is not quiet, or near u, or firm at
u. If it is firm and the chain has a mild knot p there, then u is at most κ_p/(1-x). The other firm
windows are those of `firm_missing`. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e ρ s U Y h x : ℝ} {g : ℕ → ℝ} {N m M : ℕ} {S : Set ℕ}

/-- The positive kinks of P in the open window at a. -/
def winKink (δ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (a N : ℕ) : ℝ :=
  kinkSum δ g P fun i p j => 0 < kink δ g i p j ∧ a < p ∧ p < a + N

/-- The size of the set of the u at which the window is firm but has no mild knot. -/
def missVol (δ e ρ s U Y h : ℝ) (S : Set ℕ) (N M c : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ :=
  volume {u | u ∈ Ioo s U ∧ Firm δ e ρ Y h S (c*N) N M u g ∧
    ¬ ∃ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j}

theorem mild_le_win {P : Finset ℕ} {a i p j : ℕ} (h : Mild δ ρ Y P a N g i p j) :
    kink δ g i p j ≤ winKink δ g P a N := by
  classical
  obtain ⟨h1, h2, h3, h4, -, -, -, -, -, h5⟩ := h
  rw [winKink, kinkSum_knots]
  have hx : (i, p, j) ∈ knots P fun i p j => 0 < kink δ g i p j ∧ a < p ∧ p < a + N :=
    mem_knots.2 ⟨h1, h2, h5, h3, h4⟩
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun y _ => by positivity) hx)
  dsimp only
  rw [← abs_of_pos h5, kink, abs_div, abs_of_nonneg (Real.sqrt_nonneg δ)]

/-- The windows are disjoint. -/
theorem win_sum (P : Finset ℕ) :
    ∑ c ∈ Finset.range m, winKink δ g P (c*N) N ≤
      kinkSum δ g P fun i p j => 0 < kink δ g i p j := by
  classical
  simp only [winKink, kinkSum_knots]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => by positivity
    obtain ⟨c, -, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨h1, h2, h3, -⟩ := mem_knots.1 hy
    exact mem_knots.2 ⟨h1, h2, h3⟩
  · intro c _ c' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨-, -, -, h1, h2⟩ := mem_knots.1 hy
    obtain ⟨-, -, -, h3, h4⟩ := mem_knots.1 hy'
    have e1 : y.2.1 / N = c := Nat.div_eq_of_lt_le h1.le (by rw [Nat.succ_mul]; exact h2)
    have e2 : y.2.1 / N = c' := Nat.div_eq_of_lt_le h3.le (by rw [Nat.succ_mul]; exact h4)
    exact hne (e1.symm.trans e2)

/-- **One window.** The u that the window passes. -/
theorem pass_window (hs : 0 < s) (hh : 0 ≤ h) (hx1 : x < 1) {c : ℕ}
    (H : Quiet δ Y (c*N) g → ∀ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j →
      ∀ u ∈ Ioo s U, Firm δ e ρ Y h S (c*N) N M u g → (1-x) * u ≤ kink δ g i p j) :
    passVol δ e ρ s U Y S N M c g ≤ ENNReal.ofReal U * {g | ¬ Quiet δ Y (c*N) g}.indicator 1 g +
      nearVol δ e ρ s U Y h S N M c g +
      ENNReal.ofReal (winKink δ g (chain δ e S M g) (c*N) N / (1-x)) +
      missVol δ e ρ s U Y h S N M c g := by
  have hx0 : 0 < 1 - x := by linarith
  by_cases hq : Quiet δ Y (c*N) g
  swap
  · rw [Set.indicator_of_mem (show g ∈ {g | ¬ Quiet δ Y (c*N) g} from hq), Pi.one_apply,
      mul_one]
    refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
    unfold passVol
    refine (measure_mono (show {u | u ∈ Ioo s U ∧ lev δ e ρ Y S (c*N) N M u g <
      high (c*N) N g} ⊆ Ioo s U from fun u hu => hu.1)).trans ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set lv := fun u => lev δ e ρ Y S (c*N) N M u g
  set A := {u | u ∈ Ioo s U ∧ Firm δ e ρ Y h S (c*N) N M u g ∧
    ∃ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j}
  have hA : volume A ≤ ENNReal.ofReal (winKink δ g (chain δ e S M g) (c*N) N / (1-x)) := by
    rcases Set.eq_empty_or_nonempty A with h0 | ⟨u, hu⟩
    · rw [h0, measure_empty]; exact zero_le
    obtain ⟨i, p, j, hm⟩ := hu.2.2
    have h1 : A ⊆ Ioc 0 (kink δ g i p j / (1-x)) := fun v hv => by
      have := H hq i p j hm v hv.1 hv.2.1
      exact ⟨hs.trans hv.1.1, by rw [le_div_iff₀ hx0]; linarith⟩
    refine (measure_mono h1).trans ?_
    rw [Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mild_le_win hm) hx0.le)
  have h2 : {u | u ∈ Ioo s U ∧ lv u < high (c*N) N g} ⊆
      {u | u ∈ Ioo s U ∧ lv u ≤ high (c*N) N g + h ∧ highEven (c*N) N g ≤ lv u + h} ∪ A ∪
        {u | u ∈ Ioo s U ∧ Firm δ e ρ Y h S (c*N) N M u g ∧
          ¬ ∃ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j} := by
    intro u ⟨hu, hp⟩
    by_cases hf : Firm δ e ρ Y h S (c*N) N M u g
    · by_cases hm : ∃ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j
      · exact .inl (.inr ⟨hu, hf, hm⟩)
      · exact .inr ⟨hu, hf, hm⟩
    · refine .inl (.inl ⟨hu, by linarith, ?_⟩)
      unfold Firm at hf
      linarith
  rw [Set.indicator_of_notMem (show g ∉ {g | ¬ Quiet δ Y (c*N) g} from fun h => h hq),
    mul_zero, zero_add]
  refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
  gcongr
  · exact (measure_union_le _ _).trans (add_le_add le_rfl hA)
  · exact le_rfl

/-- **One path.** The u that the windows pass. -/
theorem upper_path (hs : 0 < s) (hh : 0 ≤ h) (hx1 : x < 1)
    (H : ∀ c < m, Quiet δ Y (c*N) g → ∀ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j →
      ∀ u ∈ Ioo s U, Firm δ e ρ Y h S (c*N) N M u g → (1-x) * u ≤ kink δ g i p j) :
    ∑ c ∈ Finset.range m, passVol δ e ρ s U Y S N M c g ≤
      ((ENNReal.ofReal U * ∑ c ∈ Finset.range m, {g | ¬ Quiet δ Y (c*N) g}.indicator 1 g +
        ∑ c ∈ Finset.range m, nearVol δ e ρ s U Y h S N M c g) +
        ENNReal.ofReal ((kinkSum δ g (chain δ e S M g) fun i p j => 0 < kink δ g i p j) /
          (1-x))) + ∑ c ∈ Finset.range m, missVol δ e ρ s U Y h S N M c g := by
  have hx0 : 0 < 1 - x := by linarith
  refine (Finset.sum_le_sum fun c hc =>
    pass_window hs hh hx1 (H c (Finset.mem_range.1 hc))).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  gcongr
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun c => winKink δ g (chain δ e S M g) (c*N) N / (1-x))
      fun c _ => div_nonneg (kinks_nonneg δ g (chain δ e S M g) _) hx0.le,
    ← Finset.sum_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (win_sum _) hx0.le)

end OracleCount.PhiFinite
