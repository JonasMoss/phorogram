module

public import SampleMenu.Window
public import SampleMenu.Lattice

/-! # Bins of ordinary length

Let w be the largest possible gap of a placement, w = 1/(c G). One random variable with bounded
second moment bounds the cost of every bin of length at least w inside a window of length 8 w. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral

/-- The end of the window of length 8 w at x. -/
def winEnd (w x : ℝ) : ℝ := min 1 (x + 8*w)

/-- The bias bound for the bins in the window at x. -/
def winBias (g : ℝ → ℝ) (n : ℕ) (w x : ℝ) : ℝ := n * (8*w)^2 * ∫ t in x..winEnd w x, g t ^ 2

/-- χ bounds the cost of all bins of length at least w in the window at x, up to the bias. -/
def BinBd (f g : ℝ → ℝ) (n : ℕ) (w x : ℝ) (χ : ℝ) (X : Fin n → ℝ) : Prop :=
  ∀ l r, x ≤ l → w ≤ r - l → r ≤ winEnd w x → n * binLossOf f X l r ≤ χ + winBias g n w x

theorem bin_window : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (w x : ℝ), 2 ≤ n →
    0 < w → 1 ≤ n * w → supBd g * (8*w) ≤ 1/2 → x ∈ Icc (0:ℝ) 1 →
    ∃ χ : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ χ X) ∧ Integrable χ (iidLaw (densLaw f) n) ∧
      Integrable (fun X => χ X ^ 2) (iidLaw (densLaw f) n) ∧
      ∫ X, χ X ^ 2 ∂iidLaw (densLaw f) n ≤ M * (8 * supBd g + 1)^2 ∧
      ∫ X, χ X ∂iidLaw (densLaw f) n ≤ M * (8 * supBd g + 1) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, BinBd f g n w x (χ X) X := by
  obtain ⟨M, hM, h⟩ := window_osc
  refine ⟨M, hM, fun f g hD n w x hn hw hnw hS hx => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hS0 := supBd_pos g
  have hv : 0 < (n:ℝ) * w := by linarith
  have h1 : x ≤ winEnd w x := le_min hx.2 (by linarith)
  have h2 : winEnd w x - x ≤ 8*w := by
    have : winEnd w x ≤ x + 8*w := min_le_right _ _
    linarith
  have h3 : supBd g * (winEnd w x - x) ≤ supBd g * (8*w) := mul_le_mul_of_nonneg_left h2 hS0.le
  obtain ⟨W, hW0, hWi, hW2, e2, e1, hW⟩ := h f g hD n x (winEnd w x) hn hx.1 h1 (min_le_left _ _)
    (h3.trans hS)
  have h4 : n * (supBd g * (winEnd w x - x)) + 1 ≤ (n*w) * (8 * supBd g + 1) := by
    have := mul_le_mul_of_nonneg_left h3 hn'.le
    nlinarith
  have h5 : 0 ≤ n * (supBd g * (winEnd w x - x)) + 1 := by
    have := sub_nonneg.2 h1; positivity
  refine ⟨fun X => W X / (n*w), fun X => div_nonneg (hW0 X) hv.le, hWi.div_const _,
    by simpa only [div_pow] using hW2.div_const _, ?_, ?_, ?_⟩
  · simp only [div_pow]
    rw [integral_div, div_le_iff₀ (by positivity)]
    refine e2.trans ?_
    calc _ ≤ M * ((n*w) * (8 * supBd g + 1))^2 := by gcongr
      _ = _ := by ring
  · rw [integral_div, div_le_iff₀ hv]
    refine e1.trans ?_
    calc _ ≤ M * ((n*w) * (8 * supBd g + 1)) := by gcongr
      _ = _ := by ring
  · filter_upwards [hW] with X hX l r hl hlr hr
    have h6 : l < r := by linarith
    rw [binLossOf_bias hD.cont X h6, mul_add, add_comm]
    refine add_le_add ?_ ?_
    · have h7 := hX l r hl h6.le hr
      have h8 : (n:ℝ) * (massErr f X l r ^ 2 / (r-l)) = (n * massErr f X l r)^2 / (n * (r-l)) := by
        field_simp
      rw [h8]
      have : 0 ≤ W X := hW0 X
      gcongr
    · have h7 := bias_le_energy hD h6.le
      have h8 : ∫ t in l..r, g t ^ 2 ≤ ∫ t in x..winEnd w x, g t ^ 2 :=
        intervalIntegral.integral_mono_interval hl h6.le hr
          (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)
      have h9 : 0 ≤ ∫ t in l..r, g t ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall h6.le fun _ => sq_nonneg _
      rw [winBias, mul_assoc]
      refine mul_le_mul_of_nonneg_left (h7.trans ?_) hn'.le
      have h10 : r - l ≤ 8*w := by linarith
      have h11 : 0 ≤ r - l := by linarith
      gcongr

/-- The gaps of the mesh of a placement. -/
theorem placed_gap {s : ℝ → ℝ} {c w : ℝ} {G : ℕ} {p : ℕ → ℝ} (hs : Placement s c) (hc : 0 < c)
    (hG : 0 < G) (hp : Mesh p G) (hm : ∀ i ≤ G, prim s (p i) = i / G) (hw : w = 1/(c*G)) {i : ℕ}
    (hi : i < G) : p (i+1) - p i ≤ w := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 := hs.sub_ge (hp.win_all.mem hi.le).1 (hp.lt i (i+1) (Nat.lt_succ_self i) hi).le
    (hp.win_all.mem hi).2
  rw [hm _ hi, hm _ hi.le, ← sub_div] at h1
  push_cast at h1
  rw [add_sub_cancel_left] at h1
  rw [hw, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hG'] at h1
  linarith

/-- The first knot after y is at most one gap away. -/
theorem firstAt_gap {w y : ℝ} {G : ℕ} {p : ℕ → ℝ} (hp : Mesh p G)
    (hg : ∀ i < G, p (i+1) - p i ≤ w) (hw : 0 ≤ w) (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    p (firstAt p G y) ≤ y + w := by
  obtain ⟨h1, h2, h3⟩ := firstAt_spec hp hy
  rcases Nat.eq_zero_or_pos (firstAt p G y) with h4 | h4
  · rw [h4, hp.first]; linarith
  · have h5 := h3 (firstAt p G y - 1) (by omega)
    have h6 := hg (firstAt p G y - 1) (by omega)
    rw [Nat.sub_add_cancel h4] at h6
    linarith

end OracleCount.SampleMenu
