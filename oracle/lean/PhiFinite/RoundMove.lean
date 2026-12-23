module

public import PhiFinite.RoundMass
public import MeshExcess.UpperRound
import Mathlib.Tactic

/-! # The terms of the price of a move

Section 9.2 of `oracle/notes/phi-law-finite.md`.

* `next_facts`: Lemma 1 for three neighbours of the optimal chain.
* `move_mass`: the main terms at a knot are bounded by its mass.
* `rest_sum`: the error terms are of order δ on every path. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {b g : ℕ → ℝ} {i j p M : ℕ}

/-- Lemma 1 for three neighbours. -/
theorem next_facts (hδ : 0 < δ) (he : 0 < e) (hb : ∀ k, 0 ≤ b k) (g : ℕ → ℝ)
    (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) p j) :
    √e ≤ 2 * (δ * √δ) * (((p:ℝ) - i) * ((j:ℝ) - p)) ∧
    |MeshExcess.slope g p j - MeshExcess.slope g i p| ≤ 3/2 * (δ * √δ) * ((j:ℝ) - i) ∧
    1 / ((p:ℝ) - i) + 1 / ((j:ℝ) - p) ≤ 2 * (δ * √δ) * ((j:ℝ) - i) / √e := by
  have h3 := h1.2.2.1
  have h4 := h2.2.2.1
  have h5 := next_prev h2
  have h6 := next_prev h1
  have h7 := knot_opt (finCost δ e b g) (m := j) (by omega) (by omega)
  rw [← h5, ← h6] at h7
  exact fin_knot hδ he (hb p) g h3 h4 h7

/-- By Lemma 1 the main terms are at most K_e √δ λ (1 + g²). With `knot_mass` and
1 + g² ≤ 1/x + x(1 + g⁴) for 0 < x ≤ 1, a set of knots of small mass has a small price. -/
theorem move_mass : ∃ K : ℝ, 0 < K ∧ ∀ (δ e x : ℝ) (M : ℕ) (b g : ℕ → ℝ) (i p j : ℕ), 0 < δ →
    0 < e → e ≤ 1 → 0 < x → x ≤ 1 → Site b → Next (pts (finCost δ e b g) M) i p →
      Next (pts (finCost δ e b g) M) p j →
        moveMain δ g i p j ≤ K/√e * √δ * (δ * ((j:ℝ) - i) * (1/x + x * (1 + g (p-1)^4))) := by
  refine ⟨3, by norm_num, fun δ e x M b g i p j hδ he he1 hx _ hb h1 h2 => ?_⟩
  obtain ⟨-, h3, h4⟩ := next_facts hδ he hb.1 g h1 h2
  have hw : 0 < √e := Real.sqrt_pos.2 he
  have hw1 : √e ≤ 1 := Real.sqrt_le_one.2 he1
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have ha := len_pos h1.2.2.1
  have hc := len_pos h2.2.2.1
  have hl : 0 < (j:ℝ) - i := by linarith
  set G := g (p-1)
  have k1 : √δ * |kink δ g i p j| ≤ 3/2 * (δ * √δ) * ((j:ℝ) - i) := by
    rw [kink, abs_div, abs_of_pos hq, mul_div_cancel₀ _ hq.ne']; exact h3
  have k2 : δ * G^2 * (1 / (δ * ((p:ℝ) - i)) + 1 / (δ * ((j:ℝ) - p))) =
      G^2 * (1 / ((p:ℝ) - i) + 1 / ((j:ℝ) - p)) := by field_simp
  have k3 : 3/2 * |G| ≤ 1/√e * (1 + G^2) := by
    have h5 : 2*|G| ≤ 1 + G^2 := by nlinarith [sq_nonneg (|G| - 1), sq_abs G]
    have h6 : 1 ≤ 1/√e := (one_le_div hw).2 hw1
    have h7 : 1 + G^2 ≤ 1/√e * (1 + G^2) := le_mul_of_one_le_left (by positivity) h6
    linarith [abs_nonneg G]
  have k4 : 1 + G^2 ≤ 1/x + x * (1 + G^4) := by
    have h5 : 0 ≤ 1/x * ((x*G^2 - 1)^2 + (x-1)^2) := by positivity
    have h6 : 1/x * ((x*G^2 - 1)^2 + (x-1)^2) = 2*(1/x + x*(1+G^4)) - 2*(1+G^2) - x*(1+G^4) := by
      field_simp; ring
    have h7 : 0 ≤ x*(1+G^4) := by positivity
    linarith
  unfold moveMain
  rw [k2]
  calc √δ * |kink δ g i p j| * |G| + G^2 * (1 / ((p:ℝ) - i) + 1 / ((j:ℝ) - p))
      ≤ 3/2 * (δ * √δ) * ((j:ℝ) - i) * |G| + G^2 * (2 * (δ * √δ) * ((j:ℝ) - i) / √e) := by
        gcongr
    _ = δ * √δ * ((j:ℝ) - i) * (3/2 * |G| + 2/√e * G^2) := by ring
    _ ≤ δ * √δ * ((j:ℝ) - i) * (1/√e * (1 + G^2) + 2/√e * (1 + G^2)) := by
        gcongr; linarith
    _ = 3/√e * √δ * (δ * ((j:ℝ) - i) * (1 + G^2)) := by ring
    _ ≤ _ := by gcongr

/-- The error terms are of order δ and not √δ, for every path. -/
theorem rest_sum : ∃ K : ℝ, 0 < K ∧ ∀ (δ e : ℝ) (M : ℕ) (b g : ℕ → ℝ), 0 < δ → 0 < e → e ≤ 1 →
    Site b → knotSum (pts (finCost δ e b g) M) (moveRest δ g) ≤
      K * δ * (δ*M + opt (finCost δ e b g) M) := by
  refine ⟨98, by norm_num, fun δ e M b g hδ he _ hb => ?_⟩
  set c := finCost δ e b g with hc
  have h1 := knotSum_length c M
  have h2 := cube_cost hδ he hb.1 g M
  rw [← hc] at h2
  have h3 : MeshExcess.knotSum c (fun i k j => ((k:ℝ) - i) * MeshExcess.slope g i k ^ 2 +
      ((j:ℝ) - k) * MeshExcess.slope g k j ^ 2) M ≤ 2 * opt c M := by
    refine (knotSum_pair_le (f := fun i j => ((j:ℝ) - i) * MeshExcess.slope g i j ^ 2)
      fun i j h _ => by have := len_pos h; positivity).trans ?_
    rw [← binSum_self c M]
    exact mul_le_mul_of_nonneg_left (binSum_mono fun i j h _ =>
      (square_le_base (δ*√δ) g h).trans (base_le_fin hδ he hb.1 g h)) zero_le_two
  have h4 : MeshExcess.knotSum c (moveRest δ g) M =
      δ * (δ * MeshExcess.knotSum c (fun i _ j => (j:ℝ) - i) M +
        (δ^3 * MeshExcess.knotSum c (fun i _ j => ((j:ℝ) - i)^3) M +
        MeshExcess.knotSum c (fun i k j => ((k:ℝ) - i) * MeshExcess.slope g i k ^ 2 +
          ((j:ℝ) - k) * MeshExcess.slope g k j ^ 2) M)) := by
    rw [← MeshExcess.knotSum_mul, ← MeshExcess.knotSum_mul, ← MeshExcess.knotSum_add,
      ← MeshExcess.knotSum_add, ← MeshExcess.knotSum_mul]
    exact MeshExcess.knotSum_congr fun i p j _ _ _ => by unfold moveRest; ring
  have h5 : 0 ≤ δ * M := by positivity
  rw [knotSum_pts, h4, show 98 * δ * (δ*M + opt c M) = δ * (98 * (δ*M + opt c M)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hδ.le
  have h6 := mul_le_mul_of_nonneg_left h1 hδ.le
  linarith

end OracleCount.PhiFinite
