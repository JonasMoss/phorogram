module

public import TameBins.SparseDetMatch
import Mathlib.Tactic

/-!
# The sparse law, deterministic part: Theorem D

`det_goal`: fits close enough to the least loss and the greedy rule give the same bins, up to bins
that end outside of the calm blocks. The proof is section 3 of `oracle/notes/sparse-lean.md`.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Sparse
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)

namespace Det

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {δ z r₀ Y ε E : ℝ} {r₁ : EReal} {B M T K k : ℕ}
  {μ₀ ν μ τ : ℝ} {X : Fin n → ℝ} {P : Bins}

/-- The tolerance: small compared with the distance at the last places that are used. -/
theorem exists_tol (h : Frame f D n δ z r₀ r₁ Y) (hδ : 0 < δ) (hY : 0 < ε * Y) {κ : ℝ}
    (hκ : 0 < κ) : ∃ q : ℝ, 0 < q ∧ ∀ x, r₀ < x → place f n r₀ x < (1 - ε / 2) * Y →
      q * (x - z) < κ := by
  have hV := chart h hδ
  rcases le_or_gt ((1 - ε / 2) * Y) 0 with h1 | h1
  · refine ⟨1, one_pos, fun x hx hx' => ?_⟩
    linarith [hV.nonneg hx.le]
  obtain ⟨w, hw⟩ := hV.onto _ h1 (by linarith)
  have hrw : r₀ < w := hV.lt_place (hw ▸ h1)
  have hz : 0 < w - z := by linarith [h.left]
  refine ⟨κ / (w - z), div_pos hκ hz, fun x hx hx' => ?_⟩
  have h2 : x < w := hV.lt_of_lt (by rw [hw]; exact hx')
  rw [div_mul_eq_mul_div, div_lt_iff₀ hz]
  exact mul_lt_mul_of_pos_left (by linarith) hκ

/-- The slack `B` is not small. -/
theorem three_le (hε : 0 < ε ∧ ε ≤ 1 / 50) (h : 36 * (2 / 3 : ℝ) ^ (B / 2 : ℝ) ≤ ε ^ 4 / 24) :
    3 ≤ B := by
  by_contra h1
  have h2 : (B : ℝ) / 2 ≤ 1 := by
    have : (B : ℝ) ≤ 2 := by exact_mod_cast (by omega : B ≤ 2)
    linarith
  have h3 : (2 / 3 : ℝ) ^ (1 : ℝ) ≤ (2 / 3 : ℝ) ^ (B / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2
  rw [Real.rpow_one] at h3
  have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.1.le (by linarith [hε.2])
  linarith

/-- The number of bins with `k` observations is the number of their last observations. -/
theorem lastIn_eq (h : Frame f D n δ z r₀ r₁ Y) (hδ : 0 < δ) (hP : OracleCount.LineFit X P)
    (k : ℕ) :
    lastIn r₀ r₁ X P k = {ξ | FitAt (place f n r₀) X P (marks f r₀ r₁ X) k ξ}.ncard := by
  have hV := chart h hδ
  have hn := h.one_le
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S : Set (ℝ × ℝ) := {e ∈ (P : Set (ℝ × ℝ)) | n * sampleMass X e.1 e.2 = k ∧
    ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧ ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i} with hS
  have h1 : ∀ e ∈ S, ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧
      ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i := fun e he => he.2.2
  choose! i hi using h1
  have h2 : {ξ | FitAt (place f n r₀) X P (marks f r₀ r₁ X) k ξ} =
      (fun e => place f n r₀ (X (i e))) '' S := by
    ext ξ
    constructor
    · rintro ⟨⟨_, ⟨⟨m, rfl⟩, h3⟩, rfl⟩, e, he, h4, m', h5, h6, h7⟩
      have h8 := (Prob.place_mem h _).2 h3
      obtain h9 : X m = X m' := hV.inj h8.1 h8.2 h6.symm
      rw [← h9] at h5 h7
      have heS : e ∈ S := ⟨he, by rw [obs_eq hn, h4], m, h5, h3, h7⟩
      refine ⟨e, heS, ?_⟩
      have h10 := hi e heS
      dsimp only
      rw [le_antisymm (h7 _ h10.1) (h10.2.2 _ h5)]
    · rintro ⟨e, he, rfl⟩
      obtain ⟨h3, h4, h5⟩ := hi e he
      have h6 := he.2.1
      rw [obs_eq hn] at h6
      exact ⟨⟨_, ⟨⟨_, rfl⟩, h4⟩, rfl⟩, e, he.1, by exact_mod_cast h6, _, h3, rfl, h5⟩
  rw [h2, InjOn.ncard_image]
  · rfl
  · intro e he d hd hed
    obtain ⟨h3, h4, -⟩ := hi e he
    obtain ⟨h5, -, -⟩ := hi d hd
    have h8 := (Prob.place_mem h _).2 h4
    have h9 : X (i e) = X (i d) := hV.inj h8.1 h8.2 hed
    rw [← h9] at h5
    exact same_bin hP he.1 hd.1 h3 h5

end Det

open Det

/-- **Theorem D.** The deterministic part of the sparse law. -/
theorem det_goal : DetGoal := by
  intro f D n δ z r₀ r₁ Y hF ε B M T K μ₀ ν μ hC E hL X hX hE
  obtain ⟨hε, hε'⟩ := hC.eps
  obtain ⟨hδ, hδ'⟩ := hC.delta
  have hV := chart hF hδ
  have hn := hF.one_le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < ε * Y := by linarith [hL.error.1, hL.error.2]
  have hY' : 0 < Y := (mul_pos_iff_of_pos_left hε).1 hY
  have hεY : ε * Y ≤ 1 / 50 * Y := mul_le_mul_of_nonneg_right hε' hY'.le
  have hμ₀ := hC.apart.1
  have hν : 0 < ν := by rw [hC.nu]; positivity
  have hμ : 0 < μ := by rw [hC.mu]; positivity
  have hh : 0 < ε * Y / 2 := by linarith
  obtain ⟨q, hq, hqx⟩ := exists_tol hF hδ hY
    (κ := min ((ε * Y / 2) ^ 2 / 16) (min (μ / 2) ν)) (by positivity)
  refine ⟨q / n ^ 2, by positivity, fun P hP l hl => ?_⟩
  have hN := near_of (r₀ := r₀) hF.density.integrable hn hF.domain.interval hP
  rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ^ 2 ≠ 0)] at hN
  have hc : ∀ a b, a < b → |(obs X a b : ℝ) - (place f n r₀ b - place f n r₀ a)| ≤ E := by
    intro a b hab
    rw [← obs_eq hn]; exact hE a b hab
  have ctx : Ctx (place f n r₀) D X P (marks f r₀ r₁ X) δ z r₀ Y ε B M T K μ₀ ν μ q := by
    refine
      { chart := hV
        near := hN
        inj := hX
        marks := ?_
        cross := fun l r hlr hl => ?_
        eps := hε
        start := hY
        half := hδ'
        tol := fun x hx hx' => ?_
        late := hC.late
        early := hC.early
        late' := hL.late
        early' := hL.early
        double := hL.double
        guard := three_le hC.eps hC.guard.2
        block := hC.block.1
        apart := ⟨hμ₀, hC.apart.2.1⟩
        nu := ?_
        mu := ?_ }
    · rw [marks]; congr 2; ext x; exact (Prob.place_mem hF x).symm
    · obtain ⟨w, hw⟩ := hV.onto (ε * Y / 2) hh (by linarith)
      have h1 := no_cross hV hN hh (by linarith) hc (by linarith [hL.error.2]) hL.deep hw
        ((hqx w (hV.lt_place (hw ▸ hh)) (by rw [hw]; linarith)).trans_le (min_le_left _ _)) hlr hl
      linarith
    · have h1 := (hqx x hx (by linarith)).trans_le (min_le_right _ _)
      exact ⟨h1.trans_le (min_le_left _ _), h1.trans_le (min_le_right _ _)⟩
    · rw [hC.nu]; exact div_mul_cancel₀ _ (by positivity)
    · rw [hC.mu]; exact div_mul_cancel₀ _ (by positivity)
  have hΞ := ctx.finite
  obtain ⟨u, hu, hb, hT⟩ := hl
  simp only [lastIn_eq hF hδ hP.1.1, sizeCount_eq hΞ hb, greedyAt_upto hu hb hT]
  refine sum_abs_sub_le (N := n + (marks f r₀ r₁ X).ncard) hΞ (fun k ξ h1 => ⟨h1.1, ?_⟩)
    (fun k ξ h1 => ⟨?_, ?_⟩) (fun _ _ _ => ctx.fitAt_functional) (fun _ _ _ h1 h2 => h1.functional h2)
    fun ξ hξ hS k => ?_
  · obtain ⟨-, e, -, rfl, -⟩ := h1
    exact (obs_le X _ _).trans (Nat.le_add_right _ _)
  · obtain ⟨_, _, _, _, _, h2⟩ := h1; exact h2.1
  · obtain ⟨p, t, -, h2, -⟩ := h1
    rw [← h2.count_eq]
    exact (ncard_le_ncard inter_subset_left hΞ).trans (Nat.le_add_left _ _)
  · rw [mem_ofPred_eq, not_not] at hS
    obtain ⟨j, hj, h1⟩ := hS
    exact ctx.agree hj hξ h1 k

end TameBins.Sparse
