module

public import TameBins.CriticalCutSides
public import TameBins.CriticalCutCore
import Mathlib.Tactic

/-!
# Block E: cuts on an arm are cheap

`cut_arm` is Lemma C of `oracle/notes/contents-proof.md` for the ends of the line, and part 1 of Lemma E
for the poles. Both are `cut_core` with the bounds of `CriticalCutSides`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse.Ends OracleCount

namespace Cut

variable {f : ℝ → ℝ} {n : ℕ} {e : End} {b c v κ δ lam R : ℝ}

theorem pop_eq (f : ℝ → ℝ) (n : ℕ) (x y : ℝ) : pop f n x y = n * gapOf f x y := rfl

/-- The places at a larger distance than `e.pt v`. -/
def Out (e : End) (v : ℝ) : Set ℝ := {y | Real.exp (e.ρ * v) < far e y}

/-- The places on the other side of `e.pt v`, but not beyond a pole. -/
def In (e : End) (v : ℝ) : Set ℝ := {y | far e y < Real.exp (e.ρ * v) ∧ (e.ρ = 1 ∨ 0 < far e y)}

/-- An interval around `e.pt v` has one end at a smaller and one at a larger distance. -/
theorem mid_iff (e : End) (v a b : ℝ) :
    Mid a (e.pt v) b ∧ (far e a < Real.exp (e.ρ * v)) ↔
      far e a < Real.exp (e.ρ * v) ∧ Real.exp (e.ρ * v) < far e b := by
  have h : Real.exp (e.ρ * v) = far e (e.pt v) := (far_pt e v).symm
  rw [h]
  unfold Mid far
  rcases e.dir with h1 | h1 <;> rw [h1]
  · constructor
    · rintro ⟨⟨h2, h3⟩ | ⟨h2, h3⟩, h4⟩ <;> constructor <;> linarith
    · rintro ⟨h2, h3⟩; exact ⟨.inl ⟨by linarith, by linarith⟩, h2⟩
  · constructor
    · rintro ⟨⟨h2, h3⟩ | ⟨h2, h3⟩, h4⟩ <;> constructor <;> linarith
    · rintro ⟨h2, h3⟩; exact ⟨.inr ⟨by linarith, by linarith⟩, h2⟩

/-- The hypotheses of `cut_core` hold far out on every arm. -/
theorem exists_sides (hf : Density f) (h : Flat f e b) : ∃ C q, 0 < C ∧ 0 < q ∧ ∃ v₀, ∀ v ≥ v₀,
    ∀ n : ℕ, Sides f n (e.pt v) (Real.exp (e.ρ * v)) (n * e.psi f v) C (n * q) (In e v)
      (Out e v) := by
  obtain ⟨v₁, h1⟩ := low_gap hf h
  obtain ⟨C, hC, h2⟩ := far_gap hf h
  obtain ⟨q, hq, v₂, h3⟩ := high_gap hf h
  refine ⟨C, q, hC, hq, max (max v₁ v₂) (b + 1), fun v hv n => ?_⟩
  have hv1 : v₁ ≤ v := (le_max_left _ _).trans ((le_max_left _ _).trans hv)
  have hv2 : v₂ ≤ v := (le_max_right _ _).trans ((le_max_left _ _).trans hv)
  have hv3 : b + 1 ≤ v := (le_max_right _ _).trans hv
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  refine ⟨fun a ha b hb => ((mid_iff e v a b).2 ⟨ha.1, hb⟩).1, fun y hy => ?_, fun y hy hy' => ?_,
    fun y hy hy' => ?_, fun y hy hy' => ?_⟩
  · rw [pop_eq]
    exact (mul_le_mul_of_nonneg_left (h1 v hv1 y hy) hn).trans_eq (by ring)
  · rw [pop_eq]
    exact (mul_le_mul_of_nonneg_left (h2 v hv3 y hy hy') hn).trans_eq (by ring)
  · rw [pop_eq]
    exact (mul_le_mul_of_nonneg_left (near_gap hf h hv3 hy.1.le hy') hn).trans_eq (by ring)
  · obtain ⟨g1, g2⟩ := h3 v hv2 y hy.1 hy.2 hy'
    simp only [pop_eq]
    refine ⟨by linarith [mul_le_mul_of_nonneg_left g1 hn], g2.imp (fun g => ?_) fun g =>
      ⟨by gcongr; exact g.1, fun y' h' => by gcongr; exact g.2 y' h'⟩⟩
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left g hn)

end Cut

open Cut

/-- **Block E.** With a probability close to one, all cuts at a place far out on an arm are cheap. -/
theorem cut_arm : CutArm := by
  intro f hf hl e p h hL κ δ hκ hδ
  obtain ⟨A, hA⟩ := dev_sup
  have hA0 := hA.1
  obtain ⟨b, -, hb⟩ := exists_flat hf.density.integrable h hL
  obtain ⟨C, q, hC, hq, v₀, hs⟩ := exists_sides hf.density hb
  set κ' := κ / 6
  have hκ' : 0 < κ' := by positivity
  set K := 28 * A / κ' + 4 * A * C / κ' + 300 * A
  have hK : 0 < K := by positivity
  set R₀ := max 4 (max (9 / κ') (K / δ))
  have hR₀ : 4 ≤ R₀ := le_max_left _ _
  refine ⟨R₀ ^ 6, v₀, fun n v hv hn => ?_⟩
  set lam := n * e.psi f v
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hn
  have hn0 : (0:ℝ) < n := by
    refine lt_of_le_of_ne n.cast_nonneg fun h0 => ?_
    simp only [lam, ← h0, zero_mul, lt_irrefl] at hlam
  set R := lam ^ (1 / 6 : ℝ)
  have hR6 : R ^ 6 = lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
  have hR8 : R ^ 8 = lam ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
  have hR : R₀ ≤ R := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
    rwa [hR6]
  have hR4 : 4 ≤ R := hR₀.trans hR
  have hRκ : 9 / κ' ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRδ : K / δ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hs' := hs v hv n
  change Sides f n _ _ lam _ _ _ _ at hs'
  rw [← hR6] at hs'
  have ht := Real.exp_pos (e.ρ * v)
  have key := cut_core hA hf.density hs' ht (by positivity) hC hκ' (by linarith) (by nlinarith) (by
    rw [div_le_iff₀ hκ'] at hRκ
    have : R ≤ R ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith)
  refine key.mono ?_ fun X hX l r hl hr hz => ?_
  · change K / R ≤ δ
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ] at hRδ
    linarith
  have hgoal : n ^ 2 * cutCost f X l (e.pt v) r ≤ 6 * (κ' * R ^ 8 / Real.exp (e.ρ * v)) := by
    rw [cut_eq hf.density X hl hr]
    -- a pole outside of the bin lies on the side of the end that is closer to it
    have pole : ∀ a c, (e.ρ = 1 ∨ e.z ∉ uIcc a c) → far e a < Real.exp (e.ρ * v) →
        Real.exp (e.ρ * v) < far e c → a ∈ In e v := by
      intro a c h1 h2 h3
      refine ⟨h2, h1.imp id fun h4 => ?_⟩
      by_contra! h5
      refine h4 (mem_far e ?_)
      have : far e e.z = 0 := by simp [far]
      rw [this]
      exact mem_uIcc.2 (.inl ⟨h5, (ht.trans h3).le⟩)
    rcases lt_or_ge (far e l) (Real.exp (e.ρ * v)) with h1 | h1
    · have h2 := ((mid_iff e v l r).1 ⟨.inl ⟨hl, hr⟩, h1⟩).2
      exact hX l (pole l r (by rwa [uIcc_of_le (hl.trans hr).le]) h1 h2) r h2
    · have h2 : far e r < Real.exp (e.ρ * v) := by
        by_contra! h3
        have h4 := far_mem e (mem_uIcc.2 (.inl ⟨hl.le, hr.le⟩))
        rw [far_pt] at h4
        have h5 := far_pt e v
        rcases mem_uIcc.1 h4 with h6 | h6
        · exact hl.ne (far_inj e (by linarith [h6.1]))
        · exact hr.ne' (far_inj e (by linarith [h6.1]))
      have h3 := ((mid_iff e v r l).1 ⟨.inr ⟨hl, hr⟩, h2⟩).2
      have h4 := hX r (pole r l (by rwa [uIcc_comm, uIcc_of_le (hl.trans hr).le]) h2 h3) l h3
      rw [val_comm f X l r]; linarith
  rw [le_div_iff₀ (by positivity)]
  calc cutCost f X l (e.pt v) r * (n ^ 2 * Real.exp (e.ρ * v))
      = n ^ 2 * cutCost f X l (e.pt v) r * Real.exp (e.ρ * v) := by ring
    _ ≤ 6 * (κ' * R ^ 8 / Real.exp (e.ρ * v)) * Real.exp (e.ρ * v) := by gcongr
    _ = κ * lam ^ (4 / 3 : ℝ) := by
      rw [← hR8]; simp only [κ']; field_simp

end TameBins.Profile.Tails
