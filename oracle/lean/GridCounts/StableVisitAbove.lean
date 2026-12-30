module
public import GridCounts.StableOrder
import Mathlib.Tactic

/-! # Vertical separation throughout the overlap of two bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At each end of an overlap, one chord takes a sampled height.
The signed chord difference is affine and attains its minimum at an end.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {L h σ a b p : ℝ} {W : ℝ → ℝ} {y : ℕ → ℝ} {m i : ℕ}

private theorem aboveAt_chord (hy : Route S 0 L y m) (hu : aboveAt W h σ p y m)
    (hi : i < m) (hl : y i ≤ p) (hr : p ≤ y (i+1)) :
    h < σ * (W p - splitChord W p (y i) (y (i+1))) := by
  obtain ⟨n,hn,hnl,hnr,hg⟩ := hu
  have h₁ := (hy.mono.lt_iff_lt hi.le hn).mp (hl.trans_lt hnr)
  have h₂ := (hy.mono.lt_iff_lt hn.le hi).mp (hnl.trans_le hr)
  rwa [show i = n by omega]

private theorem aboveBin_end (hy : Route S 0 L y m) (hab : a < b)
    (hu : OracleCount.GridCone.aboveBin W h σ a b y m) (hi : i < m)
    (ha : a ≤ p) (hb : p ≤ b) (hl : y i ≤ p) (hr : p ≤ y (i+1))
    (he : p = a ∨ p = b ∨ p = y i ∨ p = y (i+1)) :
    h < σ * (splitChord W p a b - splitChord W p (y i) (y (i+1))) := by
  rcases ha.eq_or_lt with rfl|ha
  · rw [show splitChord W a a b = W a by simp [splitChord]]
    exact aboveAt_chord hy hu.1 hi hl hr
  rcases hb.eq_or_lt with rfl|hb
  · rw [show splitChord W p a p = W p by simp [splitChord,(sub_pos.mpr hab).ne']]
    exact aboveAt_chord hy hu.2.1 hi hl hr
  have h' := (he.resolve_left ha.ne').resolve_left hb.ne
  rcases h' with rfl|rfl
  · rw [show splitChord W (y i) (y i) (y (i+1)) = W (y i) by simp [splitChord],
      ← neg_sub (W (y i)),mul_neg,← neg_mul]
    exact hu.2.2 i hi.le ha hb
  · rw [show splitChord W (y (i+1)) (y i) (y (i+1)) = W (y (i+1)) by
      simp [splitChord,(sub_pos.mpr (hy.inc i hi)).ne'],
      ← neg_sub (W (y (i+1))),mul_neg,← neg_mul]
    exact hu.2.2 (i+1) hi ha hb

theorem Route.aboveBin_gap (hy : Route S 0 L y m) (hσ : |σ| = 1) (hab : a < b)
    (hu : OracleCount.GridCone.aboveBin W h σ a b y m) (hi : i < m) (ha : a ≤ p) (hb : p ≤ b)
    (hl : y i ≤ p) (hr : p ≤ y (i+1)) :
    h < |splitChord W p a b - splitChord W p (y i) (y (i+1))| := by
  let F (z : ℝ) := σ * (splitChord W z a b - splitChord W z (y i) (y (i+1)))
  let v := σ * ((W b-W a)/(b-a) - (W (y (i+1))-W (y i))/(y (i+1)-y i))
  have step (z : ℝ) : F p = F z + v * (p-z) := by
    unfold F v splitChord
    ring
  suffices h < F p by
    refine this.trans_le ((le_abs_self _).trans_eq ?_)
    unfold F
    rw [abs_mul,hσ,one_mul]
  rcases le_total 0 v with hv|hv
  · have he := max_le ha hl
    have hlo : h < F (max a (y i)) :=
      aboveBin_end hy hab hu hi (le_max_left _ _) (he.trans hb) (le_max_right _ _) (he.trans hr)
        ((max_choice a (y i)).imp_right fun h => Or.inr (Or.inl h))
    rw [step (max a (y i))]
    exact hlo.trans_le (le_add_of_nonneg_right (mul_nonneg hv (sub_nonneg.mpr he)))
  · have he := le_min hb hr
    have hhi : h < F (min b (y (i+1))) :=
      aboveBin_end hy hab hu hi (ha.trans he) (min_le_left _ _) (hl.trans he) (min_le_right _ _)
        (.inr ((min_choice b (y (i+1))).imp_right Or.inr))
    rw [step (min b (y (i+1)))]
    exact hhi.trans_le (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hv (sub_nonpos.mpr he)))

end OracleCount.GridCone
