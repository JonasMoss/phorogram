import SharpRisk.LowerBound
import Mathlib.Tactic

/-! # A sample whose counts follow a given distribution function

The m quantiles of a distribution function Φ on [0,1] are a sample whose empirical distribution
function is within 1/m of Φ. -/

open Set
noncomputable section
namespace OracleCount.BiasShare

theorem exists_sample {Φ : ℝ → ℝ} (h0 : Φ 0 = 0) (h1 : Φ 1 = 1) (hm : MonotoneOn Φ (Icc 0 1))
    (hl : ∀ r ∈ Ioc (0:ℝ) 1, ∀ v < Φ r, ∃ s ∈ Ico 0 r, v < Φ s) {m : ℕ} (hm0 : 0 < m) :
    ∃ X : Fin m → ℝ, (∀ i, 0 ≤ X i) ∧ ∀ r ∈ Icc (0:ℝ) 1, |leftCDF X r - Φ r| ≤ 1/m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  let S (j : Fin m) : Set ℝ := {x | x ∈ Icc (0:ℝ) 1 ∧ Φ x ≤ (j:ℝ)/m}
  have S0 (j : Fin m) : (0:ℝ) ∈ S j := ⟨⟨le_rfl, zero_le_one⟩, by rw [h0]; positivity⟩
  have Sb (j : Fin m) : BddAbove (S j) := ⟨1, fun x hx => hx.1.2⟩
  have key (j : Fin m) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : sSup (S j) < r ↔ (j:ℝ) < m*Φ r := by
    have e : (j:ℝ) < m*Φ r ↔ (j:ℝ)/m < Φ r := by rw [div_lt_iff₀ hm', mul_comm]
    rw [e]
    constructor
    · intro h
      by_contra! h2
      exact absurd (le_csSup (Sb j) ⟨hr, h2⟩) (not_le.2 h)
    · intro h
      have r0 : 0 < r := by
        refine lt_of_le_of_ne hr.1 fun e => ?_
        rw [← e, h0] at h
        exact absurd h (not_lt.2 (by positivity))
      obtain ⟨s, hs, h2⟩ := hl r ⟨r0, hr.2⟩ _ h
      refine (csSup_le ⟨0, S0 j⟩ fun x hx => ?_).trans_lt hs.2
      by_contra! h3
      exact absurd (hm ⟨hs.1, hs.2.le.trans hr.2⟩ hx.1 h3.le) (not_le.2 (hx.2.trans_lt h2))
  refine ⟨fun j => sSup (S j), fun j => le_csSup (Sb j) (S0 j), fun r hr => ?_⟩
  have p0 : 0 ≤ Φ r := h0 ▸ hm ⟨le_rfl, zero_le_one⟩ hr hr.1
  have p1 : Φ r ≤ 1 := h1 ▸ hm hr ⟨zero_le_one, le_rfl⟩ hr.2
  have hc : (∑ j : Fin m, if sSup (S j) < r then (1:ℝ) else 0) = ⌈m*Φ r⌉₊ := by
    simp only [key _ r hr]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if (j:ℝ) < m*Φ r then (1:ℝ) else 0) m,
      Finset.sum_boole]
    congr 1
    have : (Finset.range m).filter (fun j : ℕ => (j:ℝ) < m*Φ r) = Finset.range ⌈m*Φ r⌉₊ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have : (j:ℝ) < m := h.trans_le (mul_le_of_le_one_right hm'.le p1)
      exact_mod_cast this
    rw [this, Finset.card_range]
  rw [leftCDF, hc, abs_le]
  have a1 := Nat.le_ceil (m*Φ r)
  have a2 := Nat.ceil_lt_add_one (show 0 ≤ m*Φ r by positivity)
  constructor
  · have : Φ r ≤ (⌈m*Φ r⌉₊:ℝ)/m := by rw [le_div_iff₀ hm']; linarith
    have : (0:ℝ) < 1/m := by positivity
    linarith
  · have : (⌈m*Φ r⌉₊:ℝ)/m ≤ Φ r + 1/m := by
      rw [div_le_iff₀ hm', add_mul, one_div, inv_mul_cancel₀ hm'.ne']; linarith
    linarith

end OracleCount.BiasShare
