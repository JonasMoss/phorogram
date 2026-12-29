module
public import GridCounts.WindowMomentDepth
public import GridCounts.ConeSampleSelect
import Mathlib.Tactic

/-! # Expected charge for the fixed sample

For oracle/notes/ratio-one-general.md, §3, Corollary 3. Test for common
knots at the two ends of the window, leaving a gap on either side
of the cell. The last cell may be short. The cell second moments
from Lemma 2 remain hypotheses.
-/

open Set MeasureTheory Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n r : ℕ} {T G β₀ a A B L U σ : ℝ}

def flankMiss (n : ℕ) (T G β₀ a A B L U σ : ℝ) (i : Fin r) : Set (Fin n → ℝ) :=
  if windowDepth i ≤ 1 then univ
  else {w | ¬ NaturalKnot n (draw n w) T G β₀ a A B L U σ}

theorem flankMiss_meas (hG : 0 < G) (i : Fin r) :
    MeasurableSet (flankMiss n T G β₀ a A B L U σ i) := by
  unfold flankMiss
  split
  · exact MeasurableSet.univ
  · exact (naturalKnot_meas hG).compl

def cellMiss (n : ℕ) (T G β₀ a A B L U σ : ℝ) (i : Fin r) : Set (Fin n → ℝ) :=
  let s := ((windowDepth i - 1:ℕ):ℝ)/T
  flankMiss n T G β₀ a A B L (L+s) σ i ∪ flankMiss n T G β₀ a A B (U-s) U σ i

/-- A uniform estimate, including windows whose length in natural
units lies strictly between r-1 and r. -/
theorem SampleRate.window_moment {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {δ C c : ℝ} {T G : ℕ → ℝ}
    (h : SampleRate P f δ C c) (hc : 0 < c) (hr : SampleRegime T G) (hβ : 0 ≤ β₀) :
    ∀ᶠ n in atTop, ∀ {a A B L U σ Q : ℝ} {r : ℕ} {K : Fin r → (Fin n → ℝ) → ℝ},
      0 ≤ A → A ≤ L → U ≤ B → B ≤ 1 → T n*(B-A) ≤ 2*(Real.log n)^2 →
      δ ≤ |σ| → PhysicalSlope A B σ f → (r:ℝ)-1 < T n*(U-L) →
      0 ≤ Q → (∀ i, MemLp (K i) 2 (iidLaw P n)) →
      (∀ i, (∫ w, (K i w)^2 ∂iidLaw P n) ≤ Q^2) →
      let E := cellMiss (r := r) n (T n) (G n) β₀ a A B L U σ
      Integrable (windowCharge E K) (iidLaw P n) ∧
        (∫ w, windowCharge E K w ∂iidLaw P n) ≤ windowConstant (max 1 (2*C)) c 4 * Q := by
  filter_upwards [h hr hβ,hr.root,hr.size] with n hrate ht hg
  intro a A B L U σ Q r K ha hL hU hb hw hσ hs hlen hQ hk h₂
  refine flanks_moment (C := C) 1 hc hQ
    (fun i => flankMiss_meas hg i) (fun i => flankMiss_meas hg i) ?_ hk h₂
  intro i hi
  simp only [flankMiss,ite_eq_right hi.not_ge]
  let d : ℝ := ((windowDepth i - 1:ℕ):ℝ)
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (by omega : 1 ≤ windowDepth i - 1)
  have hu : d ≤ T n*(U-L) := by
    apply le_trans _ hlen.le
    rw [le_sub_iff_add_le]
    dsimp [d]
    exact_mod_cast (by unfold windowDepth; omega : windowDepth i - 1 + 1 ≤ r)
  have hgap := (div_le_iff₀' ht).mpr hu
  refine ⟨hrate ha hL (by change L + d/T n ≤ B; linarith) hb hw hd ?_ hσ hs,
    hrate ha (by change A ≤ U - d/T n; linarith) hU hb hw hd ?_ hσ hs⟩
  · rw [add_sub_cancel_left,mul_div_cancel₀ _ ht.ne']
  · rw [sub_sub_cancel,mul_div_cancel₀ _ ht.ne']

end OracleCount.GridCone
