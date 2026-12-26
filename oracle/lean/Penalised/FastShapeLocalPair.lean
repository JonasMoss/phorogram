module
public import Penalised.FastTouch
import Mathlib.Tactic

/-! A sharp simultaneous score cap for all touching pairs with a shared
knot in the window, and for all single bins contained in the window. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeLocalPair
open MeasureTheory Real Set Filter

def Good {n : ℕ} (Q : Measure ℝ) (X : Fin n → ℝ) (w u p q T : ℝ) :=
  (∀ e, short w u e → e.2.1 ∈ Icc p q → pairScore Q e X ≤ T) ∧
  ∀ l r : ℝ, p ≤ l → r ≤ q → w ≤ r-l → r-l ≤ u → score Q (Ico l r) X ^ 2 ≤ T

/-- When there is no space to append a bin at the right, prepend one.
The extra bin lies in [0,1] but can leave the target window. -/
theorem of_pairs {n : ℕ} {Q : Measure ℝ} {X : Fin n → ℝ} {w u p q T : ℝ}
    (hw : 0 < w) (hu : 3*u ≤ 1) (hp : 0 ≤ p) (hq : q ≤ 1)
    (h : ∀ e, short w u e → e.2.1 ∈ Icc p q → pairScore Q e X ≤ T) :
    Good Q X w u p q T := by
  refine ⟨h,?_⟩
  intro l r hl hr hlr hlen
  by_cases hx : r+w ≤ 1
  · have hz := h (l,r,r+w) (by unfold short; dsimp; exact ⟨by linarith,hx,hlr,hlen,by linarith,by linarith⟩)
      (show r ∈ Icc p q from ⟨by linarith,hr⟩)
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz
  have hz := h (l-w,l,r) (by unfold short; dsimp; exact ⟨by linarith,hr.trans hq,by linarith,by linarith,hlr,hlen⟩)
    (show l ∈ Icc p q from ⟨hl,by linarith⟩)
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) hz

theorem local_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f g : ℝ → ℝ} {n K N : ℕ} {α β w u L H d c p q : ℝ},
    Dens f g → 2 ≤ n → Slopes f α β → 0 < α → 0 < β → 0 < w → w ≤ 1 →
    4 ≤ K → u < 2^N*w → 3*β*u ≤ 1/2 → 2 ≤ L → 1 ≤ H → 0 < d → 0 ≤ c → c < 1 →
    0 ≤ p → p ≤ q → q ≤ 1 →
    let v := n*α*w/2
    let b := cutoff L H c
    let δ := shift v (2*β/(K*α)) (level L H)
    let C := 32*exp 4+2*B*(4*β/α+1)
    (4*(N:ℝ)^2*K^3*((q-p)/w+1))*b^2 ≤ d*exp (L/2)*H →
    1 ≤ v → b / √v ≤ c → δ ≤ b →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (law (densLaw f) n).real E ≤ C*d/L ∧
      ∀ X ∉ E, Good (densLaw f) X w u p q ((b+2*δ)^2+1) := by
  obtain ⟨B,hB,h⟩ := touching_pairs_local
  refine ⟨B,hB,?_⟩
  intro f g n K N α β w u L H d c p q hd hn hf ha hβ hw hw1 hk hu hs hL hH hd' hc hc' hp hpq hq
    v b δ C hcard hv ht hδ
  have := hd.prob
  obtain ⟨R,hr,hi,he,_,hall⟩ := h hd hn hf ha hβ hw hw1 hk hu hs hL hH hd' hc hc'
    hp hpq hq hcard hv ht hδ
  let μ := law (densLaw f) n
  let F := {X : Fin n → ℝ | ¬ Good (densLaw f) X w u p q ((b+2*δ)^2+1)}
  refine ⟨toMeasurable μ F,measurableSet_toMeasurable ..,?_,
    fun _ hh => by_contra fun hh' => hh (subset_toMeasurable μ F hh')⟩
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[μ] R from Eventually.of_forall hr) hi 1
  rw [one_mul] at hmark
  change μ.real (toMeasurable μ F) ≤ _
  rw [measureReal_def,measure_toMeasurable]
  refine le_trans ?_ (hmark.trans he)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hβ' : 1 ≤ β := by
    simpa only [hd.prim_one, prim_zero, sub_zero, mul_one] using (hf 0 1 le_rfl zero_le_one le_rfl).2
  have hsmall : 3*u ≤ 1 := by
    rcases le_total u 0 with hu'|hu'
    · linarith
    linarith only [hs,mul_le_mul_of_nonneg_right hβ' hu']
  filter_upwards [hall] with X hX hbad
  by_contra hnot
  have hl : R X < 1 := lt_of_not_ge hnot
  apply hbad
  apply of_pairs hw hsmall hp hq
  intro e he' hm
  have hz := hX {e} (by simpa using And.intro he' hm) (by simp [separated])
  rw [Finset.sum_singleton,pairExcess] at hz
  linarith only [hl,(le_max_left _ _).trans hz]

end OracleCount.Penalised.Extreme.Fast.ShapeLocalPair
