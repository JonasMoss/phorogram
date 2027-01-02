module
public import GridCounts.WindowAdjacentMerge
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Adjacent chord slopes for either sign of the price

For oracle/notes/ratio-one-general.md, §3, Lemma 2, (3.1).
The empirical height difference is controlled by twice the target
contrast and a square-root term for a negative price. Subtract the
contrast of the true density to obtain the centred chord estimate.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure BoundedSlope (A B D : ℝ) (q : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ D
  cont : ContinuousOn q (Icc A B)
  diff : DifferentiableOn ℝ q (Ioo A B)
  bound : ∀ t ∈ Ioo A B, |deriv q t| ≤ D

variable {a b c A B D E p : ℝ} {M Y f q : ℝ → ℝ}

namespace BoundedSlope

private theorem secant (h : BoundedSlope A B D q)
    (ha : A ≤ a) (hb : b ≤ B) (hab : a ≤ b) :
    |q b-q a| ≤ D*(b-a) := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope q hlt
    (h.cont.mono (Icc_subset_Icc ha hb)) (h.diff.mono (Ioo_subset_Ioo ha hb))
  have h' := h.bound t (Ioo_subset_Ioo ha hb ht)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hlt)] at h'
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp h'

private theorem mean_close (h : BoundedSlope A B D q)
    (ha : A ≤ a) (hb : b ≤ B) (hab : a < b) (t : ℝ) (ht : t ∈ Icc a b) :
    |binMean q a b-q t| ≤ D*(b-a) := by
  have hq := (h.cont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc
    (μ := volume) hab.le
  have hu : ∀ x ∈ uIoc a b, ‖q x-q t‖ ≤ D*(b-a) := by
    rw [uIoc_of_le hab.le]
    intro x hx
    rw [Real.norm_eq_abs]
    rcases le_total t x with htx|hxt
    · exact (h.secant (ha.trans ht.1) (hx.2.trans hb) htx).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 ht.1) h.nonneg)
    · rw [abs_sub_comm]
      exact (h.secant (ha.trans hx.1.le) (ht.2.trans hb) hxt).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hx.1.le) h.nonneg)
  have hp := sub_pos.mpr hab
  have v := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [intervalIntegral.integral_sub hq intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul, Real.norm_eq_abs,abs_of_pos hp] at v
  rw [binMean,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact v

theorem mean_contrast (h : BoundedSlope A B D q)
    (ha : A ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ B) :
    |binMean q a b-binMean q b c| ≤ D*(c-a) := by
  have hl := h.mean_close ha (hbc.le.trans hc) hab b ⟨hab.le,le_rfl⟩
  have hr := h.mean_close (ha.trans hab.le) hc hbc b ⟨le_rfl,hbc.le⟩
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ (q b) _).trans (by linarith only [hl,hr])

end BoundedSlope

/-- Only a negative price increases the upper bound. -/
private theorem merge_slope {l r X Q : ℝ} (hl : 0 < l) (hr : 0 < r)
    (h : 0 ≤ l*r/(l+r)*(Q^2-(X-Q)^2)-p) :
    |X| ≤ 2*|Q|+√(max (-p) 0*(l+r)/(l*r)) := by
  have hp : 0 ≤ max (-p) 0 := le_max_right _ _
  have he : -p ≤ max (-p) 0 := le_max_left _ _
  have h₁ : l*r/(l+r)*((X-Q)^2-Q^2) ≤ max (-p) 0 := by linarith only [h,he]
  have hs : (X-Q)^2-Q^2 ≤ max (-p) 0*(l+r)/(l*r) := by
    rwa [div_mul_eq_mul_div,div_le_iff₀ (by positivity),
      ← le_div_iff₀' (by positivity : 0 < l*r)] at h₁
  let z := max (-p) 0*(l+r)/(l*r)
  have hz : 0 ≤ z := by unfold z; positivity
  have hs' : |X-Q| ≤ |Q|+√z := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,add_sq,sq_abs,Real.sq_sqrt hz]
    change (X-Q)^2-Q^2 ≤ z at hs
    linarith only [hs,mul_nonneg (by positivity : 0 ≤ 2*|Q|) (sqrt_nonneg z)]
  change |X| ≤ 2*|Q|+√z
  linarith only [hs',abs_sub_abs_le_abs_sub X Q]

/-- Two adjacent bins of an optimum cannot have an arbitrarily large
jump in their observed heights. This needs only a local target bound. -/
theorem adjacent_height_bound (hq : BoundedSlope A B D q)
    (ha : A ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ B)
    (h : histogramFee M q p a b + histogramFee M q p b c ≤ histogramFee M q p a c) :
    |chordSlope M a b-chordSlope M b c| ≤
      2*D*(c-a)+√(max (-p) 0*(c-a)/((b-a)*(c-b))) := by
  have h' := sub_nonneg.mpr h
  rw [histogramFee_merge M p hab hbc (hq.cont.mono (Icc_subset_Icc ha hc)),
      show c-a = b-a+(c-b) by ring] at h'
  have hm := merge_slope (sub_pos.mpr hab) (sub_pos.mpr hbc) h'
  rw [show b-a+(c-b) = c-a by ring] at hm
  linarith only [hm,hq.mean_contrast ha hab hbc hc]

variable {S : Set ℝ} {x : ℕ → ℝ} {i n : ℕ}

/-- Lemma 2, (3.1). The path Y is the observed cumulative mass M
centred by f. The derivative bounds for f and q are E and D. -/
theorem BestPath.adjacent_chord (hx : BestPath S (histogramFee M q p) x n)
    (hi : i+2 ≤ n) (ha : A ≤ x i) (hc : x (i+2) ≤ B)
    (h : CentredOn (S ∩ Icc A B) M f Y)
    (hf : BoundedSlope A B E f) (hq : BoundedSlope A B D q) :
    let a := x i
    let b := x (i+1)
    let c := x (i+2)
    |chordSlope Y a b-chordSlope Y b c| ≤
      (2*D+E)*(c-a)+√(max (-p) 0*(c-a)/((b-a)*(c-b))) := by
  have hab := hx.inc i (by omega)
  have hbc := hx.inc (i+1) hi
  have h₁ : x i ∈ S ∩ Icc A B := ⟨hx.mem i (by omega),ha,(hab.trans hbc).le.trans hc⟩
  have h₂ : x (i+1) ∈ S ∩ Icc A B :=
    ⟨hx.mem _ (by omega),ha.trans hab.le,hbc.le.trans hc⟩
  have h₃ : x (i+2) ∈ S ∩ Icc A B := ⟨hx.mem _ hi,ha.trans (hab.trans hbc).le,hc⟩
  have he {y z : ℝ} (hy : y ∈ S ∩ Icc A B) (hz : z ∈ S ∩ Icc A B) (hyz : y < z) :
      chordSlope Y y z = chordSlope M y z-binMean f y z := by
    rw [chordSlope,h y hy z hz hyz,sub_div,chordSlope,binMean]
  dsimp only
  rw [he h₁ h₂ hab,he h₂ h₃ hbc,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [adjacent_height_bound hq ha hab hbc hc (hx.no_merge hi),
    hf.mean_contrast ha hab hbc hc]

end OracleCount.GridCone
