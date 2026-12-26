module
public import Penalised.FastRawSite
import Mathlib.Tactic

/-! A single smooth slope piece supplies both deterministic geometry
and empirical scan hypotheses throughout its interior. The derivative
may have a jump across either endpoint of the piece. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawSmooth
open Real Set Filter Topology

/-- F is the continuous extension of the interior derivative to the
closed piece. Neither endpoint requires a two-sided derivative. -/
structure Piece (f F : ℝ → ℝ) (p q b U s T M β : ℝ) : Prop where
  left : 0 ≤ p
  right : q ≤ 1
  lip : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |ext f x-ext f y| ≤ T*|x-y|
  cont : Continuous (ext f)
  smooth : ContinuousOn F (Icc p q)
  deriv : ∀ x ∈ Ioo p q, HasDerivAt f (F x) x
  lower : ∀ x ∈ Icc p q, b ≤ ext f x
  upper : ∀ x ∈ Icc p q, ext f x ≤ U
  nonneg : 0 ≤ s
  steep : ∀ x ∈ Icc p q, s ≤ |F x|
  slope : ∀ x ∈ Icc p q, |F x| ≤ T
  ceiling : T ≤ M
  holder : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |F x-F y| ≤ M*|x-y|^β

variable {f F : ℝ → ℝ} {p q b U s T M β l r y h τ R : ℝ}

theorem Piece.ext_deriv (P : Piece f F p q b U s T M β) (x : ℝ) (hx : x ∈ Ioo p q) :
    HasDerivAt (ext f) (F x) x := by
  refine (P.deriv x hx).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (P.left.trans_lt hx.1) (hx.2.trans_le P.right)] with t ht
  exact ext_eq (Ioo_subset_Icc_self ht)

/-- The enlargement sits strictly inside the piece, so every point
needed by the scan has its ordinary derivative. -/
theorem Piece.localize (P : Piece f F p q b U s T M β) (hb : 0 < b) (hβ : 0 < β)
    (hh : 0 < h) (ht : 0 < τ) (ht' : τ ≤ 1) (hl : p < l) (hr : r < q)
    (hl' : l ≤ y-3*R*h) (hr' : y+h*τ+3*R*h ≤ r) (hR : 0 < R) :
    ShapeSeparation.Steep (ext f) l r s ∧ ShapeSpacing.Smooth (ext f) F l r y b T M β ∧
    ∃ σ, ScanActual.Smooth f F y h τ σ b U M (3*R) β := by
  have hpad : 0 < 3*R*h := by positivity
  have hlen := mul_pos hh ht
  have ht₀ : y ≤ y+h*τ := le_add_of_nonneg_right hlen.le
  have hly : l ≤ y := hl'.trans (sub_le_self _ hpad.le)
  have hyr : y+h*τ ≤ r := (le_add_of_nonneg_right hpad.le).trans hr'
  have hin : Icc l r ⊆ Ioo p q := Icc_subset_Ioo hl hr
  have hc : Icc l r ⊆ Icc p q := hin.trans Ioo_subset_Icc_self
  have ht₁ : Icc y (y+h*τ) ⊆ Ioo p q := (Icc_subset_Icc hly hyr).trans hin
  have ht₂ : Icc y (y+h*τ) ⊆ Icc p q := ht₁.trans Ioo_subset_Icc_self
  have hy : y ∈ Icc l r := ⟨hly,ht₀.trans hyr⟩
  have hM := ((abs_nonneg _).trans (P.slope y (hc hy))).trans P.ceiling
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hx' := Ioo_subset_Icc_self hx
    refine ⟨F x,P.ext_deriv x (hin hx'),?_⟩
    rw [sq_le_sq,abs_of_nonneg P.nonneg]
    exact P.steep x (hc hx')
  · exact ⟨hy,P.lower y (hc hy),P.slope y (hc hy),fun x hx z hz => P.lip x (hc hx) z (hc hz),
      fun x hx => P.ext_deriv x (hin (Ioo_subset_Icc_self hx)),
      fun x hx => P.holder x (hc (Ioo_subset_Icc_self hx)) y (hc hy)⟩
  obtain ⟨σ,hσ,ho⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * F y = |F y| := by
    rcases le_total 0 (F y) with h|h
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_nonpos h]⟩
  refine ⟨σ,⟨hh,ht,P.cont,fun x hx => hb.trans_le (P.lower x (ht₂ hx)),
    fun x hx => P.ext_deriv x (ht₁ hx),P.smooth.mono ht₂⟩,
    P.left.trans (hc hy).1,(ht₂ (right_mem_Icc.mpr ht₀)).2.trans P.right,hσ,ho,
    fun x hx => P.lower x (ht₂ hx),fun x hx => P.upper x (ht₂ hx),
    fun x hx => (P.slope x (ht₂ hx)).trans P.ceiling,?_,?_⟩
  · intro x hx
    have hx' : |x-y| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact (sub_le_iff_le_add'.mpr hx.2).trans (mul_le_of_le_one_right hh.le ht')
    exact (P.holder x (ht₂ hx) y (hc hy)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (abs_nonneg _) hx' hβ.le) hM)
  have hw : ScanLongEnvelope.window y h (3*R) ⊆ Ioo p q := by
    intro x hx
    obtain ⟨ha,hb⟩ := abs_le.mp (ScanLongEnvelope.mem_window.mp hx).2
    exact hin ⟨by linarith only [ha,hl'],by linarith only [hb,hr',hlen]⟩
  exact ScanLongEnvelope.slope_of_derivative (F := F) (fun x hx => P.deriv x (hw hx))
    (fun x hx => (P.slope x (Ioo_subset_Icc_self (hw hx))).trans P.ceiling)

end OracleCount.Penalised.Extreme.Fast.RawSmooth
