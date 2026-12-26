module
public import Penalised.FastShapeEqual
public import Penalised.FastShapeUnequal
public import Penalised.FastShapeCompare
import Mathlib.Tactic

/-! Comparison with an equal grid at each of the three relevant counts.
We take the mean of actual long lengths. The equal grid covers the whole
original span, including all lengths left out of this mean. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeBlock
open Real Set ShapeCompare ShapeReplace

variable {n m : ℕ} {X : Fin n → ℝ} {D E S : Bins}
  {w h α z v l r y a L R J A H δ p q : ℝ}

structure Estimates (X : Fin n → ℝ) (α z v p q y a h w L R : ℝ) : Prop where
  long : ∀ l r, p ≤ l → r ≤ q → w ≤ r-l → h/L^6 ≤ r-l →
    |ShapeMerge.cost α z v X l r -
      a^2*L*ShapeLinear.profile ((l-y)/h) ((r-y)/h)| ≤ R
  tiny : ∀ l r, p ≤ l → r ≤ q → w ≤ r-l → r-l ≤ h/L^6 →
    ShapeMerge.cost α z v X l r ≤ z+R

theorem prove_comparisons
    (hfit : NearMax w 1 (criterion α z X) D) (hsub : E ⊆ D)
    (he : Piece l r E) (hs : S ⊆ E) (hv : 0 < v)
    (hm : 2 ≤ m) (hc : S.card = m) (hsize : (E \ S).card ≤ m)
    (hL : 0 < L) (hh : 0 < h) (hR : 0 ≤ R) (hA : a^2 ≤ A) (hu : 1/v^α ≤ H)
    (hl : p ≤ l) (hr : r ≤ q) (hJ : (r-l)/h ≤ J)
    (hδ : 0 < δ) (hspan : δ*h ≤ r-l)
    (hw : w ≤ δ*h/((m:ℝ)+1)) (hcut : h/L^6 ≤ δ*h/((m:ℝ)+1))
    (hlong : ∀ e ∈ S, δ*h ≤ e.2-e.1)
    (htiny : ∀ e ∈ E \ S, e.2-e.1 ≤ h/L^6)
    (est : Estimates X α z v p q y a h w L R) :
    ShapeCubic.Comparisons S (spacing h) m (ShapeCompare.total S h/m) a (z/L)
      (ShapeCompare.error m A J R H L) := by
  have hlr := sub_pos.mp ((mul_pos hδ hh).trans_le hspan)
  have hsz : E.card ≤ 2*m := by
    have := Finset.card_sdiff_add_card_eq_card hs
    omega
  have hgap := (ShapeUnequal.collapse he hlr hs hh hL hJ hsize htiny).2.2
  have ht : h/L^6 ≤ δ*h :=
    hcut.trans (div_le_self (mul_pos hδ hh).le (by simp))
  have h₁ (e) (h₀ : e ∈ S) := est.long e.1 e.2
    (hl.trans (he.proper _ (hs h₀)).1) ((he.proper _ (hs h₀)).2.2.trans hr)
    (hfit.valid.2 _ (hsub (hs h₀))) (ht.trans (hlong e h₀))
  have h₂ (e) (h₀ : e ∈ E \ S) := est.tiny e.1 e.2
    (hl.trans (he.proper _ (Finset.mem_sdiff.mp h₀).1).1)
    ((he.proper _ (Finset.mem_sdiff.mp h₀).1).2.2.trans hr)
    (hfit.valid.2 _ (hsub (Finset.mem_sdiff.mp h₀).1)) (htiny e h₀)
  have hcurr := ShapeUnequal.upper he hlr hs hh hL h₁ h₂
  refine triplet hm hc hh (fun e h₀ => (he.proper _ (hs h₀)).2.1) ?_
  intro j hj hj'
  have hmin := min_width hj hj' hδ hspan hh hw
  have hlen := min_width hj hj' hδ hspan hh hcut
  obtain ⟨F,hf,hcard,_,hcand⟩ := ShapeEqual.comparison hj hlr hmin
    (fun t u h₁ _ h₂ heq => est.long t u (hl.trans h₁) (h₂.trans hr)
      (hmin.trans_eq heq.symm) (hlen.trans_eq heq.symm))
  exact competition hfit hsub he hf hv hj hj' hcard hsz hL hR hA hu hgap hcurr hcand

end OracleCount.Penalised.Extreme.Fast.ShapeBlock
