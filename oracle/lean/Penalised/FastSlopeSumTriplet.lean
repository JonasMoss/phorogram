module
public import Penalised.FastSlopeSumResponse
public import Penalised.FastShapeBlock
import Mathlib.Tactic

/-! Three count comparisons on a patch of long bins for a tilted objective.
See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTriplet
open Real Filter Set Topology ShapeReplace SlopeSumMarked SlopeSumTrial
open scoped Classical

variable {n m j : ℕ} {Y : Fin n → ℝ} {H : ℝ × ℝ → ℝ} {D B F : Bins}
  {w x y a b h z v U A M α K L p R : ℝ}

/-- One unit of optimisation slack, at most 2m+1 marks and as many
frozen profile errors. The marks are charged before division by v^α. -/
def error (m : ℕ) (K M R L : ℝ) :=
  ((2*(m:ℝ)+1)*R + ((2*(m:ℝ)+1)*K+1)*M)/L

/-- Enough margin to exclude a span too short for m+1 long bins. -/
def Ready (m : ℕ) (K M R L U : ℝ) :=
  error m K M R L + U*(((m:ℝ)+1)/L^6)^3/12 < 1

theorem error_limit {ι : Type*} {u : Filter ι} {V R : ι → ℝ}
    (hL : Tendsto V u atTop) (hR : Tendsto (fun i => R i/V i) u (𝓝 0))
    (m : ℕ) (K M : ℝ) :
    Tendsto (fun i => error m K M (R i) (V i)) u (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := ((2*(m:ℝ)+1)*K+1)*M)).div_atTop hL
  simpa only [error,add_div,mul_div_assoc,mul_zero,add_zero] using
    (hR.const_mul (2*(m:ℝ)+1)).add ht

theorem ready {ι : Type*} {u : Filter ι} {V R : ι → ℝ}
    (hL : Tendsto V u atTop) (hR : Tendsto (fun i => R i/V i) u (𝓝 0))
    (m : ℕ) (K M U : ℝ) :
    ∀ᶠ i in u, Ready m K M (R i) (V i) U := by
  have ht := (tendsto_const_nhds (x := (m:ℝ)+1)).div_atTop
    ((tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp hL)
  have hlim := (error_limit hL hR m K M).add (((ht.pow 3).const_mul U).div_const 12)
  simp only [Function.comp_def,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_div,add_zero] at hlim
  exact hlim.eventually (gt_mem_nhds zero_lt_one)

private theorem mark_sum (hc : D.card = m) (hbound : ∀ e ∈ D, |H e| ≤ K) :
    |∑ e ∈ D, H e| ≤ (m:ℝ)*K := by
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hbound).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul,hc]))

/-- No bound on marks outside the two competing patches is needed. -/
theorem replacement (ht : Trial w x y 1 (marked α p Y H) B) (hd : D ⊆ B)
    (hD : Piece a b D) (hl : x ≤ a) (hr : b ≤ y) (hab : a < b) (hc : D.card = m)
    (hv : 0 < v) (hM : 1/v^α ≤ M) (hK : 0 ≤ K) (hj' : j ≤ m+1)
    (hF : Feasible w a b F) (hcard : F.card = j)
    (hDmark : ∀ e ∈ D, |H e| ≤ K) (hFmark : ∀ e ∈ F, |H e| ≤ K) :
    (∑ e ∈ F, ShapeMerge.cost α p v Y e.1 e.2) + (m:ℝ)*p ≤
    (∑ e ∈ D, ShapeMerge.cost α p v Y e.1 e.2) + (j:ℝ)*p + ((2*(m:ℝ)+1)*K+1)*M := by
  have hi := ht.patch hd hD hF hl hr
  simp only [marked,Finset.sum_add_distrib,← criterion_sum] at hi
  have hjm : (j:ℝ) ≤ m+1 := by exact_mod_cast hj'
  have hu : criterion α p Y F ≤ criterion α p Y D + ((2*(m:ℝ)+1)*K+1) := by
    linarith only [hi,(abs_le.mp (mark_sum hc hDmark)).2,(abs_le.mp (mark_sum hcard hFmark)).1,
      mul_le_mul_of_nonneg_right hjm hK]
  have ht' := div_le_div_of_nonneg_right hu (rpow_pos_of_pos hv α).le
  rw [add_div,ShapePatch.criterion_eq hF.1 hab,ShapePatch.criterion_eq hD hab,hc,hcard] at ht'
  have hm := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (2*(m:ℝ)+1)*K+1)
  simp only [div_eq_mul_inv] at ht' hm
  linarith only [ht',hm]

private theorem span_eq (hD : Piece a b D) (hab : a < b) (h : ℝ) :
    ShapeCompare.total D h = (b-a)/h := by
  unfold ShapeCompare.total ShapeCompare.spacing
  rw [← Finset.sum_div,ShapePatch.sum_length hD hab]

/-- Compare the fitted long bins to any long equal grid up to count m+1. -/
theorem competition (ht : Trial w x y 1 (marked α p Y H) B) (hd : D ⊆ B)
    (hD : Piece a b D) (hl : x ≤ a) (hr : b ≤ y) (hab : a < b) (hc : D.card = m)
    (hL : 0 < L) (hw : w ≤ h/L^6) (hv : 0 < v) (hM : 1/v^α ≤ M)
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hbin : ∀ e ∈ D, h/L^6 < e.2-e.1)
    (hmark : ∀ e : ℝ × ℝ, a ≤ e.1 → e.2 ≤ b → h/L^6 < e.2-e.1 → |H e| ≤ K)
    (hest : ∀ l r, a ≤ l → r ≤ b → w ≤ r-l → h/L^6 ≤ r-l →
      |ShapeMerge.cost α p v Y l r - A^2*L*ShapeLinear.profile ((l-z)/h) ((r-z)/h)| ≤ R)
    (hj : 1 ≤ j) (hj' : j ≤ m+1) (hmin : h/L^6 < (b-a)/(j:ℝ)) :
    ShapeCubic.cost D (ShapeCompare.spacing h) A (p/L) ≤
      ShapeCubic.equal A (p/L) (ShapeCompare.total D h) j + error m K M R L := by
  obtain ⟨F,hF,hcard,hwidth,hlo⟩ := ShapeEqual.comparison hj hab (hw.trans hmin.le)
    (fun l r h₁ _ h₂ he => hest l r h₁ h₂ ((hw.trans hmin.le).trans_eq he.symm)
      (hmin.le.trans_eq he.symm))
  have hu := (abs_le.mp (ShapeEqual.sum_error (F := D) fun e he =>
    hest _ _ (hD.proper _ he).1 (hD.proper _ he).2.2 (hw.trans (hbin e he).le) (hbin e he).le)).2
  rw [ShapeEqual.sum_profile hD hab,hc] at hu
  have hrep := replacement ht hd hD hl hr hab hc hv hM hK hj' hF hcard
    (fun e he => hmark e (hD.proper _ he).1 (hD.proper _ he).2.2 (hbin e he))
    (fun e he => hmark e (hF.1.proper _ he).1 (hF.1.proper _ he).2.2
      (hmin.trans_eq (hwidth _ he).symm))
  have hjm : (j:ℝ) ≤ m+1 := by exact_mod_cast hj'
  rw [span_eq hD hab]
  unfold ShapeCubic.cost ShapeCubic.equal error ShapeCompare.spacing
  rw [hc]
  apply le_of_mul_le_mul_right _ hL
  simp only [add_mul,mul_assoc _ (p/L) L,div_mul_cancel₀ _ hL.ne']
  rw [mul_sub (A^2*L),show A^2*L*(((b-a)/h)^3/(12*(j:ℝ)^2)) =
    A^2*((b-a)/h)^3/(12*(j:ℝ)^2)*L by ring] at hlo
  linarith only [hlo,hu,hrep,mul_le_mul_of_nonneg_right hjm hR]

/-- If the fitted patch could not accommodate an extra long bin, collapsing
it to one bin would save at least one unit of price, more than the entire
possible increase in cubic cost and the comparison error together. -/
theorem span_long (hD : Piece a b D) (hab : a < b) (hm : 2 ≤ m) (hc : D.card = m)
    (hh : 0 < h) (hL : 0 < L) (hp : L ≤ p) (hA : A^2 ≤ U) (hready : Ready m K M R L U)
    (hone : ShapeCubic.cost D (ShapeCompare.spacing h) A (p/L) ≤
      ShapeCubic.equal A (p/L) (ShapeCompare.total D h) 1 + error m K M R L) :
    ((m:ℝ)+1)*(h/L^6) < b-a := by
  by_contra! hsmall
  have hspan : (b-a)/h ≤ ((m:ℝ)+1)/L^6 := by
    rw [div_le_iff₀ hh]
    simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hsmall
  have hcube := mul_le_mul hA (pow_le_pow_left₀ (div_pos (sub_pos.mpr hab) hh).le hspan 3)
    (pow_nonneg (div_pos (sub_pos.mpr hab) hh).le 3) ((sq_nonneg A).trans hA)
  have hsum : 0 ≤ ∑ e ∈ D, ShapeCompare.spacing h e ^ 3 :=
    Finset.sum_nonneg fun e he => pow_nonneg
      (div_nonneg (sub_nonneg.mpr (hD.proper e he).2.1.le) hh.le) 3
  have hprice : 1 ≤ p/L := (one_le_div hL).mpr hp
  have hcard := mul_le_mul_of_nonneg_right (by exact_mod_cast hm : 2 ≤ (m:ℝ))
    (zero_le_one.trans hprice)
  rw [ShapeCubic.cost,ShapeCubic.equal,span_eq hD hab,hc,one_mul,one_pow,mul_one] at hone
  unfold Ready at hready
  linarith only [hprice,hcard,hone,hcube,hready,mul_nonneg (sq_nonneg A) hsum]

/-- The one-bin test ensures that the three target counts are all feasible.
Only the long bins of this patch enter the mark and profile bounds. -/
theorem compare (ht : Trial w x y 1 (marked α p Y H) B) (hd : D ⊆ B)
    (hD : Piece a b D) (hl : x ≤ a) (hr : b ≤ y) (hab : a < b)
    (hm : 2 ≤ m) (hc : D.card = m) (hh : 0 < h) (hL : 0 < L)
    (hw : w ≤ h/L^6) (hp : L ≤ p) (hv : 0 < v) (hM : 1/v^α ≤ M)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : A^2 ≤ U) (hready : Ready m K M R L U)
    (hbin : ∀ e ∈ D, h/L^6 < e.2-e.1)
    (hmark : ∀ e : ℝ × ℝ, a ≤ e.1 → e.2 ≤ b → h/L^6 < e.2-e.1 → |H e| ≤ K)
    (hest : ∀ l r, a ≤ l → r ≤ b → w ≤ r-l → h/L^6 ≤ r-l →
      |ShapeMerge.cost α p v Y l r - A^2*L*ShapeLinear.profile ((l-z)/h) ((r-z)/h)| ≤ R) :
    ShapeCubic.Comparisons D (ShapeCompare.spacing h) m (ShapeCompare.total D h/m)
      A (p/L) (error m K M R L) := by
  have test := fun {j} => competition (j := j) ht hd hD hl hr hab hc hL hw hv hM hK hR
    hbin hmark hest
  obtain ⟨e,he,_⟩ := hD.covers a ⟨le_rfl,hab⟩
  have hspan := (hbin e he).trans_le (sub_le_sub (hD.proper _ he).2.2 (hD.proper _ he).1)
  have hone := test (j := 1) le_rfl (by omega) (by simpa only [Nat.cast_one,div_one] using hspan)
  rw [Nat.cast_one] at hone
  have hlong := span_long hD hab hm hc hh hL hp hA hready hone
  refine ShapeCompare.triplet hm hc hh (fun e he => (hD.proper e he).2.1) ?_
  intro j hj hj'
  apply test hj hj'
  rw [lt_div_iff₀ (by exact_mod_cast hj : 0 < (j:ℝ)),mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj')
    (by positivity : 0 ≤ h/L^6)) hlong

end OracleCount.Penalised.Extreme.Fast.SlopeSumTriplet
