module
public import Penalised.FastShapePatch
public import Penalised.FastShapeLinear
import Mathlib.Tactic

/-! Equal-width comparison patches. The sum of the linear profiles on
a patch is a boundary term minus the sum of cubed widths divided by 12.
For j equal bins the latter sum is the cubed span divided by j². -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeEqual
open ShapeReplace

variable {n j : ℕ} {X : Fin n → ℝ} {F : Bins} {w l r α z v a L h y R : ℝ}

/-- Append the last cell, keeping the common width fixed throughout
the induction. The zero-cell patch has empty span. -/
theorem grid (l : ℝ) {d : ℝ} (hd : 0 < d) (j : ℕ) :
    ∃ F : Bins, Piece l (l+j*d) F ∧ F.card = j ∧ ∀ e ∈ F, e.2-e.1 = d := by
  induction j with
  | zero =>
    refine ⟨∅,?_,rfl,by simp⟩
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨by simp,by simp,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨F,hF,hc,he⟩ := ih
    let t := l+j*d
    have hlt : l ≤ t := le_add_of_nonneg_right (by positivity)
    have htd : t < t+d := lt_add_of_pos_right _ hd
    have hg : Piece t (t+d) {(t,t+d)} := Patch.singleton htd trivial trivial
    rw [show l+((j+1:ℕ):ℝ)*d = t+d by unfold t; push_cast; ring]
    refine ⟨F ∪ {(t,t+d)},hF.append hg hlt htd.le,?_,?_⟩
    · rw [Finset.card_union_of_disjoint (hF.disjoint hg),hc,Finset.card_singleton]
    intro e hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact he e hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact add_sub_cancel_left t d

theorem exists_equal (hj : 1 ≤ j) (hlr : l < r) (hw : w ≤ (r-l)/j) :
    ∃ F : Bins, Feasible w l r F ∧ F.card = j ∧ ∀ e ∈ F, e.2-e.1 = (r-l)/j := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  obtain ⟨F,hF,hc,he⟩ := grid l (div_pos (sub_pos.mpr hlr) hj') j
  rw [mul_div_cancel₀ _ hj'.ne',add_sub_cancel] at hF
  exact ⟨F,⟨hF,fun e hx => hw.trans_eq (he e hx).symm⟩,hc,he⟩

/-- The profile formula before imposing equal widths. -/
theorem sum_profile (hF : Piece l r F) (hlr : l < r) (y h : ℝ) :
    ∑ e ∈ F, ShapeLinear.profile ((e.1-y)/h) ((e.2-y)/h) =
      ((r-y)/h)^3/3-((l-y)/h)^3/3 - (∑ e ∈ F, ((e.2-e.1)/h)^3)/12 := by
  have hc := ShapePatch.sum_sub hF hlr (fun t => ((t-y)/h)^3/3)
  rw [← hc,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ShapeLinear.profile,← sub_div,sub_sub_sub_cancel_right]
  ring

theorem sum_equal (hj : 1 ≤ j) (hlr : l < r) (hF : Piece l r F) (hc : F.card = j)
    (he : ∀ e ∈ F, e.2-e.1 = (r-l)/j) (y h : ℝ) :
    ∑ e ∈ F, ShapeLinear.profile ((e.1-y)/h) ((e.2-y)/h) =
      ((r-y)/h)^3/3-((l-y)/h)^3/3 - ((r-l)/h)^3/(12*(j:ℝ)^2) := by
  rw [sum_profile hF hlr]
  congr 1
  have hi : (∑ e ∈ F, ((e.2-e.1)/h)^3) = ∑ _e ∈ F, (((r-l)/h)/j)^3 := by
    refine Finset.sum_congr rfl fun e hx => ?_
    rw [he e hx,div_right_comm]
  rw [hi,Finset.sum_const,nsmul_eq_mul,hc,div_pow]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  field_simp

/-- Aggregate the error on an arbitrary patch. This holds for a
data-dependent choice of cells whenever the input bound holds there. -/
theorem sum_error (ha : ∀ e ∈ F,
    |ShapeMerge.cost α z v X e.1 e.2 -
      a^2*L*ShapeLinear.profile ((e.1-y)/h) ((e.2-y)/h)| ≤ R) :
    |(∑ e ∈ F, ShapeMerge.cost α z v X e.1 e.2) -
      a^2*L*(∑ e ∈ F, ShapeLinear.profile ((e.1-y)/h) ((e.2-y)/h))| ≤ (F.card:ℝ)*R := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ha).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]))

theorem sum_lower (hj : 1 ≤ j) (hlr : l < r) (hF : Piece l r F) (hc : F.card = j)
    (he : ∀ e ∈ F, e.2-e.1 = (r-l)/j)
    (ha : ∀ e ∈ F, |ShapeMerge.cost α z v X e.1 e.2 -
      a^2*L*ShapeLinear.profile ((e.1-y)/h) ((e.2-y)/h)| ≤ R) :
    a^2*L*(((r-y)/h)^3/3-((l-y)/h)^3/3-((r-l)/h)^3/(12*(j:ℝ)^2)) - (j:ℝ)*R ≤
      ∑ e ∈ F, ShapeMerge.cost α z v X e.1 e.2 := by
  have hb := (abs_le.mp (sum_error ha)).1
  rw [sum_equal hj hlr hF hc he,hc] at hb
  linarith only [hb]

/-- A competitor with the sharp deterministic profile. It suffices to
control intervals of the one proposed width inside the patch. -/
theorem comparison (hj : 1 ≤ j) (hlr : l < r) (hw : w ≤ (r-l)/j)
    (ha : ∀ t u, l ≤ t → t < u → u ≤ r → u-t = (r-l)/j →
      |ShapeMerge.cost α z v X t u -
        a^2*L*ShapeLinear.profile ((t-y)/h) ((u-y)/h)| ≤ R) :
    ∃ F : Bins, Feasible w l r F ∧ F.card = j ∧ (∀ e ∈ F, e.2-e.1 = (r-l)/j) ∧
      a^2*L*(((r-y)/h)^3/3-((l-y)/h)^3/3-((r-l)/h)^3/(12*(j:ℝ)^2)) - (j:ℝ)*R ≤
        ∑ e ∈ F, ShapeMerge.cost α z v X e.1 e.2 := by
  obtain ⟨F,hF,hc,he⟩ := exists_equal hj hlr hw
  refine ⟨F,hF,hc,he,sum_lower hj hlr hF.1 hc he ?_⟩
  intro e hx
  obtain ⟨ht,htu,hu⟩ := hF.1.proper _ hx
  exact ha _ _ ht htu hu (he e hx)

/-- Penalised comparison with the fitted patch. The tolerance is paid
once regardless of the number of bins. -/
theorem fitted {D E : Bins} {δ : ℝ}
    (hfit : NearMax w δ (criterion α z X) D) (hsub : E ⊆ D) (hE : Piece l r E)
    (hv : 0 < v) (hj : 1 ≤ j) (hlr : l < r) (hw : w ≤ (r-l)/j)
    (ha : ∀ t u, l ≤ t → t < u → u ≤ r → u-t = (r-l)/j →
      |ShapeMerge.cost α z v X t u -
        a^2*L*ShapeLinear.profile ((t-y)/h) ((u-y)/h)| ≤ R) :
    a^2*L*(((r-y)/h)^3/3-((l-y)/h)^3/3-((r-l)/h)^3/(12*(j:ℝ)^2)) -
      (j:ℝ)*R + (E.card:ℝ)*z ≤
      (∑ e ∈ E, ShapeMerge.cost α z v X e.1 e.2) + (j:ℝ)*z + δ/v^α := by
  obtain ⟨F,hF,hc,_,hb⟩ := comparison hj hlr hw ha
  have hp := ShapePatch.replacement hfit hsub hE hF hv
  rw [hc] at hp
  exact (add_le_add_left hb _).trans hp

end OracleCount.Penalised.Extreme.Fast.ShapeEqual
