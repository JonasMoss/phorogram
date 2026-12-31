module
public import NearZero.Front
import Mathlib.Tactic

/-! A cut near a given point, made for a small increase of the penalty, for least squares. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real
open Penalised.Extreme.Fast (criterion penalty)
open Penalised.Extreme.Fast.Bias (phi)
open Penalised.Extreme.Fast.ShapeReplace
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {D E : Bins} {w t p q ρ : ℝ}

theorem phi_one (y : ℝ) : phi 1 y = y^2-y := by
  rw [phi,ite_eq_right one_ne_zero]
  norm_num

theorem criterion_one (p : ℝ) (X : Fin n → ℝ) (D : Bins) : criterion 1 p X D =
    ∑ e ∈ D, (n*((e.2-e.1)*(sampleHeight X e.1 e.2^2-sampleHeight X e.1 e.2)) -
      p*(sampleHeight X e.1 e.2*(1-sampleMass X e.1 e.2))) := by
  simp only [criterion,penalty,phi_one,rpow_one,Finset.mul_sum,Finset.sum_sub_distrib]

/-- The point t is at least w inside its bin. -/
def Deep (D : Bins) (t w : ℝ) : Prop := w ≤ t-(binAt D t).1 ∧ w ≤ (binAt D t).2-t

/-- Cut the bin of t at t, if both parts are wide enough. -/
def splitAt (D : Bins) (t w : ℝ) : Bins :=
  if Deep D t w then (D \ {binAt D t}) ∪ ({((binAt D t).1,t)} ∪ {(t,(binAt D t).2)}) else D

/-- A cut of the new partition within w of t. -/
def cutAt (D : Bins) (t w : ℝ) : ℝ :=
  if Deep D t w then t else if t-(binAt D t).1 < w then (binAt D t).1 else (binAt D t).2

theorem two_bins {a b : ℝ} (hw : 0 < w) (h1 : w ≤ t-a) (h2 : w ≤ b-t) :
    Feasible w a b ({(a,t)} ∪ {(t,b)}) :=
  (Feasible.singleton hw h1).append (Feasible.singleton hw h2) (by linarith) (by linarith)

theorem split_valid (hD : Valid w D) (hw : 0 < w) (ht : t ∈ Ico (0:ℝ) 1) : Valid w (splitAt D t w) := by
  obtain ⟨h1,h2⟩ := binAt_spec hD.1 ht
  unfold splitAt
  split_ifs with h
  · exact replace_valid hD (Finset.singleton_subset_iff.mpr h1)
      (Patch.singleton (hD.1.proper _ h1).2.1 trivial trivial) (two_bins hw h.1 h.2)
  · exact hD

theorem split_knot (hD : Valid w D) (hw : 0 < w) (ht : t ∈ Ico (0:ℝ) 1) :
    IsKnot (splitAt D t w) (cutAt D t w) ∧ |cutAt D t w-t| ≤ w ∧ cutAt D t w ≤ 1 := by
  have hv := split_valid hD hw ht
  obtain ⟨h1,h2⟩ := binAt_spec hD.1 ht
  have h3 := (hD.1.proper _ h1).2.2
  by_cases h : Deep D t w
  · have e : cutAt D t w = t := ite_eq_left h
    rw [e]
    refine ⟨?_,by simpa using hw.le,ht.2.le⟩
    refine (knots hv.1 (e := ((binAt D t).1,t)) ?_).2
    rw [splitAt,ite_eq_left h]; simp
  · have e : splitAt D t w = D := ite_eq_right h
    rw [e,cutAt,ite_eq_right h]
    split_ifs with h'
    · refine ⟨(knots hD.1 h1).1,?_,h2.1.trans ht.2.le⟩
      rw [abs_le]; constructor <;> linarith [h2.1]
    · refine ⟨(knots hD.1 h1).2,?_,h3⟩
      have : ¬ w ≤ (binAt D t).2-t := fun h'' => h ⟨not_lt.mp h',h''⟩
      rw [abs_le]; constructor <;> linarith [h2.2]

/-- Least squares: the split raises the raw score, and the penalty grows by little. -/
theorem split_score (hD : Valid w D) (hw : 0 < w) (ht : t ∈ Ico (0:ℝ) 1) (hp : 0 ≤ p)
    (hq0 : 0 ≤ q) (hρ0 : 0 ≤ ρ)
    (hq : ∀ l s, 0 ≤ l → w ≤ s-l → s ≤ t → sampleHeight X l s ≤ q)
    (hρ : ∀ a b, 0 ≤ a → b ≤ 1 → w ≤ t-a → w ≤ b-t → (t-a)/(b-a)*sampleHeight X t b ≤ ρ) :
    criterion 1 p X D-p*(q+ρ) ≤ criterion 1 p X (splitAt D t w) := by
  obtain ⟨h1,h2⟩ := binAt_spec hD.1 ht
  have h3 := hD.1.proper _ h1
  unfold splitAt
  split_ifs with h
  swap
  · have : 0 ≤ p*(q+ρ) := by positivity
    linarith
  set a := (binAt D t).1
  set b := (binAt D t).2
  have hpat : Piece a b {binAt D t} := Patch.singleton h3.2.1 trivial trivial
  have hch := criterion_change hD (Finset.singleton_subset_iff.mpr h1) hpat (two_bins hw h.1 h.2).1 1 p X
  change _ = criterion 1 p X ({(a,t)} ∪ {(t,b)}) - _ at hch
  have hdis : Disjoint ({(a,t)} : Bins) {(t,b)} := by
    rw [Finset.disjoint_singleton]
    intro e
    have := congrArg Prod.fst e
    simp only at this
    linarith [h.1]
  have hu : 0 < t-a := hw.trans_le h.1
  have hv : 0 < b-t := hw.trans_le h.2
  have huv : 0 < b-a := by linarith
  have c1 : criterion 1 p X ({(a,t)} ∪ {(t,b)}) =
      (n*((t-a)*(sampleHeight X a t^2-sampleHeight X a t))-p*(sampleHeight X a t*(1-sampleMass X a t))) +
      (n*((b-t)*(sampleHeight X t b^2-sampleHeight X t b))-p*(sampleHeight X t b*(1-sampleMass X t b))) := by
    rw [criterion_one,Finset.sum_union hdis,Finset.sum_singleton,Finset.sum_singleton]
  have c2 : criterion 1 p X {binAt D t} =
      n*((b-a)*(sampleHeight X a b^2-sampleHeight X a b))-p*(sampleHeight X a b*(1-sampleMass X a b)) := by
    rw [criterion_one,Finset.sum_singleton]
  rw [c1,c2] at hch
  have mass (l s : ℝ) (hls : 0 < s-l) : sampleMass X l s = (s-l)*sampleHeight X l s :=
    (mul_div_cancel₀ _ hls.ne').symm
  have hadd := sampleMass_split (X := X) (sub_pos.mp hu).le (sub_pos.mp hv).le
  rw [mass _ _ hu,mass _ _ hv,mass _ _ huv] at hadd
  have g1 := hq a t h3.1 h.1 le_rfl
  have g2 := hρ a b h3.1 h3.2.2 h.1 h.2
  have g3 := height_nn X (sub_pos.mp hu).le
  rw [mass _ _ hu,mass _ _ hv,mass _ _ huv] at hch
  set x := sampleHeight X a t
  set y := sampleHeight X t b
  set z := sampleHeight X a b
  have ez : z = ((t-a)*x+(b-t)*y)/(b-a) := by rw [hadd]; field_simp
  have sq : 0 ≤ (t-a)*x^2+(b-t)*y^2-(b-a)*z^2 := by
    have : (t-a)*x^2+(b-t)*y^2-(b-a)*z^2 = (t-a)*(b-t)/(b-a)*(x-y)^2 := by
      rw [ez]; field_simp; ring
    rw [this]; positivity
  have hz : x+y-z ≤ q+ρ := by
    have : y-z = (t-a)/(b-a)*y-(t-a)/(b-a)*x := by rw [ez]; field_simp; ring
    have h0 : 0 ≤ (t-a)/(b-a)*x := by positivity
    linarith
  have hn : 0 ≤ (n:ℝ)*((t-a)*x^2+(b-t)*y^2-(b-a)*z^2) := by positivity
  have hP : 0 ≤ p*((t-a)*x^2+(b-t)*y^2-(b-a)*z^2) := by positivity
  have hz' := mul_le_mul_of_nonneg_left hz hp
  have hl : (n:ℝ)*((t-a)*x+(b-t)*y) = n*((b-a)*z) := by rw [hadd]
  linear_combination hn+hP+hz'-hch+hl

end OracleCount.NearZero
