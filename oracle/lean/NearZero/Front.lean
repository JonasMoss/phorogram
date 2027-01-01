module
public import NearZero.Swap
public import NearZero.Cells
public import PseudoRegular.MergeOverlap
import Mathlib.Tactic

/-! The score of the bins before a cut, when all their heights are small. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real
open Penalised.Extreme.Fast (criterion penalty)
open Penalised.Extreme.Fast.Bias (phi)
open Penalised.Extreme.Fast.ShapeReplace
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {D E : Bins} {w r a α p H : ℝ}

theorem piece_telescope {b : ℝ} (h : Piece a b E) (hab : a ≤ b) (F : ℝ → ℝ) :
    ∑ e ∈ E, (F e.2-F e.1) = F b-F a :=
  PseudoRegular.bin_telescope ⟨h.proper,h.sep,h.covers⟩ hab F

theorem piece_mass {b : ℝ} (h : Piece a b E) (hab : a ≤ b) (X : Fin n → ℝ) :
    ∑ e ∈ E, sampleMass X e.1 e.2 = sampleMass X a b := by
  rw [sampleMass_eq X hab,← piece_telescope h hab]
  exact Finset.sum_congr rfl fun e he => sampleMass_eq X (h.proper e he).2.1.le

theorem piece_length {b : ℝ} (h : Piece a b E) (hab : a ≤ b) : ∑ e ∈ E, (e.2-e.1) = b-a :=
  piece_telescope h hab fun x => x

/-- The height of a bin of positive width is nonnegative. -/
theorem height_nn {l s : ℝ} (X : Fin n → ℝ) (h : l ≤ s) : 0 ≤ sampleHeight X l s :=
  div_nonneg (mass_bounds X _ _).1 (sub_nonneg.mpr h)

theorem front_upper (hα : 1 ≤ α) (hp : 0 ≤ p) (hE : Piece 0 a E) (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hh : ∀ e ∈ E, sampleHeight X e.1 e.2 ≤ H) :
    criterion α p X E ≤ n*(a*H^(1+α))-n*(2/(α*(1+α))*sampleMass X 0 a) := by
  have hα0 : α ≠ 0 := by linarith
  have hc : 2/(α*(1+α)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hc0 : 0 ≤ 2/(α*(1+α)) := by positivity
  have hpen : 0 ≤ penalty α X E := Finset.sum_nonneg fun e he =>
    mul_nonneg (rpow_nonneg (height_nn X (hE.proper e he).2.1.le) _)
      (sub_nonneg.mpr (mass_bounds X _ _).2)
  unfold criterion
  refine (sub_le_self _ (mul_nonneg hp hpen)).trans ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [← piece_mass hE ha X,Finset.mul_sum,← sub_zero a,← piece_length hE ha,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hw := sub_pos.mpr (hE.proper e he).2.1
  have h0 := height_nn X (hE.proper e he).2.1.le
  have hm : (e.2-e.1)*sampleHeight X e.1 e.2 = sampleMass X e.1 e.2 := mul_div_cancel₀ _ hw.ne'
  have h1 := rpow_le_rpow h0 (hh e he) (by linarith : 0 ≤ 1+α)
  have h2 : 2/(α*(1+α))*sampleHeight X e.1 e.2^(1+α) ≤ H^(1+α) :=
    (mul_le_of_le_one_left (rpow_nonneg h0 _) hc).trans h1
  rw [← hm,phi,ite_eq_right hα0]
  have h3 := mul_le_mul_of_nonneg_left h2 hw.le
  calc
    _ = (e.2-e.1)*(2/(α*(1+α))*sampleHeight X e.1 e.2^(1+α)) -
        2/(α*(1+α))*((e.2-e.1)*sampleHeight X e.1 e.2) := by ring
    _ ≤ _ := by linarith

theorem one_lower (hα : 1 ≤ α) (hp : 0 ≤ p) (ha : 0 < a) (hh : sampleHeight X 0 a ≤ H) :
    -(n*(2/(α*(1+α))*sampleMass X 0 a))-p*H^α ≤ criterion α p X {(0,a)} := by
  have hα0 : α ≠ 0 := by linarith
  have h0 := height_nn X ha.le
  have hm : a*sampleHeight X 0 a = sampleMass X 0 a := by
    rw [sampleHeight,sub_zero]; exact mul_div_cancel₀ _ ha.ne'
  have h1 := rpow_le_rpow h0 hh (by linarith : 0 ≤ α)
  have h2 := mass_bounds X 0 a
  have h3 : sampleHeight X 0 a^α*(1-sampleMass X 0 a) ≤ H^α :=
    (mul_le_of_le_one_right (rpow_nonneg h0 _) (by linarith)).trans h1
  have h4 := mul_le_mul_of_nonneg_left h3 hp
  have h5 : 0 ≤ (n:ℝ)*(2/(α*(1+α))*(a*sampleHeight X 0 a^(1+α))) := by positivity
  simp only [criterion,penalty,Finset.sum_singleton,sub_zero]
  rw [← hm,phi,ite_eq_right hα0]
  calc
    _ ≤ (n:ℝ)*(2/(α*(1+α))*(a*sampleHeight X 0 a^(1+α))) -
        n*(2/(α*(1+α))*(a*sampleHeight X 0 a)) - p*(sampleHeight X 0 a^α*(1-sampleMass X 0 a)) := by
      rw [hm]; linarith
    _ = _ := by rw [← hm]; ring

/-- Merge all bins before the one that contains r. -/
def mergeFront (D : Bins) (r : ℝ) : Bins :=
  if 0 < (binAt D r).1 then swap D (binAt D r).1 {(0,(binAt D r).1)} else D

theorem first_width (hD : Valid w D) (hr : r ∈ Ico (0:ℝ) 1) (h : 0 < (binAt D r).1) :
    w ≤ (binAt D r).1 := by
  obtain ⟨h1,h2⟩ := binAt_spec hD.1 hr
  obtain ⟨e,he,h3⟩ := hD.1.covers 0 ⟨le_rfl,one_pos⟩
  have h4 := (knots hD.1 h1).1 e he (h3.1.trans_lt h)
  linarith [hD.2 e he,(hD.1.proper e he).1]

theorem mergeFront_valid (hD : Valid w D) (hw : 0 < w) (hr : r ∈ Ico (0:ℝ) 1) :
    Valid w (mergeFront D r) := by
  obtain ⟨h1,h2⟩ := binAt_spec hD.1 hr
  unfold mergeFront
  split_ifs with h
  · exact swap_valid hD (h2.1.trans hr.2.le) h.le (knots hD.1 h1).1
      (Feasible.singleton hw (by linarith [first_width hD hr h]))
  · exact hD

/-- After the merge, one bin covers half of [0,r). -/
theorem mergeFront_bin (hD : Valid w D) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ e ∈ mergeFront D r, ∃ u, 0 ≤ u ∧ e.1 ≤ u ∧ u+r/2 ≤ e.2 ∧ u+r/2 ≤ r := by
  obtain ⟨h1,h2⟩ := binAt_spec hD.1 ⟨hr.1.le,hr.2⟩
  have h0 := (hD.1.proper _ h1).1
  have hr0 := hr.1
  unfold mergeFront
  split_ifs with h
  · rcases le_total (r/2) (binAt D r).1 with h3|h3
    · exact ⟨(0,(binAt D r).1),Finset.mem_union_right _ (by simp),0,le_rfl,le_rfl,by simpa,by linarith⟩
    · refine ⟨binAt D r,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1,fun h4 => ?_⟩),r/2,
        by linarith,h3,by linarith [h2.2],by linarith⟩
      have h5 := (Finset.mem_filter.mp h4).2.2
      exact ((hD.1.proper _ h1).2.1.trans_le h5).false
  · exact ⟨_,h1,0,le_rfl,not_lt.mp h,by linarith [h2.2],by linarith⟩

/-- The merge costs little score when all heights before r are at most H. -/
theorem mergeFront_score (hα : 1 ≤ α) (hp : 0 ≤ p) (hD : Valid w D) (hw : 0 < w)
    (hr : r ∈ Ico (0:ℝ) 1) (hH : 0 ≤ H)
    (hh : ∀ l s, 0 ≤ l → w ≤ s-l → s ≤ r → sampleHeight X l s ≤ H) :
    criterion α p X D-(n*(r*H^(1+α))+p*H^α) ≤ criterion α p X (mergeFront D r) := by
  obtain ⟨h1,h2⟩ := binAt_spec hD.1 hr
  have hr0 := hr.1
  have hH1 : 0 ≤ H^(1+α) := by positivity
  have hH2 : 0 ≤ H^α := by positivity
  unfold mergeFront
  split_ifs with h
  · have h3 := first_width hD hr h
    have hk := (knots hD.1 h1).1
    have ha1 : (binAt D r).1 ≤ 1 := h2.1.trans hr.2.le
    have h4 := swap_criterion hD ha1 hk (Feasible.singleton hw (by linarith)) α p X
    have hi := inside hD le_rfl ha1 (knot_zero hD.1) hk
    have h5 := front_upper (p := p) (X := X) hα hp hi.1 h.le hH fun e he => hh _ _
      (hi.1.proper e he).1 (hi.2 e he) ((hi.1.proper e he).2.2.trans h2.1)
    have h6 := one_lower (X := X) hα hp h (hh 0 _ le_rfl (by linarith) h2.1)
    have h7 : (n:ℝ)*((binAt D r).1*H^(1+α)) ≤ n*(r*H^(1+α)) := by have := h2.1; gcongr
    linarith
  · have : 0 ≤ (n:ℝ)*(r*H^(1+α))+p*H^α := by positivity
    linarith

end OracleCount.NearZero
