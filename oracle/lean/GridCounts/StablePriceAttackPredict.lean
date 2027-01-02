module
public import GridCounts.StableSlidePredict
public import GridCounts.StableRampLimit
public import GridCounts.StableSlideLabels
import Mathlib.Tactic

/-! # Predicting from the exterior fit on an interior secant

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Delete the slide cell and read a secant of one exterior optimum farther
along the outgoing bin. Any near optimum avoiding the deleted cell
certifies that this exterior optimum is also near on the full lattice.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc Ioo)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def secantCode (D d : ℝ) (n : ℕ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ⌊8 * (rampLin W (n*d) ((n+1:ℝ)*d) x j / d) / D⌋

variable {S : Set ℝ} {r D d b c γ : ℝ} {n : ℕ}

/-- No uniqueness hypothesis is required, even on the restricted lattice. -/
theorem measurable_secant_code (hs : (S ∩ Icc 0 r).Finite) (D d : ℝ) (n : ℕ) :
    ∃ v : (ℝ → ℝ) → ℤ, Measurable v ∧ ∀ W : ℝ → ℝ,
      0 ∈ S → r ∈ S → 0 < r →
      ∃ x j, Route S 0 r x j ∧ BestPath S (fee W id 0) x j ∧ secantCode D d n W x j = v W := by
  by_cases hf : 0 ∈ S ∧ r ∈ S ∧ 0 < r
  case neg =>
    exact ⟨fun _ => 0,measurable_const,fun _ h₀ hr h => (hf ⟨h₀,hr,h⟩).elim⟩
  let P (W : ℝ → ℝ) (i : ℕ) := ∃ x j, Route S 0 r x j ∧ BestPath S (fee W id 0) x j ∧
    secantCode D d n W x j = Equiv.intEquivNat.symm i
  have he (W) : ∃ i, P W i := by
    obtain ⟨x,j,h₀,hr,hb⟩ := finite_best_path (fee W id 0) hf.1 hf.2.1 hf.2.2 hs
    exact ⟨Equiv.intEquivNat (secantCode D d n W x j),x,j,hb.route h₀ hr,hb,by simp⟩
  have hm (i) : MeasurableSet {W | P W i} := by
    refine measurableSet_optimal_route (W:=id) hs (fun a _ => measurable_pi_apply a)
      (fun W x j => secantCode D d n W x j = Equiv.intEquivNat.symm i) ?_ ?_
    · intro x j _
      apply Measurable.eq_const _ _ |>.setOf
      unfold secantCode
      apply Measurable.floor
      have h : Measurable (fun W => rampLin W (n*d) ((n+1:ℝ)*d) x j) :=
        Finset.measurable_sum _ fun _ _ => by unfold edgeSlope; fun_prop
      fun_prop
    intro x y j _ _ hxy W h
    have hl : rampLin W (n*d) ((n+1:ℝ)*d) x j = rampLin W (n*d) ((n+1:ℝ)*d) y j := by
      refine sum_congr rfl fun k hk => ?_
      rw [hxy k (mem_range.mp hk).le,hxy _ (mem_range.mp hk)]
    simpa only [secantCode,hl] using h
  exact ⟨fun W => Equiv.intEquivNat.symm (Nat.find (he W)),
    (measurable_of_countable Equiv.intEquivNat.symm).comp (measurable_find he hm),
    fun W _ _ _ => Nat.find_spec (he W)⟩

theorem exterior_secant_predict (hs : (S ∩ Icc 0 r).Finite) (D d b c : ℝ) (n : ℕ) :
    ∃ v : (ℝ → ℝ) → ℤ, Measurable v ∧
      ∀ {γ : ℝ} {w : Path × Path} {y : ℕ → ℝ} {m : ℕ},
        0 < r → b < c → turnNear S 0 r γ (linePath w) y m →
        (∀ i ≤ m, y i ∉ Ioo b c) →
        ∃ x j, turnNear S 0 r γ (linePath w) x j ∧
          secantCode D d n (linePath w) x j = v (outsideTrace b c w) := by
  let T := S \ Ioo b c
  obtain ⟨v,hv,h⟩ := measurable_secant_code (S:=T)
    (hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)) D d n
  refine ⟨v,hv,?_⟩
  intro γ w y m hr hbc hy ha
  have hy' : Route T 0 r y m :=
    ⟨hy.1.left,hy.1.right,fun i hi => ⟨hy.1.mem i hi,ha i hi⟩,hy.1.inc⟩
  have he (a) (h : a ∈ T ∩ Icc 0 r) : outsideTrace b c w a = linePath w a - linePath w 0 := by
    rcases le_or_gt a b with h'|h'
    · exact outsideTrace_of_le h.2.1 h' c w
    exact outsideTrace_of_ge hbc (le_of_not_gt fun hh => h.1.2 ⟨h',hh⟩) w
  obtain ⟨x,j,hx,hb,hv'⟩ := h (outsideTrace b c w)
    (hy'.left ▸ hy'.mem _ (Nat.zero_le _)) (hy'.right ▸ hy'.mem _ le_rfl) hr
  have hb' := hx.best_height_shift (W' := linePath w) (c := linePath w 0)
    (fun a h => by rw [he a h,sub_add_cancel]) hb
  have hx' : Route S 0 r x j := ⟨hx.left,hx.right,fun i hi => (hx.mem i hi).1,hx.inc⟩
  refine ⟨x,j,⟨hx',(hb'.best y m (hy'.left.trans hx.left.symm)
    (hy'.right.trans hx.right.symm) hy'.mem hy'.inc).trans hy.2⟩,?_⟩
  have hlin : rampLin (outsideTrace b c w) (n*d) ((n+1:ℝ)*d) x j =
      rampLin (linePath w) (n*d) ((n+1:ℝ)*d) x j := by
    refine sum_congr rfl fun i hi => ?_
    have hij := mem_range.mp hi
    rw [edgeSlope,he _ (hx.site hij),he _ (hx.site hij.le),sub_sub_sub_cancel_right]
    rfl
  simpa only [secantCode,hlin] using hv'

end OracleCount.GridCone
