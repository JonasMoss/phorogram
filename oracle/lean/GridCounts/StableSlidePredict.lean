module
public import GridCounts.StableSlideBridge
public import GridCounts.StableBlockMeas
public import GridCounts.StableCrossAlgebra
import Mathlib.Tactic

/-! # Predicting the crossing slope from the exterior trace

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Optimize after deleting the sites strictly between b and c. If the full
optimum already skips these sites, the exterior optima also minimize the
full cost. Under uniqueness they all give the same crossing edge.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slideLabel (S : Set ℝ) (r D b c : ℝ) (W : ℝ → ℝ) (n : ℤ) : Prop :=
  ∃ x j, Route (S \ Ioo b c) 0 r x j ∧ BestPath (S \ Ioo b c) (fee W id 0) x j ∧
    ∃ i, i < j ∧ x i ≤ b ∧ c ≤ x (i+1) ∧ ⌊8*edgeSlope W (x i) (x (i+1))/D⌋ = n

/-- Read the unique slope label when there is one, using zero by default. -/
def slidePredict (S : Set ℝ) (r D b c : ℝ) (W : ℝ → ℝ) : ℤ :=
  if h : ∃! n, slideLabel S r D b c W n then h.exists.choose else 0

variable {S : Set ℝ} {r D b c : ℝ}

private theorem measurable_slideLabel (hf : (S ∩ Icc 0 r).Finite) (n : ℤ) :
    Measurable (fun W => slideLabel S r D b c W n) := by
  let Q (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :=
    ∃ i, i < j ∧ x i ≤ b ∧ c ≤ x (i+1) ∧ ⌊8*edgeSlope W (x i) (x (i+1))/D⌋ = n
  have hf' : ((S \ Ioo b c) ∩ Icc 0 r).Finite := hf.subset (inter_subset_inter_left _ sdiff_subset)
  apply measurableSet_setOfPred.mp
  refine measurableSet_optimal_route (W := id) hf' (fun a _ => measurable_pi_apply a) Q ?_ ?_
  · intro x j _
    unfold Q
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    apply measurableSet_setOfPred.mpr
    refine Measurable.and measurable_const (Measurable.and measurable_const
      (Measurable.and measurable_const (Measurable.eq_const (Measurable.floor ?_) _)))
    unfold edgeSlope
    fun_prop
  rintro x y j _ _ he W ⟨i,hi,hl,hr,hn⟩
  refine ⟨i,hi,?_⟩
  rw [← he i hi.le,← he (i+1) hi]
  exact ⟨hl,hr,hn⟩

theorem measurable_slidePredict (hf : (S ∩ Icc 0 r).Finite) :
    Measurable (slidePredict S r D b c) := by
  let P := slideLabel S r D b c
  have hm (n : ℤ) : Measurable (fun W => P W n) := measurable_slideLabel hf n
  have he : Measurable (fun W => ∃! n, P W n) := by
    refine Measurable.exists (p := fun n W => P W n ∧ ∀ m, P W m → m = n) fun n =>
      (hm n).and ?_
    exact Measurable.forall (p := fun m W => P W m → m = n) fun m =>
      (hm m).imp measurable_const
  refine measurable_to_countable' fun n => ?_
  have h₀ : Measurable (fun _ : ℝ → ℝ => (0:ℤ) = n) := measurable_const
  refine ((he.and (hm n)).or (he.not.and h₀)).setOf.congr ?_
  ext W
  change ((∃! m, P W m) ∧ P W n ∨ ¬(∃! m, P W m) ∧ 0 = n) ↔
    (if h : ∃! m, P W m then h.exists.choose else 0) = n
  split
  · next h =>
      simp only [h,true_and,not_true_eq_false,false_and,or_false]
      exact ⟨fun hn => h.unique h.exists.choose_spec hn,fun hn => hn ▸ h.exists.choose_spec⟩
  · next h => simp [h]

theorem slidePredict_eq {x : ℕ → ℝ} {j i : ℕ} {w : Path × Path}
    (_hf : (S ∩ Icc 0 r).Finite) (hu : uniqueFirst S (fee (linePath w) id 0))
    (hx : Route S 0 r x j) (hb : BestPath S (fee (linePath w) id 0) x j)
    (hbc : b < c) (hi : i < j) (hl : x i ≤ b) (hr : c ≤ x (i+1)) :
    slidePredict S r D b c (outsideTrace b c w) =
      ⌊8*edgeSlope (linePath w) (x i) (x (i+1))/D⌋ := by
  let T := S \ Ioo b c
  have he (v) (hv : v ∈ T ∩ Icc 0 r) :
      outsideTrace b c w v = linePath w v - linePath w 0 := by
    rcases le_or_gt v b with h|h
    · exact outsideTrace_of_le hv.2.1 h c w
    exact outsideTrace_of_ge hbc (le_of_not_gt fun h' => hv.1.2 ⟨h,h'⟩) w
  have hx' : Route T 0 r x j := by
    refine ⟨hx.left,hx.right,?_,hx.inc⟩
    intro k hk
    refine ⟨hx.mem k hk,?_⟩
    rintro ⟨h₁,h₂⟩
    rcases le_or_gt k i with h|h
    · exact h₁.not_ge ((hx.mono.monotoneOn hk hi.le h).trans hl)
    exact h₂.not_ge (hr.trans (hx.mono.monotoneOn hi hk h))
  have hb' : BestPath T (fee (outsideTrace b c w) id 0) x j := by
    apply hx'.best_height_shift (W := linePath w) (c := -linePath w 0)
      (fun v hv => (he v hv).trans (sub_eq_add_neg _ _))
    refine ⟨hx'.mem,hx'.inc,?_⟩
    exact fun y m h₀ h₁ hm hinc => hb.best y m h₀ h₁ (fun k hk => (hm k hk).1) hinc
  let n := ⌊8*edgeSlope (linePath w) (x i) (x (i+1))/D⌋
  have hs : ⌊8*edgeSlope (outsideTrace b c w) (x i) (x (i+1))/D⌋ = n := by
    unfold n edgeSlope
    rw [he _ (hx'.site hi.le),he _ (hx'.site hi),sub_sub_sub_cancel_right]
  have hn : slideLabel S r D b c (outsideTrace b c w) n := ⟨x,j,hx',hb',i,hi,hl,hr,hs⟩
  have h : ∃! m, slideLabel S r D b c (outsideTrace b c w) m := by
    refine ⟨n,hn,?_⟩
    rintro m ⟨y,p,hy,hby,k,hk,hl',hr',hm⟩
    have hy' : Route S 0 r y p := ⟨hy.left,hy.right,fun l h => (hy.mem l h).1,hy.inc⟩
    have hby' := hy.best_height_shift (W' := linePath w) (c := linePath w 0)
      (fun v hv => by rw [he v hv,sub_add_cancel]) hby
    have hby'' : BestPath S (fee (linePath w) id 0) y p := by
      refine ⟨hy'.mem,hy'.inc,?_⟩
      intro z l h₀ h₁ hz hinc
      exact (hby'.best x j (hx.left.trans hy.left.symm) (hx.right.trans hy.right.symm)
        hx'.mem hx.inc).trans (hb.best z l (h₀.trans (hy.left.trans hx.left.symm))
          (h₁.trans (hy.right.trans hx.right.symm)) hz hinc)
    obtain ⟨rfl,hxy⟩ := hu.route_eq hx hy' hb hby''
    rw [← hxy k hk.le,← hxy (k+1) hk] at hm
    rw [← hxy k hk.le] at hl'
    rw [← hxy (k+1) hk] at hr'
    obtain rfl : k = i := by
      rcases lt_trichotomy k i with h'|h'|h'
      · exact (hbc.not_ge (hr'.trans ((hx.mono.monotoneOn hk hi.le h').trans hl))).elim
      · exact h'
      exact (hbc.not_ge (hr.trans ((hx.mono.monotoneOn hi hk.le h').trans hl'))).elim
    exact hm.symm.trans hs
  rw [slidePredict,dite_eq_left h]
  exact h.unique h.exists.choose_spec hn

end OracleCount.GridCone
