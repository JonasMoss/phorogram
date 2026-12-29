module
public import GridCounts.StableSlidePairMeas
public import GridCounts.StableSlidePairCost
public import GridCounts.StableSlideMove
public import GridCounts.StableSlideHit
public import GridCounts.StableSlideFreeMeas
import Mathlib.Tactic

/-! # Transporting a near tie along a whole time interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A copy records a possible pair of sites together with lower bounds at later sites. The slope label may depend on the exterior trace.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def slideReadHeight (D a h : ℝ) (v : (ℝ → ℝ) → ℤ) (p : ℝ) (w : SlideView) :=
  w.2.2 + w.1 (p-a) - h*slideDir D (v w.2.1)

def slideCopy (S : Set ℝ) (r D γ a h : ℝ) (v : (ℝ → ℝ) → ℤ) (I Q : Finset ℝ) : Set SlideView :=
  {w | (∃ p ∈ I, ∃ q ∈ I, (w.2.1,slideReadHeight D a h v p w,slideReadHeight D a h v q w) ∈
      pairSlideEvent S 0 r D γ p q (slideBand D (v w.2.1))) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, p ≤ q → pairFloor S 0 r γ w.2.1 p q (slideReadHeight D a h v p w) (slideReadHeight D a h v q w)}

def slideStart (S : Set ℝ) (r D γ b c H a z : ℝ) (v : (ℝ → ℝ) → ℤ)
    (I Q : Finset ℝ) : Set SlideView :=
  slideCopy S r D γ a 0 v I Q ∩
    {w | (z-a)*(slideDir D (v w.2.1) - slideResidual b c H w.1 w.2.1)^2 ≤ 1}

variable {S : Set ℝ} {r D γ b c H z a : ℝ} {v : (ℝ → ℝ) → ℤ} {I Q : Finset ℝ}

private theorem measurable_pair_exists (v : SlideView → ℤ) (hv : Measurable v)
    (I : Finset ℝ) (P : ℝ → ℝ → ℤ → Set SlideView)
    (hm : ∀ p q i, MeasurableSet (P p q i)) :
    MeasurableSet {w | ∃ p ∈ I, ∃ q ∈ I, w ∈ P p q (v w)} := by
  have he : {w | ∃ p ∈ I, ∃ q ∈ I, w ∈ P p q (v w)} =
      ⋃ p ∈ I, ⋃ q ∈ I, ⋃ i : ℤ, {w | v w = i} ∩ P p q i := by
    ext w
    simp
  rw [he]
  refine MeasurableSet.biUnion I.countable_toSet fun p _ =>
    MeasurableSet.biUnion I.countable_toSet fun q _ => MeasurableSet.iUnion fun i => ?_
  exact (hv (measurableSet_singleton i)).inter (hm p q i)

private theorem measurable_pair_all (Q : Finset ℝ) (P : ℝ → ℝ → Set SlideView)
    (hm : ∀ p q, MeasurableSet (P p q)) :
    MeasurableSet {w | ∀ p ∈ Q, ∀ q ∈ Q, p ≤ q → w ∈ P p q} := by
  have he : {w | ∀ p ∈ Q, ∀ q ∈ Q, p ≤ q → w ∈ P p q} =
      ⋂ p ∈ Q, ⋂ q ∈ Q, ⋂ (_ : p ≤ q), P p q := by
    ext w
    simp
  rw [he]
  exact MeasurableSet.biInter Q.countable_toSet fun p _ =>
    MeasurableSet.biInter Q.countable_toSet fun q _ => MeasurableSet.iInter fun _ => hm p q

theorem measurableSet_slideCopy (hf : (S ∩ Icc 0 r).Finite)
    (hD : 0 < D) (hv : Measurable v) (h : ℝ) :
    MeasurableSet (slideCopy S r D γ a h v I Q) := by
  have hd : Measurable (slideDir D) := measurable_of_countable _
  have hm (p q : ℝ) : Measurable (fun w : SlideView =>
      (w.2.1,slideReadHeight D a h v p w,slideReadHeight D a h v q w)) := by
    unfold slideReadHeight
    fun_prop
  rw [slideCopy, Set.ofPred_and]
  apply MeasurableSet.inter
  · exact measurable_pair_exists (fun w => v w.2.1) (hv.comp (measurable_fst.comp measurable_snd))
      I (fun p q i => (fun w : SlideView => (w.2.1,slideReadHeight D a h v p w,
        slideReadHeight D a h v q w)) ⁻¹' pairSlideEvent S 0 r D γ p q (slideBand D i))
      (fun p q i => (measurableSet_pairSlideEvent hf D γ p q hD
        (measurableSet_slideBand D i)).preimage (hm p q))
  · exact measurable_pair_all Q (fun p q => (fun w : SlideView => (w.2.1,
        slideReadHeight D a h v p w,slideReadHeight D a h v q w)) ⁻¹'
        {w | pairFloor S 0 r γ w.1 p q w.2.1 w.2.2})
      (fun p q => (measurableSet_pairFloor hf γ p q).preimage (hm p q))

theorem slideCopy_mass (hf : (S ∩ Icc 0 r).Finite) (hD : 0 < D) (hv : Measurable v)
    (hb : 0 ≤ b) (ha : b < a) (haz : a < z) (hz : z-b ≤ (c-b)/4)
    (hne : z-b ≤ 4*(a-b)) (hH : 0 ≤ H) (I Q : Finset ℝ) :
    lineLaw.real (slideView b c H a ⁻¹' slideStart S r D γ b c H a z v I Q) ≤
      2*exp 1 * lineLaw.real (slideView b c H z ⁻¹' slideCopy S r D γ a (z-a) v I Q) := by
  refine slideView_move hb ha haz hz hne hH ?_ (measurableSet_slideCopy hf hD hv _)
    (fun _ W => slideDir D (v W)) ?_
  · refine (measurableSet_slideCopy hf hD hv 0).inter (measurableSet_le ?_ measurable_const)
    have hd : Measurable (slideDir D) := measurable_of_countable _
    unfold slideResidual
    fun_prop
  rintro X W y ⟨⟨⟨p,hp,q,hq,he⟩,hF⟩,ht⟩
  have hread (q) : slideReadHeight D a (z-a) v q (X,W,y+(z-a)*slideDir D (v W)) =
      slideReadHeight D a 0 v q (X,W,y) := by simp [slideReadHeight]; ring
  exact ⟨ht,⟨p,hp,q,hq,by rw [hread,hread]; exact he⟩,
    fun x hx y hy hxy => by rw [hread,hread]; exact hF x hx y hy hxy⟩

end OracleCount.GridCone
