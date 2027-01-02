module
public import GridCounts.StableVisitExteriorDomain
public import GridCounts.StableVisitExteriorCount
import Mathlib.Tactic

/-! # Simultaneous contact bounds with predictions from outside the tested bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Condition on the exterior of one open bin at a time. The event
choosing the label and every other contact test remain visible.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {t u a A B H : ℝ} {x D : ℕ → ℝ} {j n i l : ℕ} {P : Finset ℕ}
    {W V : ℝ → ℝ} {E : Set (ℝ → ℝ)}
    {f : ℕ → (ℝ → ℝ) → ℝ → ℝ} {R : Finset ℕ}


def visitExteriorMany (hu : 0 < u) (x : ℕ → ℝ) (H : ℝ) (n : ℕ)
    (f : ℕ → (ℝ → ℝ) → ℝ → ℝ) (R : Finset ℕ) : Set (ℝ → ℝ) :=
  {W | ∀ i ∈ R, n ≤ (visitExteriorPoints hu (x (i+1)) (x (i+2)) H (f i) W).card}

theorem measurableSet_visitExteriorMany (hu : 0 < u) (x : ℕ → ℝ) (H : ℝ) (n : ℕ)
    (hf : ∀ i ∈ R, Measurable (f i)) :
    MeasurableSet (visitExteriorMany hu x H n f R) := by
  unfold visitExteriorMany
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    measurableSet_visitExteriorPoints hu _ _ _ _ (hf i hi) _

theorem visitExteriorMany.congr (hu : 0 < u) (hx : StrictMonoOn x (Set.Iic j))
    (hx₀ : x 0 = 0) (hp : P ⊆ range (j-1)) (hr : R ⊆ P) (hi : i ∈ P)
    (hnot : i ∉ R) (h : Set.EqOn W V (visitExteriorDomain x {i}))
    (hf : ∀ l ∈ R, f l W = f l V) :
    W ∈ visitExteriorMany hu x H n f R ↔ V ∈ visitExteriorMany hu x H n f R := by
  refine forall_congr' fun l => forall_congr' fun hl => ?_
  have he : visitExteriorPoints hu (x (l+1)) (x (l+2)) H (f l) W =
      visitExteriorPoints hu (x (l+1)) (x (l+2)) H (f l) V := by
    refine filter_congr fun z hz => ?_
    obtain ⟨_,hb,hc⟩ := (sampleSites_finite _ _ _ hu).mem_toFinset.mp hz
    have hs := visitExteriorDomain.other hx hx₀ (mem_range.mp (hp hi)) (mem_range.mp (hp (hr hl)))
      (show i ≠ l from fun e => hnot (e.symm ▸ hl))
    rw [hf l hl,h (hs (show z ∈ Set.Icc (x (l+1)) (x (l+2)) from ⟨by linarith,by linarith⟩))]
  rw [he]

theorem visit_exterior_product (ht : 0 < t) (hu : 0 < u)
    (hut : u*t^5 = 1) (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hn : 0 < n) (hc : 8*A*√B ≤ n*a) (hx : StrictMonoOn x (Set.Iic j)) (hx₀ : x 0 = 0)
    (hp : P ⊆ range (j-1)) (hw : ∀ i ∈ P, x (i+2) - x (i+1) ≤ B/t^2)
    (hE : MeasurableSet E)
    (he : ∀ ⦃W V⦄, Set.EqOn W V (visitExteriorDomain x P) → W ∈ E → V ∈ E)
    (hf : ∀ i ∈ P, Measurable (f i))
    (hg : ∀ ⦃W V⦄, Set.EqOn W V (visitExteriorDomain x P) → W ∈ E → ∀ i ∈ P, f i W = f i V)
    (hr : R ⊆ P) :
    lineLaw.real {p | visitOrigin p ∈ E ∧ visitOrigin p ∈ visitExteriorMany hu x (A/t^4) n f R} ≤
      lineLaw.real {p | visitOrigin p ∈ E} * a^R.card := by
  induction R using Finset.induction_on with
  | empty => simp [visitExteriorMany]
  | @insert i R hi ih =>
    obtain ⟨hip,hr⟩ := insert_subset_iff.mp hr
    have hi' := mem_range.mp (hp hip)
    have hb : 0 ≤ x (i+1) := (visitExteriorDomain.knot hx hx₀ hp (l:=i+1) (by omega)).1
    have hbc := hx (show i+1 ≤ j by omega) (show i+2 ≤ j by omega) (Nat.lt_succ_self _)
    let U := E ∩ visitExteriorMany hu x (A/t^4) n f R
    have hU : MeasurableSet U := hE.inter
      (measurableSet_visitExteriorMany hu _ _ _ (fun l hl => hf l (hr hl)))
    have hs {W V} (h : Set.EqOn W V (visitExteriorDomain x {i})) (hw : W ∈ U) : V ∈ U := by
      have h' := h.mono (visitExteriorDomain_anti (singleton_subset_iff.mpr hip))
      exact ⟨he h' hw.1,(visitExteriorMany.congr hu hx hx₀ hp hr hip hi h
        (fun l hl => hg h' hw.1 l (hr hl))).mp hw.2⟩
    have h₀ (p) := visitExteriorDomain.trace (P:={i}) hbc (mem_singleton_self i) p
    have htst := visit_exterior_count ht hu hut hA hB hb hbc (hw i hip) U hU (f i) (hf i hip) n
    have hEq : {p | outsideTrace (x (i+1)) (x (i+2)) p ∈ U} = {p | visitOrigin p ∈ U} := by
      ext p
      exact ⟨hs (h₀ p),hs (h₀ p).symm⟩
    rw [hEq] at htst
    rw [card_insert_of_notMem hi,pow_succ a,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hr) ha.le)
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    rw [mul_left_comm (n:ℝ) _ a]
    refine le_trans ?_ (htst.trans (mul_le_mul_of_nonneg_left hc measureReal_nonneg))
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Nat.cast_nonneg _)
    rintro p ⟨hep,hp'⟩
    have h₁ : visitOrigin p ∈ U := ⟨hep,fun l hl => hp' l (mem_insert_of_mem hl)⟩
    refine ⟨hs (h₀ p).symm h₁,?_⟩
    have h₂ := hg (visitExteriorDomain.trace hbc hip p).symm hep i hip
    rw [← h₂]
    exact hp' i (mem_insert_self _ _)

end OracleCount.GridCone
