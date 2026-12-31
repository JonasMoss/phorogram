module

public import RegularSecond.Origins.Rule
public import RegularSecond.Aggregate.PhaseCurvature

/-! # The loss of a grid grows with its distance from the best count, for all origins at once -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Origins
open Anchored LineSpline
open Phases (domain anchor diagonal_le sum_remainders off_diagonal)

variable {q : ℕ} (o : ℕ → Fin (q+1) → ℝ) {f v f' : ℝ → ℝ} {c C η : ℝ} {k : ℕ → ℝ → ℝ → ℝ}

/-- A lower bound on the loss over the menu. An O(γ) envelope suffices
here because its coefficient in the comparison can be arbitrarily small. -/
def Curvature (o : ℕ → Fin (q+1) → ℝ) (f v : ℝ → ℝ) (F : Set (ℝ × ℝ)) : Prop :=
  ∃ L > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ B : (Fin n → ℝ) → ℝ,
    Integrable B (sampleLaw f n) ∧
    (∫ X, B X ∂sampleLaw f n) ≤ L * lineScale f v n ∧
    ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ p,
      gap (LineSpline.pr v) n m ≤
        2 * (loss f (1/m) (o m p) X - bestLoss F f X) + B X

/-- The family F contains every grid that the rule may pick, for every count. -/
def Covers (o : ℕ → Fin (q+1) → ℝ) (F : Set (ℝ × ℝ)) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ p, (1/(m:ℝ),o m p) ∈ F

open LineFormula
variable (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
  (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')
include hf hs D hv

private theorem lower_menu (a : ℕ → ℝ) :
    ∃ B > (0:ℝ), ∃ Z, Remainder f Z ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∀ m ∈ menu n,
      floorRisk (LineSpline.pr v) n + gap (LineSpline.pr v) n m / 2 ≤
        loss f (1/m) (a m) X + B * lineScale f v n + Z ⟨n,X⟩ := by
  obtain ⟨B,hb,K,hk,h⟩ := Phases.near_deviation hf D hv a
  obtain ⟨Y,hy,hY⟩ := rare D.weak.isProbability_sample (fun d => ¬ LowAt a f d.X)
    zero_le_one (low_rare_at a D)
  let Good := fun d : Draw => ∀ m, CloseTo (LineSpline.pr v) d.n m →
    risk f d.n (1/m) (a m) - loss f (1/m) (a m) d.X ≤ B * lineScale f v d.n
  obtain ⟨W,hw,hW⟩ := rare D.weak.isProbability_sample (fun d => ¬ Good d) hk.le h
  have ha := D.energy_pos
  let L := 1 + slopeEnergy (LineSpline.pr v)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨B+1,by positivity,_,(hy.add hw).scale hl,?_⟩
  filter_upwards [Phases.near_risk hf hs D hv one_pos,Phases.far_bound hf D hv a,line_pos D,menu_le,menu_pos,
    eventually_gt_atTop 0] with n hr hf' hs' hle hp hn X m hm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (hp m hm)
  have hg := gap_nonneg ha hn hm'
  have hy0 := hy.1 ⟨n,X⟩
  have hw0 := hw.1 ⟨n,X⟩
  have hZ := mul_nonneg hl (add_nonneg hy0 hw0)
  have ht := mul_pos (show 0 < B+1 by positivity) hs'
  by_cases good : LowAt a f X ∧ Good ⟨n,X⟩
  · by_cases hnear : CloseTo (LineSpline.pr v) n m
    · have hu := good.2 m hnear
      dsimp only at hu
      have hv' := (abs_le.mp (hr m hnear (a m))).1
      unfold gap at hg ⊢
      linarith only [hu,hv',hg,hZ]
    · linarith only [hf' X good.1 m hm hnear,ht,hZ]
  · have he : 1 ≤ Y ⟨n,X⟩ + W ⟨n,X⟩ := by
      rcases not_and_or.mp good with h1 | h1
      · exact (hY ⟨n,X⟩ h1).trans (le_add_of_nonneg_right hw0)
      · exact (hW ⟨n,X⟩ h1).trans (le_add_of_nonneg_left hy0)
    have top : smoothRisk (LineSpline.pr v) n m ≤ L := by
      have h1 : (1:ℝ) ≤ m := by exact_mod_cast hp _ hm
      exact add_le_add ((div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hle _ hm))
        (div_le_self ha.le (by nlinarith))
    unfold gap at hg ⊢
    linarith only [top,hg,ht,le_mul_of_one_le_right hl he,
      show 0 ≤ loss f (1/m) (a m) X from loss_nonneg _ _ _ _]

/-- Curvature for all origins and all counts of the menu. No tail condition is needed. -/
theorem curvature_for (h0 : ∀ m, o m 0 = 0) {F : Set (ℝ × ℝ)} (hF : Covers o F) : Curvature o f v F := by
  choose B hb Z hz hu using fun p : Fin (q+1) => lower_menu hf hs D hv (fun m => o m p)
  let M := ∑ p, B p
  have hp : 0 ≤ M := Finset.sum_nonneg fun p _ => (hb p).le
  let Y := fun d => ∑ p, Z p d
  have hy : Remainder f Y := sum_remainders Finset.univ Z fun i _ => hz i
  refine ⟨2*(4+M),by positivity,?_⟩
  filter_upwards [eventually_all.mpr hu,Anchored.small D hy one_pos,
    reference_loss domain hf Filter.EventuallyEq.rfl hv D one_pos,menu_pos,line_pos D]
    with n h hY hr hm hγ
  obtain ⟨j,hj,R,_,hi,hR,hr'⟩ := hr
  have := D.weak.isProbability_sample n
  let t := M * lineScale f v n
  have hc : Integrable (fun _ => t) (sampleLaw f n) := integrable_const _
  refine ⟨fun X => 2*(R X + t + Y ⟨n,X⟩), ((hi.add hc).add hY.1).const_mul 2, ?_, ?_⟩
  · erw [integral_const_mul,integral_add (hi.add hc) hY.1,integral_add hi hc,
      integral_const,probReal_univ,one_smul]
    unfold t
    linarith only [hR,hY.2]
  refine ae_of_all _ fun X m hmem p => ?_
  have hj0 : (0:ℝ) < j := Nat.cast_pos.mpr (hm _ hj)
  have h0' : bestLoss F f X ≤ lossAt f j X :=
    bestLoss_le f X (G := (1/(j:ℝ),0)) (by simpa [h0] using hF j (hm _ hj) 0)
  have h1 : B p ≤ M := Finset.single_le_sum (fun q _ => (hb q).le) (Finset.mem_univ p)
  have h2 : Z p ⟨n,X⟩ ≤ Y ⟨n,X⟩ := Finset.single_le_sum (f := fun q => Z q ⟨n,X⟩)
    (fun q _ => (hz q).1 _) (Finset.mem_univ p)
  unfold t
  linarith only [h p X m hmem,h0',hr' X,h2,mul_le_mul_of_nonneg_right h1 hγ.le]

end OracleCount.RegularSecond.Aggregate.Origins
