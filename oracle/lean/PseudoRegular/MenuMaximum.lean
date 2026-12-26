module

public import PseudoRegular.MenuEnergy
public import PseudoRegular.MenuFirst
public import PseudoRegular.MenuSecond
public import PseudoRegular.MenuNormals
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk Finset
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)
variable {n m : ℕ}


/-- Shared Gaussian grid identities for the centered energy gains. -/
theorem menu_count_ibp : MenuCountIBP := by
  intro n m w q D β θ hn _ hb hθ hs hq
  let p := angleWeights w q D β θ
  let x := fun ω i => gridLin (gridMat m (w i) (q i)) ω
  let R := fun ω => gridR (p ω) (x ω)
  let B := fun ω => gridB (p ω) (x ω)
  let A := fun ω => ∑ i, p ω i*(q i:ℝ)
  let T := fun ω => ∑ i, p ω i*∑ j, p ω j*menuTrace q i j
  have hp : ∀ i, MenuBounded (fun ω => p ω i) := angle_bounded w q D β θ
  have hx : ∀ i a, MemLp (fun ω => x ω i a) 2 P := fun i a => gridLin_lp _ a
  have ir : Integrable R P := gridR_int hp hx
  have ib : Integrable B P := gridB_int hp hx
  have ia : Integrable A P := gridA_int hp _
  have it : Integrable T P := gridT_int hp _
  have ht : 0 ≤ β*cos θ := mul_nonneg hb.le (cos_nonneg_of_mem_Icc
    ⟨by linarith [hθ.1,hθ.2],hθ.2.le⟩)
  have h := grid_moment_integrals (t := β*cos θ) ir ib ia it
    (grid_first_zero hq D β θ) (grid_second_zero hs hq D β θ ht)
  have he : menuAverage P p (gridGains w q) = ∫ ω, A ω - R ω ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => grid_energy hq (p ω) ω)
  refine ⟨∫ ω, R ω ∂P,∫ ω, B ω ∂P,he.trans h.1,?_,?_,?_,h.2⟩
  · rw [he, integral_sub ia ir]
    exact (sub_sub_cancel _ _).symm
  · exact integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact integral_mono ib ir fun ω =>
      gridB_le_gridR (p ω) (fun i => (menuWeight_pos _ _ _).le) (menuWeight_sum hn _ _) (x ω)

theorem menu_ibp : MenuIBP := menuIBP_of_coordinates menu_normal_ibp menu_count_ibp

theorem menu_comparison : MenuComparison := menu_ibp.comparison

theorem menu_maximum : MenuMaximum := menu_comparison.maximum

theorem count_search : CountSearch := menu_maximum.search

/-- The sharp lower side of the logarithmic saving, from varying the count alone. -/
theorem price_saving_lower {y : ℝ} (hy : y < binRate/2) :
    ∀ᶠ t : ℝ in atTop, y < t/log t*(regularK-priceU t) :=
  count_search.lower hy

theorem largePrice_of_window_excess (hw : WindowExcess) : LargePrice :=
  largePrice_of_windows menu_maximum hw


/-- Expected maximum over the full finite menu. -/
def menuMaxE (hn : 0 < n) (X : (ℕ → ℝ) → Fin n → ℝ) :=
  ∫ g, univ.sup' (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,mem_univ _⟩)
    (X g) ∂gaussLaw

private theorem int_max {X : (ℕ → ℝ) → Fin n → ℝ}
    (hs : (univ : Finset (Fin n)).Nonempty)
    (hx : ∀ i, Continuous fun g => X g i)
    (hi : ∀ i, Integrable (fun g => X g i) gaussLaw) :
    Integrable (fun g => univ.sup' hs (X g)) gaussLaw := by
  have ht : Integrable (fun g => ∑ i, |X g i|) gaussLaw :=
    integrable_finsetSum _ fun i _ => (hi i).abs
  have hm : Continuous (fun g => univ.sup' hs (X g)) :=
    Continuous.finset_sup'_apply _ fun i _ => hx i
  refine ht.mono' hm.measurable.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  obtain ⟨i,hi',he⟩ := exists_mem_eq_sup' hs (X g)
  rw [Real.norm_eq_abs,he]
  exact single_le_sum (f := fun i => |X g i|) (fun _ _ => abs_nonneg _) hi'

/-- Finite comparison with no overlap hypothesis. The smallest count sets
the scale, and the loss is independent of the size of the common refinement. -/
theorem menu_max_bound {Q : ℕ} {w q : Fin n → ℕ} (hn : 0 < n)
    (hs : StrictMono q) (hq : ∀ i, 0 < q i ∧ q i ≤ Q ∧ 0 < w i ∧ q i*w i = m) :
    √(2*(q ⟨0,hn⟩:ℝ)/3) * menuMaxE hn (fun g i => g i) - 44*√Q ≤
      menuMaxE hn (fun g i => countGain g (w i) (q i)) := by
  let o : Fin n := ⟨0,hn⟩
  let D := 2*(q o:ℝ)/3
  have hd : 0 < D := by have := (hq o).1; unfold D; positivity
  have hsep (i j : Fin n) (h : i < j) :
      D ≤ (q i:ℝ)+q j-2*countOverlap (q i) (q j) := by
    apply le_trans _ (count_separation (hq i).1 (hs h))
    have h0 : (q o:ℝ) ≤ q i := by exact_mod_cast hs.monotone (show o ≤ i from Nat.zero_le _)
    unfold D
    linarith [show (q i:ℝ) < q j by exact_mod_cast hs h]
  have hQ : n ≤ Q := by
    have he := Fintype.card_le_of_injective (fun i => (⟨q i - 1,by
      have := hq i; omega⟩ : Fin Q)) (by
        intro i j h
        have e : q i - 1 = q j - 1 := congrArg Fin.val h
        apply hs.injective
        have := hq i
        have := hq j
        omega)
    simpa using he
  obtain ⟨β,hb,he⟩ := menu_smoothing hn hQ
  obtain ⟨F,Y,hY,hy,h0,h1,hf,hi⟩ := menu_ibp n m Q q w D hn hQ hd hs hq hsep β hb
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨o,mem_univ _⟩
  have hz := int_max (X := fun g i => g i) hu (fun _ => by fun_prop)
    (fun i => by simpa using menu_coordinate_integrable 1 i)
  have hz' := h1 _ hz (fun g => by
    obtain ⟨i,_,e⟩ := exists_mem_eq_sup' hu (fun i => g (i:ℕ))
    exact ⟨i,e.le⟩)
  have hx := int_max (X := fun g i => countGain g (w i) (q i)) hu
    (fun _ => by unfold countGain; fun_prop) (fun _ => countGain_integrable _ _)
  refine le_trans ?_ (integral_mono_ae hY hx ?_)
  · change √D * (∫ g, univ.sup' hu (fun i => g (i:ℕ)) ∂gaussLaw) - _ ≤ _
    linarith only [hz',h0,menu_interpolate hb (Nat.cast_nonneg Q) hf hi,he]
  filter_upwards [hy] with g hg
  obtain ⟨i,hg⟩ := hg
  exact hg.trans (le_sup' (fun j => countGain g (w j) (q j)) (mem_univ i))

end OracleCount.PseudoRegular
