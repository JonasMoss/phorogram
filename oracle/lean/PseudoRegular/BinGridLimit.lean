module

public import PseudoRegular.PathUnit
public import PseudoRegular.RunPrice
import PseudoRegular.Constants
import Mathlib.Tactic

/-! # Recovering the bin price by factorial grids on a fixed path -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure SharpRisk

variable {L s : ℝ} {B : Bins} {m : ℕ}

def binGrid (s L : ℝ) (m : ℕ) (w : ℝ → ℝ) :=
  opt (fun i j => pathCost 1 1 L w ((i:ℝ)/m,(j:ℝ)/m) + s) m

private theorem binGrid_eq (s L : ℝ) (m : ℕ) (w : ℝ → ℝ) :
    binGrid s L m w = opt (fun i j => runEdge
      (fun i j => pathCost 1 1 L w ((i:ℝ)/m,(j:ℝ)/m) + s) i j + 0) m := by
  simp only [add_zero,opt_edge_free,binGrid]

private theorem binGrid_sum (s L : ℝ) (w : ℝ → ℝ) (B : Bins) :
    (∑ e ∈ B, (pathCost 1 1 L w e + s)) + 0 * runs B =
      (∑ e ∈ B, pathCost 1 1 L w e) + s * thinCount false B := by
  simp [thinCount,Finset.sum_add_distrib,mul_comm]

theorem pathUnit_bin_nonneg (hs : 0 ≤ s) (hL : 0 ≤ L) (w : ℝ → ℝ) :
    0 ≤ pathUnit false s L w := by
  apply Real.iInf_nonneg
  intro D
  refine add_nonneg (Finset.sum_nonneg fun e he => ?_) (by positivity)
  have := sub_pos.mpr (D.2.proper e he).2.1
  unfold pathCost
  positivity

theorem pathUnit_bin_le_grid (hs : 0 ≤ s) (hL : 0 ≤ L) (hm : 0 < m) (w : ℝ → ℝ) :
    pathUnit false s L w ≤ binGrid s L m w := by
  obtain ⟨B,hb,h⟩ := grid_embed (fun e => pathCost 1 1 L w e+s) (s := 0) le_rfl hm
  rw [← binGrid_eq,binGrid_sum] at h
  refine le_trans ?_ h
  refine ciInf_le (f := fun D : {B // FreePartition B} =>
    (∑ e ∈ D.val, pathCost 1 1 L w e) + s * thinCount false D.val) ⟨0,?_⟩ ⟨B,hb⟩
  rintro _ ⟨D,rfl⟩
  refine add_nonneg (Finset.sum_nonneg fun e he => ?_) (by positivity)
  have := sub_pos.mpr (D.2.proper e he).2.1
  unfold pathCost
  positivity

theorem binGrid_le_one (s L : ℝ) (hm : 0 < m) (w : ℝ → ℝ) :
    binGrid s L m w ≤ pathCost 1 1 L w (0,1) + s := by
  have h := opt_le (fun i j => pathCost 1 1 L w ((i:ℝ)/m,(j:ℝ)/m) + s) hm
  simpa [binGrid,opt_zero,hm.ne'] using h

theorem binGrid_one (s L : ℝ) (w : ℝ → ℝ) :
    binGrid s L 1 w = pathCost 1 1 L w (0,1) + s := by
  obtain ⟨i,hi,he⟩ :=
    opt_eq (fun i j => pathCost 1 1 L w ((i:ℝ)/(1:ℕ),(j:ℝ)/(1:ℕ)) + s) (j := 1) one_pos
  have h : i = 0 := by omega
  simpa [binGrid,h,opt_zero] using he

private theorem bin_rational_approx {w : ℝ → ℝ} (hw : Continuous w) {v : ℝ}
    (hv : pathUnit false s L w < v) :
    ∃ P ∈ rationalBins, FreePartition P ∧
      (∑ e ∈ P, pathCost 1 1 L w e) + s * thinCount false P < v := by
  have : Nonempty {B : Bins // FreePartition B} := ⟨⟨_,unit_free⟩⟩
  unfold pathUnit at hv
  obtain ⟨⟨B,h⟩,hlt⟩ := exists_lt_of_ciInf_lt hv
  have ht : Tendsto (fun i => (∑ e ∈ B, pathCost 1 1 L w (edge B i e)) + s * thinCount false B)
      atTop (𝓝 ((∑ e ∈ B, pathCost 1 1 L w e) + s * thinCount false B)) := by
    refine Tendsto.add_const _ (tendsto_finsetSum _ fun e he => ?_)
    have hl := (shift_spec h e.1).2
    have hr := (shift_spec h e.2).2
    have hd := hr.sub hl
    have hz := sub_ne_zero.mpr (h.proper _ he).2.1.ne'
    have hW := (hw.continuousAt.tendsto.comp hr).sub (hw.continuousAt.tendsto.comp hl)
    exact (((hd.mul_const L).pow 3).const_mul (1^2:ℝ) |>.div_const 12).add
      (((hW.pow 2).const_mul 1).div hd hz)
  obtain ⟨i,⟨hi,hinj⟩,hnear⟩ := ((shifted_free h).and (ht.eventually_lt_const hlt)).exists
  refine ⟨_,shifted_mem B i,hi,?_⟩
  simp only [Finset.sum_image hinj,thinCount,Bool.false_eq_true,ite_false,
    Finset.card_image_of_injOn hinj]
  exact hnear

theorem binGrid_tendsto (hs : 0 ≤ s) (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : Continuous w) :
    Tendsto (fun n : ℕ => binGrid s L (n+1).factorial w) atTop
      (𝓝 (pathUnit false s L w)) := by
  refine tendsto_order.mpr ⟨fun v hv => Eventually.of_forall fun n =>
    hv.trans_le (pathUnit_bin_le_grid hs hL (Nat.factorial_pos _) w),fun v hv => ?_⟩
  obtain ⟨P,hP,hf,hv'⟩ := bin_rational_approx hw hv
  filter_upwards [grid_recover (fun e => pathCost 1 1 L w e + s) (s := 0) le_rfl hf hP]
    with n hn
  rw [← binGrid_eq,binGrid_sum] at hn
  exact hn.trans_lt hv'

theorem binGrid_cost (L : ℝ) (hm : 0 < m) (w : ℝ → ℝ)
    {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    pathCost 1 1 L w ((i:ℝ)/m,(j:ℝ)/m) =
      modelCost 1 1 (L/m) (extendGrid (gridNoise m w)) i j := by
  have hsum : ∑ l ∈ Finset.Ico i j, extendGrid (gridNoise m w) l =
      √m * (w ((j:ℝ)/m) - w ((i:ℝ)/m)) := by
    rw [← Finset.sum_Ico_sub (fun k : ℕ => w ((k:ℝ)/m)) hij.le,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [extendGrid,dite_eq_left ((Finset.mem_Ico.mp hl).2.trans_le hj)]
    rfl
  unfold pathCost modelCost
  dsimp only
  rw [hsum,mul_pow (√m),sq_sqrt (Nat.cast_nonneg _),← sub_div]
  have h : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  field_simp

theorem binGrid_opt (s L : ℝ) (hm : 0 < m) (w : ℝ → ℝ) :
    binGrid s L m w =
      opt (fun i j => modelCost 1 1 (L/m) (extendGrid (gridNoise m w)) i j + s) m :=
  le_antisymm
    (opt_mono fun _ _ hij hj => add_le_add (binGrid_cost L hm w hij hj).le le_rfl)
    (opt_mono fun _ _ hij hj => add_le_add (binGrid_cost L hm w hij hj).ge le_rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Ω → ℝ → ℝ}

theorem binGrid_law (hw : GridLaw P W) (s L : ℝ) (hm : 0 < m) :
    Integrable (fun ω => binGrid s L m (W ω)) P ∧
    (∫ ω, binGrid s L m (W ω) ∂P) = Budget.priceRisk s 1 1 (L/m) m := by
  let F (v : Fin m → ℝ) := opt (fun i j => modelCost 1 1 (L/m) (extendGrid v) i j + s) m
  let Z := fun ω => gridNoise m (W ω)
  let G := fun (g : ℕ → ℝ) (l : Fin m) => g l
  have hG : Measurable G := Measurable.of_eval fun _ => measurable_pi_apply _
  have hp : Measurable (extendGrid (m := m)) := by
    refine Measurable.of_eval fun i => ?_
    unfold extendGrid
    split <;> fun_prop
  have hF : Measurable F := (Budget.optP_measurable _ _ _ _ _).comp hp
  have hZ : AEMeasurable Z P := (hw m hm).aemeasurable
  have hl : gaussLaw.map G = P.map Z := (gaussLaw_fin m).trans (hw m hm).map_eq.symm
  have e (g : ℕ → ℝ) : opt (fun i j => modelCost 1 1 (L/m) g i j + s) m = F (G g) := by
    have he (i j : ℕ) (_ : i < j) (hj : j ≤ m) :
        modelCost 1 1 (L/m) g i j = modelCost 1 1 (L/m) (extendGrid (G g)) i j := by
      unfold modelCost
      rw [Finset.sum_congr rfl (g := fun l => extendGrid (G g) l) (fun l hl => by
        rw [extendGrid,dite_eq_left ((Finset.mem_Ico.mp hl).2.trans_le hj)])]
    exact le_antisymm (opt_mono fun i j hij hj => add_le_add (he i j hij hj).le le_rfl)
      (opt_mono fun i j hij hj => add_le_add (he i j hij hj).ge le_rfl)
  have hi := Budget.optP_integrable s 1 1 (L/m) m
  have e1 (ω) : binGrid s L m (W ω) = F (Z ω) := binGrid_opt s L hm _
  unfold Budget.costP at hi
  simp only [e,Budget.priceRisk,e1] at hi ⊢
  have hfi : Integrable F (gaussLaw.map G) :=
    (integrable_map_measure hF.aestronglyMeasurable hG.aemeasurable).mpr hi
  rw [hl] at hfi
  refine ⟨hfi.comp_aemeasurable hZ,?_⟩
  rw [← integral_map hZ hF.aestronglyMeasurable,← hl,integral_map hG.aemeasurable hF.aestronglyMeasurable]

theorem pathUnit_bin_integrable (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (hL : 0 ≤ L) :
    Integrable (fun ω => pathUnit false s L (W ω)) P := by
  apply (binGrid_law hw s L one_pos).1.mono'
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ => (binGrid_law hw s L (Nat.factorial_pos (n+1))).1.aestronglyMeasurable) ?_
    exact hc.mono fun _ h => binGrid_tendsto hs hL h
  exact ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (pathUnit_bin_nonneg hs hL _)]
    exact pathUnit_bin_le_grid hs hL one_pos _

theorem binRisk_factorial_tendsto (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ => Budget.priceRisk s 1 1 (L/(n+1).factorial) (n+1).factorial)
      atTop (𝓝 (∫ ω, pathUnit false s L (W ω) ∂P)) := by
  have law (n : ℕ) := binGrid_law hw s L (Nat.factorial_pos (n+1))
  simp_rw [← fun n => (law n).2]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (law n).1.aestronglyMeasurable) (binGrid_law hw s L one_pos).1 ?_ ?_
  · intro n
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg ((pathUnit_bin_nonneg hs hL _).trans
        (pathUnit_bin_le_grid hs hL (Nat.factorial_pos _) _)),binGrid_one]
      exact binGrid_le_one _ _ (Nat.factorial_pos _) _
  exact hc.mono fun _ h => binGrid_tendsto hs hL h

end OracleCount.PseudoRegular
