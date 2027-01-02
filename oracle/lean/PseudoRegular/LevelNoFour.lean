module

public import PseudoRegular.ThinLevel
public import PseudoRegular.BrownianFour
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {N : ℝ}

private def fourLevel (q : ℝ) : Set (ℝ × Path) :=
  {p | ∃ u : Fin 4 → I,
    q ≤ (u 1).val - (u 0).val ∧
    (u 2).val = 2*(u 1).val - (u 0).val ∧
    (u 3).val = 3*(u 1).val - 2*(u 0).val ∧
    ∀ i, p.1 + p.2 (u i) = 0}

private theorem fourLevel_closed (q : ℝ) : IsClosed (fourLevel q) := by
  let A := {p : (ℝ × Path) × (Fin 4 → I) |
    q ≤ (p.2 1).val - (p.2 0).val ∧
    (p.2 2).val = 2*(p.2 1).val - (p.2 0).val ∧
    (p.2 3).val = 3*(p.2 1).val - 2*(p.2 0).val ∧
    ∀ i, p.1.1 + p.1.2 (p.2 i) = 0}
  have ha : IsClosed A := by
    simp only [A,ofPred_and,ofPred_forall]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)))
  convert isClosedMap_fst_of_compactSpace A ha using 1
  ext p
  simp [fourLevel,A,mem_image]

private theorem fourLevel_ae (h : IsBrownianReal W P) (hN : 0 < N) {q : ℝ} (hq : 0 < q) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P, (v.1,windowMk h 0 N v.2) ∉ fourLevel q := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hm : MeasurableSet {v : ℝ × Ω | (v.1,windowMk h 0 N v.2) ∉ fourLevel q} :=
    (measurable_fst.prodMk ((windowMk_meas h 0 N).comp measurable_snd))
      (fourLevel_closed q).measurableSet.compl
  refine (Measure.ae_prod_iff_ae_ae hm).mpr (Eventually.of_forall fun c => ?_)
  filter_upwards [brownian_noFour h (-c),windowMk_ae h 0 N,h.eval_zero_ae_eq_zero]
    with ω hf hw h0
  rintro ⟨u,hu,h2,h3,hz⟩
  have he (i : Fin 4) : N*(u i).val ∈ {t : ℝ | 0 ≤ t ∧ W t.toNNReal ω = -c} := by
    refine ⟨mul_nonneg hN.le (u i).property.1,?_⟩
    have hi : c + windowMk h 0 N ω (u i) = 0 := hz i
    rw [hw,zero_add,Real.toNNReal_zero,h0,sub_zero] at hi
    linarith
  apply hf (N*(u 0).val) (N*((u 1).val-(u 0).val)) (mul_pos hN (hq.trans_le hu)) (he 0)
  · convert he 1 using 1; ring
  · convert he 2 using 1; rw [h2]; ring
  · convert he 3 using 1; rw [h3]; ring

/-- The no-four property holds jointly in the Brownian path and starting
height. Compact projections allow the fixed-height theorem to be integrated. -/
theorem levelSet_noFour (h : IsBrownianReal W P) (hN : 0 < N) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P, NoFour (levelSet W v N) := by
  have hq := ae_all_iff.mpr (fun q : {q : ℚ // 0 < (q:ℝ)} => fourLevel_ae h hN q.property)
  filter_upwards [hq, Measure.quasiMeasurePreserving_snd.ae (windowMk_ae h 0 N),
    Measure.quasiMeasurePreserving_snd.ae h.eval_zero_ae_eq_zero]
    with v hv hw h0 x d hd hx h1 h2 h3
  let w (t : ℝ) (ht : t ∈ levelSet W v N) : I :=
    ⟨t/N,div_nonneg ht.1.1 hN.le,(div_le_one hN).mpr ht.1.2⟩
  have he (t) (ht : t ∈ levelSet W v N) : v.1 + windowMk h 0 N v.2 (w t ht) = 0 := by
    rw [hw,zero_add,Real.toNNReal_zero,h0,sub_zero]
    simpa [w,mul_div_cancel₀ _ hN.ne'] using ht.2
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_pos hd hN)
  refine hv ⟨q,hq⟩ ⟨![w _ hx,w _ h1,w _ h2,w _ h3],?_,?_,?_,?_⟩
  · change (q:ℝ) ≤ (x+d)/N - x/N
    rw [← sub_div,add_sub_cancel_left]
    exact hq'.le
  · change (x+2*d)/N = 2*((x+d)/N)-x/N
    ring
  · change (x+3*d)/N = 3*((x+d)/N)-2*(x/N)
    ring
  · intro i
    fin_cases i
    · exact he _ hx
    · exact he _ h1
    · exact he _ h2
    · exact he _ h3

end OracleCount.PseudoRegular
