module
public import Penalised.FastSlopeSumScanCountIntegral
import Mathlib.Tactic

/-! Joint measurability and averaging for coded fits on the retained sample event. See oracle/notes/response-profile.md,
Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountMean
open Real Set MeasureTheory Filter Topology ShapeReplace SlopeSumRunScale
  SlopeSumBounds SlopeSumFit SlopeSumSelector SlopeSumScanCountBase SlopeSumScanCountIntegral
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ} {Y : Fin n → ℝ} {D : Bins}
  {x h L p δ R T M α γ w K c q v τ r y z u t a b B : ℝ}
  {E : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}
  {I J : Set ℝ} {m : Bool} {e d : ℝ × ℝ}

def rate (μ : Measure (Fin n → ℝ)) (E : Set (Fin n → ℝ)) (m : Bool) (h L : ℝ)
    (I : Set ℝ) (F : (Fin n → ℝ) → Bins) :=
  (∫ Y in E, ((chosen m h L I (F Y)).card:ℝ) ∂μ)/L^4

def mean (μ : Measure (Fin n → ℝ)) (E : Set (Fin n → ℝ)) (m : Bool) (h L : ℝ)
    (I : Set ℝ) (F : (Fin n → ℝ) → Bins) (J : Set ℝ) (y : ℝ) :=
  ∫ Y in E, ((samples m h L I y J (F Y)).card:ℝ) ∂μ

theorem selected_meas {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ × ℝ} (hu : Measurable u)
    (m : Bool) (h L : ℝ) (hI : MeasurableSet I) :
    MeasurableSet {q | accept m h L (u q) ∧ EventRaw.point m (u q) ∈ I} := by
  have hm : MeasurableSet {q | EventRaw.point m (u q) ∈ I} := (RawWeight.point_meas m).comp hu hI
  suffices hs : MeasurableSet {q | accept m h L (u q)} from hs.inter hm
  cases m
  · exact measurableSet_lt measurable_const (hu.snd.sub hu.fst)
  exact measurableSet_le (hu.snd.sub hu.fst) measurable_const

theorem count_meas (hF : Pick μ f α γ w h L K p v q x c F)
    (m : Bool) (hI : MeasurableSet I) :
    Measurable fun Y => ((chosen m h L I (F Y)).card:ℝ) := by
  obtain ⟨u,hu,rfl⟩ := hF.coded
  simp only [chosen,Finset.filter_filter,← Finset.sum_boole]
  refine OuterCode.sum_meas hu (g := fun _ e =>
    if accept m h L e ∧ EventRaw.point m e ∈ I then 1 else 0) ?_
  intro e he
  exact Measurable.ite (selected_meas he m h L hI) measurable_const measurable_const

theorem sample_meas (hF : Pick μ f α γ w h L K p v q x c F)
    (m : Bool) (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    Measurable fun t : ℝ × (Fin n → ℝ) => ((samples m h L I t.1 J (F t.2)).card:ℝ) := by
  obtain ⟨u,hu,rfl⟩ := hF.coded
  simp only [samples,chosen,Finset.filter_filter,← Finset.sum_boole]
  refine OuterCode.sum_meas (hu.comp measurable_snd) (g := fun t e =>
    if (accept m h L e ∧ EventRaw.point m e ∈ I) ∧ (EventRaw.point m e-t.1)/h ∈ J
      then 1 else 0) ?_
  intro e he
  exact Measurable.ite ((selected_meas he m h L hI).inter
    ((((RawWeight.point_meas m).comp he).sub measurable_fst).div_const h hJ))
      measurable_const measurable_const

variable [IsFiniteMeasure μ]

theorem count_int (hs : Site n k f α γ w h L p v x) (hF : Pick μ f α γ w h L K p v q x c F)
    (m : Bool) (hI : MeasurableSet I) :
    Integrable (fun Y => ((chosen m h L I (F Y)).card:ℝ)) μ := by
  refine (integrable_const (tileWidth h L/w)).mono'
    (count_meas hF m hI).aestronglyMeasurable ?_
  filter_upwards [hF.near] with Y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  have htot := Finset.sum_le_sum hy.feasible.2
  have hL : 0 < L := by linarith only [hs.safe.level]
  rw [Finset.sum_const,nsmul_eq_mul,SlopeSumOffer.length hs.safe.small.1 hL hy.feasible] at htot
  refine le_trans (b := ((F Y).card:ℝ)) ?_ ((le_div_iff₀ hs.safe.width).mpr htot)
  exact Nat.cast_le.mpr ((Finset.card_filter_le ..).trans (Finset.card_filter_le ..))

theorem samples_int (hs : Site n k f α γ w h L p v x) (hF : Pick μ f α γ w h L K p v q x c F)
    (m : Bool) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (E : Set (Fin n → ℝ)) :
    Integrable (Function.uncurry fun y Y => ((samples m h L I y J (F Y)).card:ℝ))
      (ν.prod (μ.restrict E)) := by
  have hc := (count_int hs hF m hI).restrict (s := E)
  refine (hc.comp_snd ν).mono' (sample_meas hF m hI hJ).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Finset.card_filter_le ..)

local instance finiteWindow (x h L τ r : ℝ) :
    IsFiniteMeasure (volume.restrict (SlopeSumScanCountIntegral.window x h L τ r)) := by
  unfold SlopeSumScanCountIntegral.window
  infer_instance

theorem mean_eq (hs : Site n k f α γ w h L p v x) (hF : Pick μ f α γ w h L K p v q x c F)
    (ht : 0 < τ) (hm : MeasurableSet J) (hJ : J ⊆ Ioo 0 τ)
    (hM : r+τ ≤ M) (m : Bool) (E : Set (Fin n → ℝ)) :
    (∫ y in SlopeSumScanCountIntegral.window x h L τ r, mean μ E m h L (trim x h L M) F J y) =
      h*L^4*(volume.real J * rate μ E m h L (trim x h L M) F) := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have hi := samples_int hs hF m (show MeasurableSet (trim x h L M) from measurableSet_Ioo)
     hm (volume.restrict (SlopeSumScanCountIntegral.window x h L τ r)) E
  unfold mean rate
  rw [integral_integral_swap hi]
  simp_rw [count_eq hs.safe.small.1 ht hm hJ hM]
  rw [integral_const_mul]
  field_simp

theorem mean_le (hs : Site n k f α γ w h L p v x) (hF : Pick μ f α γ w h L K p v q x c F)
    (ht : 0 < τ) (hm : MeasurableSet J) (hJ : J ⊆ Ioo 0 τ)
    (m : Bool) (r : ℝ) (E : Set (Fin n → ℝ)) :
    (∫ y in SlopeSumScanCountIntegral.window x h L τ r, mean μ E m h L univ F J y) ≤
      h*L^4*(volume.real J * rate μ E m h L univ F) := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have hi := samples_int hs hF m MeasurableSet.univ hm (volume.restrict (SlopeSumScanCountIntegral.window x h L τ r)) E
  have hc := ((count_int hs hF m MeasurableSet.univ).restrict (s := E)).const_mul (h*volume.real J)
  unfold mean rate
  rw [integral_integral_swap hi]
  have hci : Integrable (fun Y => ∫ y in SlopeSumScanCountIntegral.window x h L τ r,
      ((samples m h L univ y J (F Y)).card:ℝ)) (μ.restrict E) := hi.integral_prod_right
  have hle := integral_mono hci hc
    (fun Y => SlopeSumScanCountIntegral.count_le hs.safe.small.1 ht hm hJ x L r m univ (F Y))
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  field_simp

theorem pre (hF : Pick μ f α γ w h L K p v q x c F)
    (hs : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (hh : 0 < h) (ht : h/L^6 < δ*h) (hτ : τ ≤ δ) (hM : 0 ≤ M) (hR : R ≤ M)
    (hm : MeasurableSet J) (hJ : J ⊆ Ioo 0 τ) (m : Bool) (y : ℝ) :
    mean μ E m h L (trim x h L M) F J y ≤ (μ.restrict E).real (EventRaw.event F (h/L^6) m y h J) := by
  have he := (RawCount.event_null hF.obs hm (h/L^6) m y h).mono
    (show μ.restrict E ≤ μ from Measure.restrict_le_self)
  have hi := (integrable_const (1:ℝ)).indicator₀ he
  unfold mean
  refine le_trans (integral_mono_of_nonneg ?_ hi ?_) ?_
  · exact Eventually.of_forall fun _ => Nat.cast_nonneg _
  · filter_upwards [hs,ae_restrict_of_ae hF.near] with Y hsep hD
    by_cases hne : (samples m h L (trim x h L M) y J (F Y)).Nonempty
    · obtain ⟨e,he'⟩ := hne
      rw [indicator_of_mem (occurs hD.feasible.1 hsep hh ht hM hR he')]
      exact_mod_cast unique (m := m) (y := y) (I := trim x h L M)
        hD.feasible.1 hsep hh ht hτ hJ
    rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero]
    exact indicator_nonneg (by intros; exact zero_le_one) _
  rw [integral_indicator₀ he,setIntegral_const,smul_eq_mul,mul_one]

theorem post (hF : Pick μ f α γ w h L K p v q x c F) (hh : 0 < h)
    (hm : MeasurableSet J) (m : Bool) (y : ℝ)
    (hi : Integrable (fun Y => ((samples m h L univ y J (F Y)).card:ℝ)) (μ.restrict E)) :
    (μ.restrict E).real (EventRaw.event F (h/L^6) m y h J) ≤ mean μ E m h L univ F J y := by
  have he := (RawCount.event_null hF.obs hm (h/L^6) m y h).mono
    (show μ.restrict E ≤ μ from Measure.restrict_le_self)
  have he' := (integrable_const (1:ℝ)).indicator₀ he
  unfold mean
  refine le_trans ?_ (integral_mono_ae he' hi ?_)
  · rw [integral_indicator₀ he,setIntegral_const,smul_eq_mul,mul_one]
  filter_upwards with Y
  by_cases hy : Y ∈ EventRaw.event F (h/L^6) m y h J
  · rw [indicator_of_mem hy]
    exact_mod_cast (Finset.card_pos.mpr (under hh hy))
  rw [indicator_of_notMem hy]
  exact Nat.cast_nonneg _

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountMean
