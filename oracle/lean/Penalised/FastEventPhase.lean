module
public import Penalised.FastEventGrid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Integrating over the phase of a regular tile lattice. A point in any
Borel part of the open tile has at most one witnessing tile, including
at phases where the point would otherwise lie on a boundary. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventPhase
open MeasureTheory Set Real Function

def origin (h τ s : ℝ) (k : ℤ) : ℝ := (k:ℝ)*h*τ+s

/-- Phases that retain a fixed physical location x. -/
def phases (h τ : ℝ) (D : Set ℝ) (x : ℝ) :=
  {s | ∃ k : ℤ, (x-origin h τ s k)/h ∈ D}

variable {h τ s x : ℝ} {D : Set ℝ} {i j : ℤ}

theorem origin_le (hh : 0 < h) (ht : 0 < τ) (s : ℝ) (hij : i < j) :
    origin h τ s i + h*τ ≤ origin h τ s j := by
  have h' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hij
  unfold origin
  linarith only [mul_le_mul_of_nonneg_right h' (mul_pos hh ht).le]

theorem disjoint (hh : 0 < h) (ht : 0 < τ) (s : ℝ) :
    Pairwise (Disjoint on fun k => Ioo (origin h τ s k) (origin h τ s k+h*τ)) := by
  intro i j hne
  apply disjoint_left.mpr
  intro t hi hj
  rcases hne.lt_or_gt with h|h
  · exact hi.2.not_ge ((origin_le hh ht s h).trans hj.1.le)
  · exact hj.2.not_ge ((origin_le hh ht s h).trans hi.1.le)

theorem inside (hh : 0 < h) (hD : D ⊆ Ioo 0 τ) (hi : (x-origin h τ s i)/h ∈ D) :
    x ∈ Ioo (origin h τ s i) (origin h τ s i+h*τ) := by
  obtain ⟨hl,hr⟩ := hD hi
  exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right hh).mp hl),by
    linarith only [(div_lt_iff₀ hh).mp hr]⟩

theorem unique (hh : 0 < h) (ht : 0 < τ) (hD : D ⊆ Ioo 0 τ)
    (hi : (x-origin h τ s i)/h ∈ D) (hj : (x-origin h τ s j)/h ∈ D) : i = j :=
  by_contra fun hne => disjoint_left.mp (disjoint hh ht s hne) (inside hh hD hi) (inside hh hD hj)

/-- Joint measurability, for use with a random retained location. -/
theorem measurable {Ω : Type*} [MeasurableSpace Ω] {x s : Ω → ℝ}
    (hD : MeasurableSet D) (hx : Measurable x) (hs : Measurable s) (h τ : ℝ) :
    MeasurableSet {ω | s ω ∈ phases h τ D (x ω)} := by
  change MeasurableSet {ω | ∃ k : ℤ, (x ω-origin h τ (s ω) k)/h ∈ D}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun k =>
    ((hx.sub ((measurable_const (a := (k:ℝ)*h*τ)).add hs)).div_const h) hD

theorem phases_meas (hD : MeasurableSet D) (h τ x : ℝ) :
    MeasurableSet (phases h τ D x) :=
  measurable hD measurable_const measurable_id h τ

theorem periodic (h τ : ℝ) (D : Set ℝ) (x : ℝ) :
    Periodic ((phases h τ D x).indicator (1 : ℝ → ℝ)) (h*τ) := by
  intro s
  have he : s+h*τ ∈ phases h τ D x ↔ s ∈ phases h τ D x := by
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k+1,?_⟩
      rwa [show origin h τ s (k+1) = origin h τ (s+h*τ) k by unfold origin; push_cast; ring]
    · rintro ⟨k,hk⟩
      refine ⟨k-1,?_⟩
      rwa [show origin h τ (s+h*τ) (k-1) = origin h τ s k by unfold origin; push_cast; ring]
  by_cases hs : s ∈ phases h τ D x
  · rw [indicator_of_mem (he.mpr hs),indicator_of_mem hs]
    rfl
  · rw [indicator_of_notMem (mt he.mp hs),indicator_of_notMem hs]

/-- Over this particular period any witness is the tile with index zero. -/
theorem central (hh : 0 < h) (ht : 0 < τ) (hD : D ⊆ Ioo 0 τ)
    (hs : s ∈ Icc (x-h*τ) x) :
    s ∈ phases h τ D x ↔ (x-s)/h ∈ D := by
  have hz : origin h τ s 0 = s := by simp [origin]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨hl,hr⟩ := inside hh hD hk
    rcases lt_trichotomy k 0 with h|h|h
    · linarith only [origin_le hh ht s h,hz,hr,hs.2]
    · rwa [h,hz] at hk
    · linarith only [origin_le hh ht s h,hz,hl,hs.1]
  exact fun h' => ⟨0,by rwa [hz]⟩

/-- The periodic integral theorem moves the phase window to the central
period. Reflection and scaling then recover the measure of D. -/
theorem phase_integral (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet D)
    (hD : D ⊆ Ioo 0 τ) (x a : ℝ) :
    (∫ s in Ico a (a+h*τ), (phases h τ D x).indicator (1 : ℝ → ℝ) s) =
      h * volume.real D := by
  have hp := mul_pos hh ht
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hp.le),
    (periodic h τ D x).intervalIntegral_add_eq a (x-h*τ),sub_add_cancel]
  calc
    _ = ∫ s in (x-h*τ)..x, D.indicator (1 : ℝ → ℝ) ((x-s)/h) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (sub_le_self _ hp.le)]
      intro s hs
      dsimp only
      have he := central hh ht hD hs
      by_cases hs' : (x-s)/h ∈ D
      · rw [indicator_of_mem (he.mpr hs'),indicator_of_mem hs']
        rfl
      · rw [indicator_of_notMem (mt he.mp hs'),indicator_of_notMem hs']
    _ = h * volume.real D := by
      rw [intervalIntegral.integral_comp_sub_left (fun t => D.indicator (1 : ℝ → ℝ) (t/h)),
        sub_self,sub_sub_cancel,intervalIntegral.integral_comp_div _ hh.ne',
        zero_div,mul_div_cancel_left₀ _ hh.ne',intervalIntegral.integral_of_le ht.le,
        integral_indicator_one hm,measureReal_restrict_apply hm,
        inter_eq_self_of_subset_left (hD.trans Ioo_subset_Ioc_self),smul_eq_mul]

theorem phase_mass (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet D)
    (hD : D ⊆ Ioo 0 τ) (x : ℝ) :
    (volume.restrict (Ico 0 (h*τ))).real (phases h τ D x) = h * volume.real D := by
  rw [← integral_indicator_one (phases_meas hm h τ x)]
  simpa only [zero_add] using phase_integral hh ht hm hD x 0

theorem average (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet D)
    (hD : D ⊆ Ioo 0 τ) (x : ℝ) :
    (∫ s in Ico 0 (h*τ), (phases h τ D x).indicator (1 : ℝ → ℝ) s)/(h*τ) =
      volume.real D / τ := by
  rw [integral_indicator_one (phases_meas hm h τ x),phase_mass hh ht hm hD,
    mul_div_mul_left _ _ hh.ne']

/-- Evaluation as a finite sum, whenever all relevant indices are
included. A fixed phase does not require a random tie-breaking rule. -/
theorem sum_eq (hh : 0 < h) (ht : 0 < τ) (hD : D ⊆ Ioo 0 τ)
    {J : Finset ℤ} (hJ : ∀ k, (x-origin h τ s k)/h ∈ D → k ∈ J) :
    (∑ k ∈ J, D.indicator (1 : ℝ → ℝ) ((x-origin h τ s k)/h)) =
      (phases h τ D x).indicator (1 : ℝ → ℝ) s := by
  by_cases hs : s ∈ phases h τ D x
  · rw [indicator_of_mem hs]
    obtain ⟨k,hk⟩ := hs
    rw [Finset.sum_eq_single_of_mem k (hJ k hk),indicator_of_mem hk]
    · rfl
    · exact fun i _ hi => indicator_of_notMem (fun h => hi (unique hh ht hD h hk)) _
  rw [indicator_of_notMem hs]
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => hs ⟨i,hi⟩) _

/-- For x in the unit support, the previous tile and a finite list
of nonnegative indices suffice for every phase in the basic period. -/
theorem index_mem {m : ℤ} (hh : 0 < h) (ht : 0 < τ) (hD : D ⊆ Ioo 0 τ)
    (hm : 1 ≤ (m:ℝ)*h*τ) (hx : x ∈ Icc (0:ℝ) 1) (hs : s ∈ Ico 0 (h*τ))
    (hi : (x-origin h τ s i)/h ∈ D) : i ∈ Finset.Icc (-1) m := by
  obtain ⟨hl,hr⟩ := inside hh hD hi
  rw [Finset.mem_Icc]
  constructor
  · by_contra! hlt
    have ha := origin_le hh ht s hlt
    simp only [origin,Int.cast_neg,Int.cast_one] at ha hr
    linarith only [ha,hr,hs.2,hx.1]
  · by_contra! hlt
    have ha := origin_le hh ht s hlt
    unfold origin at ha hl
    linarith only [ha,hl,hs.1,hx.2,hm,mul_pos hh ht]

theorem average_sum {m : ℤ} (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet D)
    (hD : D ⊆ Ioo 0 τ) (hm' : 1 ≤ (m:ℝ)*h*τ) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ s in Ico 0 (h*τ), ∑ k ∈ Finset.Icc (-1) m,
      D.indicator (1 : ℝ → ℝ) ((x-origin h τ s k)/h))/(h*τ) = volume.real D / τ := by
  rw [← average hh ht hm hD x]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ico fun _ hs =>
    sum_eq hh ht hD fun _ hi => index_mem hh ht hD hm' hx hs hi

section Fubini

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {X g : Ω → ℝ}

/-- A random mark with a signed, integrable weight. Averaging over
the lattice offset commutes with sampling and retains exactly the
fraction of the tile occupied by D. -/
theorem weighted (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet D)
    (hD : D ⊆ Ioo 0 τ) (hx : Measurable X) (hg : Integrable g μ) :
    (∫ s in Ico 0 (h*τ), ∫ ω, (phases h τ D (X ω)).indicator (fun _ => g ω) s ∂μ) /
      (h*τ) = (volume.real D / τ) * ∫ ω, g ω ∂μ := by
  let ν := volume.restrict (Ico 0 (h*τ))
  let F := fun s ω => (phases h τ D (X ω)).indicator (fun _ => g ω) s
  have hi : Integrable (uncurry F) (ν.prod μ) := by
    have he : uncurry F = {q : ℝ × Ω | q.1 ∈ phases h τ D (X q.2)}.indicator (g ∘ Prod.snd) := by
      ext q
      simp [uncurry,F,indicator]
    rw [he]
    exact (hg.comp_snd ν).indicator (measurable hm (hx.comp measurable_snd) measurable_fst h τ)
  have he (ω) : (∫ s, F s ω ∂ν) = h * volume.real D * g ω := by
    unfold F ν
    rw [integral_indicator_const (g ω) (phases_meas hm _ _ _),phase_mass hh ht hm hD,
      smul_eq_mul]
  change (∫ s, ∫ ω, F s ω ∂μ ∂ν) / (h*τ) = _
  rw [integral_integral_swap hi]
  simp_rw [he]
  rw [integral_const_mul]
  field_simp

theorem weighted_ae (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet D)
    (hD : D ⊆ Ioo 0 τ) (hx : AEMeasurable X μ) (hg : Integrable g μ) :
    (∫ s in Ico 0 (h*τ), ∫ ω, (phases h τ D (X ω)).indicator (fun _ => g ω) s ∂μ) /
      (h*τ) = (volume.real D / τ) * ∫ ω, g ω ∂μ := by
  rw [← weighted hh ht hm hD hx.measurable_mk hg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun s _ => integral_congr_ae ?_
  filter_upwards [hx.ae_eq_mk] with ω hω
  rw [hω]

/-- Probability of retaining a mark on a sample event. Its location can
be set arbitrarily outside the event. -/
theorem average_event [IsFiniteMeasure μ] {E : Set Ω} (hh : 0 < h) (ht : 0 < τ)
    (hm : MeasurableSet D) (hD : D ⊆ Ioo 0 τ) (hx : AEMeasurable X μ)
    (he : NullMeasurableSet E μ) :
    (∫ s in Ico 0 (h*τ), μ.real {ω | ω ∈ E ∧ s ∈ phases h τ D (X ω)}) / (h*τ) =
      (volume.real D / τ) * μ.real E := by
  have hg := (integrable_const (1:ℝ)).indicator₀ he
  have hw := weighted_ae hh ht hm hD hx hg
  rw [integral_indicator₀ he,setIntegral_const,smul_eq_mul,mul_one] at hw
  rw [← hw]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
  have hb : NullMeasurableSet {ω | ω ∈ E ∧ s ∈ phases h τ D (X ω)} μ :=
    he.inter (hx.nullMeasurableSet_preimage (measurable hm measurable_id measurable_const h τ))
  have heq : (fun ω => (phases h τ D (X ω)).indicator
      (fun _ => E.indicator (fun _ => (1:ℝ)) ω) s) =
      {ω | ω ∈ E ∧ s ∈ phases h τ D (X ω)}.indicator (fun _ => (1:ℝ)) := by
    ext ω
    by_cases hf : s ∈ phases h τ D (X ω)
    · rw [indicator_of_mem hf]
      by_cases hω : ω ∈ E
      · exact (indicator_of_mem hω _).trans (indicator_of_mem
          (show ω ∈ {ω | ω ∈ E ∧ s ∈ phases h τ D (X ω)} from ⟨hω,hf⟩) (fun _ => (1:ℝ))).symm
      · rw [indicator_of_notMem hω,indicator_of_notMem (show
          ω ∉ {ω | ω ∈ E ∧ s ∈ phases h τ D (X ω)} from fun h => hω h.1)]
    · rw [indicator_of_notMem hf,indicator_of_notMem (show
        ω ∉ {ω | ω ∈ E ∧ s ∈ phases h τ D (X ω)} from fun h => hf h.2)]
  rw [heq,integral_indicator₀ hb,setIntegral_const,smul_eq_mul,mul_one]

end Fubini

theorem average_interior {ι : Type} [Fintype ι] {o : ι → ℝ} {L : ℝ} (hh : 0 < h)
    (ht : 0 < τ) (hp : EventApply.Packing τ L o) (hb : 0 < ScanMargin.margin L)
    (hr : 8*ScanMargin.margin L ≤ ScanCellScale.duration L) (x : ℝ) :
    (∫ s in Ico 0 (h*τ), (phases h τ (EventApply.interior L o) x).indicator (1 : ℝ → ℝ) s)
      / (h*τ) = (Fintype.card ι:ℝ) * (ScanCellScale.duration L-8*ScanMargin.margin L) / τ := by
  rw [average hh ht (EventApply.measurable L o) (EventGrid.interior_subset hp hb),
    EventGrid.interior_volume hp hb hr]

open Filter Topology

/-- The same limit holds for every sequence of locations and physical
scales, without any rate restriction on those scales. -/
theorem retention {ι : Type*} {l : Filter ι} {V H X : ι → ℝ}
    (hv : Tendsto V l atTop) (hh : ∀ᶠ i in l, 0 < H i) (ht : 0 < τ) :
    Tendsto (fun i => (∫ s in Ico 0 (H i*τ),
        (phases (H i) τ (EventGrid.grid τ (V i)) (X i)).indicator (1 : ℝ → ℝ) s) /
      (H i*τ)) l (𝓝 1) := by
  apply (EventGrid.fraction hv ht).congr'
  filter_upwards [hh,hv.eventually (eventually_gt_atTop 0),ScanMargin.margin_positive hv]
    with i hi hL hb
  exact (average hi ht (EventApply.measurable _ _) (EventGrid.subset ht.le hL hb) _).symm

end OracleCount.Penalised.Extreme.Fast.EventPhase
