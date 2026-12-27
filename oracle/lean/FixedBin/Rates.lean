module

public import FixedBin.Bounds
public import FixedBin.NoRate
import FixedBin.Coupling
import Mathlib.Tactic

/-! # Two sharp rates for the polynomial example

See oracle/note/fixed-bin/README.md, “An explicit degree-six density”.
The sample law is always the original product law. The auxiliary space
carrying the empirical process and the Brownian windows may depend on n. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

abbrev Data (n : ℕ) := Fin n → ℝ
def samples (n : ℕ) := iidLaw (densLaw f) n

instance samples_prob (n : ℕ) : IsProbabilityMeasure (samples n) := by
  have : IsProbabilityMeasure (densLaw f) := h1.prob
  unfold samples
  infer_instance

variable {n : ℕ} {T : Data n → ℝ}

theorem measurable_near : Measurable near := by
  unfold near
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem meas_cut (h : Measurable T) : Measurable (fun X => cutError (T X)) :=
  continuous_abs.measurable.comp (h.sub (measurable_near.comp h))

theorem meas_height (h : Measurable T) : Measurable (fun X => heightError X (T X)) := by
  have hc : Measurable (fun s : ℝ => heights (F s) s) := by
    unfold heights
    fun_prop
  exact ((measurable_fittedHeights h).sub (hc.comp (measurable_near.comp h))).norm

private theorem meas_band (h : Measurable T) (b B : ℝ) :
    MeasurableSet {X | InBand b B X (T X)} := by
  have hm : Measurable (fun X => radius n (near (T X))) := by
    have ho : Measurable order :=
      Measurable.ite (measurableSet_singleton first) measurable_const measurable_const
    exact (measurable_of_countable (scale n)).comp (ho.comp (measurable_near.comp h))
  have hb := hm.const_mul b
  have hB := hm.const_mul B
  exact ((measurableSet_le hb (meas_cut h)).inter (measurableSet_le (meas_cut h) hB)).inter
    ((measurableSet_le hb (meas_height h)).inter (measurableSet_le (meas_height h) hB))

/-- The constants and the threshold in n are uniform over measurable fits.
The floor is 1/10 and the allowed gap in empirical score is 1/n. -/
theorem rates {ε : ℝ} (he : 0 < ε) :
    ∃ b > (0:ℝ), ∃ B > b, ∀ᶠ n : ℕ in atTop, ∀ T : Data n → ℝ, Fits T →
      (samples n).real {X | ¬ InBand b B X (T X)} ≤ ε ∧
      1/2 - ε ≤ (samples n).real {X | near (T X) = first} ∧
      1/2 - ε ≤ (samples n).real {X | near (T X) = second} := by
  obtain ⟨A,hA,K,hK,a,ha,L,hL,hc⟩ := coupling (half_pos he)
  obtain ⟨z,hz,hodds⟩ := center_odds (half_pos he)
  have hl := small_pos ha hL
  have hu := large_pos ha hL
  refine ⟨small a L,hl,large a L + small a L,by linarith,?_⟩
  filter_upwards [hc, fit_on_good hA hK ha hL hz, eventually_ge_atTop 1] with n h hn hn' T hT
  obtain ⟨Ω,m,μ,hμ,X,W,hX,hW,hbad⟩ := h
  have hp : MeasurePreserving X μ (samples n) := hX
  let E := {ω | ¬ Good A K a L (X ω) (fun t => W t ω)}
  have transfer (D : Set Ω) (s : ℝ) (hd : 1/2 - ε/2 ≤ μ.real D)
      (inc : ∀ ω ∈ D, ω ∉ E → near (T (X ω)) = s) :
      1/2 - ε ≤ (samples n).real {x | near (T x) = s} := by
    let U := {x | near (T x) = s}
    have hm : MeasurableSet U := measurableSet_eq_fun (measurable_near.comp hT.1) measurable_const
    have hsub : D ⊆ E ∪ X ⁻¹' U := by
      intro ω hω
      exact or_iff_not_imp_left.mpr (inc ω hω)
    have hle := hd.trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
    rw [hp.measureReal_preimage hm.nullMeasurableSet] at hle
    change μ.real E ≤ ε/2 at hbad
    change _ ≤ (samples n).real U
    linarith
  refine ⟨?_,transfer _ first (hodds hW).1 ?_,transfer _ second (hodds hW).2 ?_⟩
  · have hmeas : MeasurableSet {x | ¬ InBand (small a L) (large a L + small a L) x (T x)} :=
      (meas_band hT.1 _ _).compl
    rw [← hp.measureReal_preimage hmeas.nullMeasurableSet]
    refine (measureReal_mono ?_).trans (hbad.trans (half_le_self he.le))
    intro ω hω hg
    obtain ⟨⟨u,v⟩,⟨p,q⟩⟩ := (hn T hT _ _ hg).1
    have hle : large a L * radius n (near (T (X ω))) ≤
        (large a L + small a L) * radius n (near (T (X ω))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hl.le) (scale_pos hn' _).le
    exact hω ⟨⟨u,v.trans hle⟩,⟨p,q.trans hle⟩⟩
  · exact fun ω hω hgood => (hn T hT _ _ (not_not.mp hgood)).2.1 hω
  · exact fun ω hω hgood => (hn T hT _ _ (not_not.mp hgood)).2.2 hω

abbrev Sequence := ∀ n, Data n → ℝ

/-- There is no optimality requirement on the unused empty sample. -/
structure FitsAll (T : Sequence) : Prop where
  measurable : ∀ n, Measurable (T n)
  fits : ∀ n, 1 ≤ n → Fits (T n)

/-- A measurable rule based on the first qualifying clamped rational cut. -/
def fit (n : ℕ) : Data n → ℝ :=
  if hn : 1 ≤ n then (exists_fit hn).choose else fun _ => first

theorem fit_spec : FitsAll fit where
  measurable n := by
    unfold fit
    split
    · exact (exists_fit ‹1 ≤ n›).choose_spec.1
    · exact measurable_const
  fits n hn := by simpa [fit,hn] using (exists_fit hn).choose_spec

def selected (T : Sequence) (n : ℕ) (X : Data n) := near (T n X)
def cutLoss (T : Sequence) (n : ℕ) (X : Data n) := cutError (T n X)
def heightLoss (T : Sequence) (n : ℕ) (X : Data n) := heightError X (T n X)

/-- The two consequences of localization used for the limit laws. -/
structure SharpRates (U : Sequence) : Prop where
  measurable : ∀ n, Measurable (U n)
  bounds : ∀ ε > (0:ℝ), ∃ b > (0:ℝ), ∃ B > b, ∀ᶠ n : ℕ in atTop,
    (samples n).real {X | ¬ InBand b B X (U n X)} ≤ ε ∧
    1/2 - ε ≤ (samples n).real {X | selected U n X = first} ∧
    1/2 - ε ≤ (samples n).real {X | selected U n X = second}

variable {U : Sequence}

theorem FitsAll.sharp (h : FitsAll U) : SharpRates U where
  measurable := h.measurable
  bounds ε he := by
    obtain ⟨b,hb,B,hB,hr⟩ := rates he
    refine ⟨b,hb,B,hB,?_⟩
    filter_upwards [hr,eventually_ge_atTop 1] with n hn hp
    exact hn _ (h.fits n hp)

/-- The nearest optimum is asymptotically a fair choice. -/
theorem SharpRates.selector_limit (h : SharpRates U) :
    Tendsto (fun n => (samples n).real {X | selected U n X = first}) atTop (𝓝 (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨_,_,_,_,hr⟩ := h.bounds _ (half_pos he)
  filter_upwards [hr] with n hn
  obtain ⟨_,hl,hu⟩ := hn
  have hm : MeasurableSet {X | near (U n X) = first} :=
    measurableSet_eq_fun (measurable_near.comp (h.measurable n)) measurable_const
  have hs : {X | near (U n X) = second} ⊆ {X | near (U n X) = first}ᶜ := by
    intro X hX hX'
    exact (show second ≠ first by norm_num [first,second]) (Eq.trans (Eq.symm hX) hX')
  have hl' := hu.trans (measureReal_mono hs)
  rw [measureReal_compl hm,probReal_univ] at hl'
  rw [Real.dist_eq,abs_lt]
  unfold selected at hl ⊢
  constructor <;> linarith

/-- Neither error can be tight and bounded away from zero in probability
after division by any deterministic positive sequence. -/
theorem SharpRates.no_deterministic_rate (h : SharpRates U) (b : ℕ → ℝ) :
    ¬ TwoSided samples (cutLoss U) b ∧ ¬ TwoSided samples (heightLoss U) b := by
  have hw : ∀ᶠ n in atTop, 1/3 ≤ (samples n).real {X | selected U n X = first} ∧
      1/3 ≤ (samples n).real {X | selected U n X = second} := by
    obtain ⟨_,_,_,_,hr⟩ := h.bounds _ (by norm_num : (0:ℝ) < 1/6)
    filter_upwards [hr] with n hn
    rw [show (1/3:ℝ) = 1/2 - 1/6 by norm_num]
    exact hn.2
  constructor
  · refine no_rate samples (selected U) (cutLoss U) hw ?_ b
    intro ε he
    obtain ⟨c,hc,C,hC,hr⟩ := h.bounds _ he
    refine ⟨c,hc,C,hc.trans hC,?_⟩
    filter_upwards [hr] with n hn
    refine (measureReal_mono ?_).trans hn.1
    exact fun _ hbad both => hbad both.1
  · refine no_rate samples (selected U) (heightLoss U) hw ?_ b
    intro ε he
    obtain ⟨c,hc,C,hC,hr⟩ := h.bounds _ he
    refine ⟨c,hc,C,hc.trans hC,?_⟩
    filter_upwards [hr] with n hn
    refine (measureReal_mono ?_).trans hn.1
    exact fun _ hbad both => hbad both.2

end OracleCount.FixedBin
