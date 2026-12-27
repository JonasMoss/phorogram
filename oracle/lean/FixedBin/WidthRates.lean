module

public import FixedBin.Floor
import FixedBin.Interior
import Mathlib.Tactic

/-! # Sharp rates under shrinking least widths

See oracle/note/fixed-bin/README.md, “Setting”. Inside the fixed interval,
an approximate optimizer over the larger set is also an approximate optimizer
over that interval. Outside it, use the fixed-interval fit as a fallback. -/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

private lemma fallback {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : w ≤ 1/10)
    {T : Data n → ℝ} (hT : FitsOn w T) :
    ∃ U : Data n → ℝ, Fits U ∧ ∀ X, T X ∈ cuts → U X = T X := by
  classical
  let U := fun X => if T X ∈ cuts then T X else fit n X
  have hm : MeasurableSet {X | T X ∈ cuts} := hT.1 measurableSet_Icc
  refine ⟨U, ⟨Measurable.ite hm hT.1 (fit_spec.measurable n), ?_⟩, ?_⟩
  · intro X
    by_cases h : T X ∈ cuts
    · rw [show U X = T X from ite_eq_left h]
      refine ⟨h, fun t ht => (hT.2 X).2 t ?_⟩
      exact ⟨hw.trans ht.1, by linarith [ht.2]⟩
    · rw [show U X = fit n X from ite_eq_right h]
      exact (fit_spec.fits n hn).2 X
  · exact fun X h => ite_eq_left h

/-- Uniform over all measurable near fits at each sample size. -/
theorem width_rates {w : ℕ → ℝ} (hw : Widths w) {ε : ℝ} (he : 0 < ε) :
    ∃ b > (0:ℝ), ∃ B > b, ∀ᶠ n : ℕ in atTop, ∀ T : Data n → ℝ, FitsOn (w n) T →
      (samples n).real {X | ¬ InBand b B X (T X)} ≤ ε ∧
      1/2 - ε ≤ (samples n).real {X | near (T X) = first} ∧
      1/2 - ε ≤ (samples n).real {X | near (T X) = second} := by
  obtain ⟨b,hb,B,hB,hr⟩ := rates (half_pos he)
  refine ⟨b,hb,B,hB,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    hw.vanishes.eventually_lt_const (by norm_num : (0:ℝ) < 1/10),
    hr, interior hw (half_pos he)] with n hn hnw hrate hi T hT
  obtain ⟨U,hU,hagree⟩ := fallback hn hnw.le hT
  obtain ⟨hband,hfirst,hsecond⟩ := hrate U hU
  have hout := hi T hT
  have win (s : ℝ) (hp : 1/2 - ε/2 ≤ (samples n).real {X | near (U X) = s}) :
      1/2 - ε ≤ (samples n).real {X | near (T X) = s} := by
    have hsub : {X | near (U X) = s} ⊆ {X | near (T X) = s} ∪ {X | T X ∉ cuts} := by
      intro X hX
      by_cases h : T X ∈ cuts
      · left
        exact (congrArg near (hagree X h)).symm.trans hX
      · exact Or.inr h
    have h := hp.trans ((measureReal_mono hsub).trans (measureReal_union_le _ _))
    linarith only [h,hout]
  refine ⟨?_, win first hfirst, win second hsecond⟩
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hband hout).trans_eq (add_halves ε)))
  intro X hX
  by_cases h : T X ∈ cuts
  · left
    change ¬ InBand b B X (U X)
    rwa [hagree X h]
  · exact Or.inr h

theorem FitsWidths.sharp {w : ℕ → ℝ} {U : Sequence} (h : FitsWidths w U) (hw : Widths w) :
    SharpRates U where
  measurable := h.measurable
  bounds ε he := by
    obtain ⟨b,hb,B,hB,hr⟩ := width_rates hw he
    refine ⟨b,hb,B,hB,?_⟩
    filter_upwards [hr,eventually_ge_atTop 1] with n hn hp
    exact hn _ (h.fits n hp)

end OracleCount.FixedBin
