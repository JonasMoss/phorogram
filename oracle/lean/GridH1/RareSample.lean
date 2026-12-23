module

public import H1Counts.Charge
public import GridH1.RareSet

/-! # Rare sets for a sample of fixed size

The window has probability length b ≤ 1/2 and n b = ε^-2 expected observations. Conditioning on the
sample size costs a constant factor in every moment, because the bound depends only on the
observations in the window. The density is general here and the time is the distribution function.
-/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {ε μ β : ℝ} {S : Set ℝ}

/-- `MeshLaws.rare_envelope` with R measurable in the local record, so independent of the
complement. -/
theorem local_rare {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → Finset ℝ} {R : Ω → α} {K L : Ω → ℕ}
    (h : MeshLaws P ε τ) (ht : ∀ w, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1) (hm : Measurable R)
    (hk : Measurable[MeasurableSpace.comap R inferInstance] K)
    (hc : ∀ n k, k < n →
      Measurable[MeasurableSpace.comap R inferInstance] (cellData τ n k))
    (hi : IndepFun R L P) (hβ : 0 ≤ β) (hβ' : β < 1/6) (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1)
    (hS : volume.real (S ∩ Icc 0 1) ≤ μ) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 1 ≤ Q w) ∧
      (∀ k : ℕ, Integrable (fun w => Q w ^ k) P ∧
        (∫ w, Q w ^ k ∂P) ≤ Tube.momentBound 50 (rareFactor β) k ∧
        IndepFun (fun w => (Q w ^ k, K w)) L P) ∧
      ∀ᵐ w ∂P, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (τ w)) u a) ≤ Q w * a * μ^β := by
  have hprob : IsProbabilityMeasure (P.trim hm.comap_le) := ⟨by
    rw [trim_measurableSet_eq hm.comap_le (@MeasurableSet.univ _ (MeasurableSpace.comap R _)),
      measure_univ]⟩
  obtain ⟨Q, hQ, h1, hmom, hs⟩ := @MeshLaws.rare_envelope Ω (MeasurableSpace.comap R inferInstance)
    (P.trim hm.comap_le) hprob ε μ β τ S (h.trim hm.comap_le ht hc) hβ hβ' hεμ hμ1 hS
  refine ⟨Q, hQ.mono hm.comap_le le_rfl, h1, fun k => ?_, ae_of_ae_trim hm.comap_le hs⟩
  obtain ⟨hint, hk'⟩ := hmom k
  have hpow := hQ.pow_const k
  exact ⟨integrable_of_integrable_trim hm.comap_le hint,
    (integral_trim hm.comap_le hpow.stronglyMeasurable).trans_le hk',
    indep_of_indep_of_le_left hi (hpow.prodMk hk).comap_le⟩

/-- A window of a sample from any density, in the time given by the distribution function. -/
theorem rare_window (hβ : 0 ≤ β) (hβ' : β < 1/6) :
    ∃ M : ℕ → ℝ, ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 0 < n → ∀ a b ε μ : ℝ,
      0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 → 0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
      ε^2 ≤ μ → μ ≤ 1 → ∀ S : Set ℝ, volume.real (S ∩ Icc 0 1) ≤ μ →
    ∃ R : (Fin n → ℝ) → ℝ, Measurable R ∧ (∀ X, 1 ≤ R X) ∧
      (∀ k : ℕ, Integrable (fun X => R X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, R X ^ k ∂iidLaw (densLaw f) n) ≤ M k) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (windowJumps a b (times f X))) u d) ≤
          R X * d * μ^β := by
  obtain ⟨C, hC, h⟩ := iid_transfer uniformTime
  refine ⟨fun k => C * Tube.momentBound 50 (rareFactor β) k, ?_⟩
  intro f g hD n hn a b ε μ ha hb hab hhalf he he' hr hεμ hμ1 S hS
  have := hD.prob
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  obtain ⟨Q, hQ, hQ1, hmom, hall⟩ := local_rare hmesh
    (fun _ _ ht => windowJumps_mem hb ht) (windowRecord_measurable hmesh)
    (windowField_count a b) (windowField_cells a b) (windowRecord_indep n a hb) hβ hβ' hεμ hμ1 hS
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  -- first the sample from the linear density, for which the transfer is available
  let Q' : (Fin n → ℝ) → ℝ := fun x => Q (sampleTimes n x)
  have hQ' : Measurable Q' := hQ.comp (measurable_sampleTimes _)
  have hmom' (k : ℕ) : Integrable (fun x => Q' x ^ k) (iidLaw linearLaw n) ∧
      (∫ x, Q' x ^ k ∂iidLaw linearLaw n) ≤ C * Tube.momentBound 50 (rareFactor β) k := by
    obtain ⟨hi, hb', hiL⟩ := hmom k
    have h0 (w) : 0 ≤ Q w ^ k := pow_nonneg (zero_le_one.trans (hQ1 w)) k
    obtain ⟨hi', hk'⟩ := (h n hn).2 (fun w => Q w ^ k) (countIn A) (countIn Aᶜ) _
      (hQ.pow_const k) hi h0 (measurable_countIn hA)
      (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
      (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hiL
    have hm := (hQ.pow_const k).aestronglyMeasurable (μ := (iidLaw linearLaw n).map (sampleTimes n))
    have hm' := (hQ.pow_const k).aestronglyMeasurable (μ := (iidLaw uniformTime n).map (draw n))
    constructor
    · have hi'' : Integrable (fun w => Q w ^ k) ((iidLaw linearLaw n).map (sampleTimes n)) := by
        rw [sampleTimes_law, integrable_map_measure hm' (measurable_draw _).aemeasurable]
        exact hi'
      exact hi''.comp_measurable (measurable_sampleTimes n)
    · change (∫ x, Q (sampleTimes n x) ^ k ∂iidLaw linearLaw n) ≤ _
      rw [← integral_map (measurable_sampleTimes n).aemeasurable hm,
        sampleTimes_law, integral_map (measurable_draw _).aemeasurable hm']
      exact hk'.trans (mul_le_mul_of_nonneg_left hb' (zero_le_one.trans hC))
  have hall' := ae_sampleTimes hn hall
  -- then a general density, by recoding the observations
  have hp := hD.recode_law n
  refine ⟨Q' ∘ recode f, hQ'.comp hp.measurable, fun X => hQ1 _, fun k => ⟨?_, ?_⟩, ?_⟩
  · exact hp.integrable_comp_of_integrable (hmom' k).1
  · refine le_of_eq_of_le ?_ (hmom' k).2
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (hQ'.pow_const k).aestronglyMeasurable]
    rfl
  · filter_upwards [hp.quasiMeasurePreserving.ae hall', hD.reg n] with X hX hr u hu d hd
    rw [recode_times hr] at hX
    refine (hX u hu d hd).trans_eq ?_
    change _ = Q (sampleTimes n (recode f X)) * d * μ^β
    rw [recode_times hr]

end OracleCount.GridH1
