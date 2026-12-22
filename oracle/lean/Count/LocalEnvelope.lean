module

public import Count.JointTube
public import Count.Condition

/-! A tube envelope measurable with respect to the local data. Working on
the smaller σ-algebra keeps the envelope and the local count jointly
independent of the count in the complement. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic

noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω α : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ} {τ : Ω → Finset ℝ}

omit [IsProbabilityMeasure P] in
private lemma map_trim_eq (hle : m ≤ mΩ)
    {f : Ω → α} (hf : Measurable[m] f) :
    @Measure.map _ _ m _ f (P.trim hle) = P.map f := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.map_apply (hf.mono hle le_rfl) hs,
    trim_measurableSet_eq hle (hf hs)]

private lemma prob_trim (hle : m ≤ mΩ) :
    IsProbabilityMeasure (P.trim hle) := by
  constructor
  rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ m), measure_univ]

/-- Passing to a sub-σ-algebra that observes all mesh counts preserves
their joint laws. The range condition on jump times is pointwise. -/
theorem MeshLaws.trim (h : MeshLaws P ε τ) (hle : m ≤ mΩ)
    (ht : ∀ w, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1)
    (hc : ∀ n k, k < n → Measurable[m] (cellData τ n k)) :
    @MeshLaws Ω m (P.trim hle) ε τ := by
  have hprob := prob_trim (P := P) hle
  refine @MeshLaws.mk Ω m _ _ _ h.positive h.small hc ?_ ?_ (ae_of_all _ ht)
  · intro n k hk
    rw [map_trim_eq hle (hc n k hk), h.law n k hk]
  · intro n
    let X := fun k : Fin n => cellData τ n k.val
    have hx : ∀ k, Measurable[m] (X k) := fun k => hc n k k.isLt
    have hx' : ∀ k, Measurable[mΩ] (X k) := fun k => h.measurable n k k.isLt
    have hp : Measurable[m] (fun w k => X k w) := @Measurable.of_eval _ _ _ m _ _ hx
    have hi := (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hx' k).aemeasurable)).mp
      (h.independent n)
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hx k).aemeasurable)).mpr
    rw [map_trim_eq hle hp, hi]
    simp_rw [map_trim_eq hle (hx _)]

/-- A local choice of the fourth-moment envelope is jointly independent of
the complement count along with every local count K. -/
theorem local_envelope {R : Ω → α} {K L : Ω → ℕ} (h : MeshLaws P ε τ)
    (ht : ∀ w, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1)
    (hm : Measurable R)
    (hk : Measurable[MeasurableSpace.comap R inferInstance] K)
    (hc : ∀ n k, k < n →
      Measurable[MeasurableSpace.comap R inferInstance] (cellData τ n k))
    (hi : IndepFun R L P) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 1 ≤ Q w) ∧
      Integrable (fun w => Q w ^ 4) P ∧
      (∫ w, Q w ^ 4 ∂P) ≤ Tube.momentBound 12 tubeFactor 4 ∧
      IndepFun (fun w => (Q w ^ 4, K w)) L P ∧
      ∀ᵐ w ∂P, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        tubeMass ε (τ w) u a ≤ Q w * a := by
  have hprob := prob_trim (P := P) hm.comap_le
  obtain ⟨Q, hQ, h1, hmom, hs⟩ := @MeshLaws.tube_envelope Ω (MeasurableSpace.comap R inferInstance) (P.trim hm.comap_le)
    hprob ε τ (h.trim hm.comap_le ht hc)
  obtain ⟨hint, h4⟩ := hmom 4
  have hpow := hQ.pow_const 4
  refine ⟨Q, hQ.mono hm.comap_le le_rfl, h1, integrable_of_integrable_trim hm.comap_le hint,
    ?_, ?_, ae_of_ae_trim hm.comap_le hs⟩
  · exact (integral_trim hm.comap_le hpow.stronglyMeasurable).trans_le h4
  · exact indep_of_indep_of_le_left hi (hpow.prodMk hk).comap_le

end OracleCount
