module

public import LineRisk.Couple

/-! # A coupling of two laws that agree on a window

μ on [o+Ws,o+Wt) is the image of ν on [s,t) under y ↦ o + W y. An observation from μ in the window
is moved, and one outside is replaced by an independent draw from ν outside [s,t). The result is a
sample from ν with the same counts in the window. `LineRisk.exists_couple` is the case where μ has a
density in H¹(ℝ). Here the laws are arbitrary. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open LineRisk SharpRisk
variable {μ ν : Measure ℝ} {o W s t : ℝ} {n : ℕ}

/-- The laws agree on the window. -/
def Agree (μ ν : Measure ℝ) (o W s t : ℝ) : Prop := ∀ E, MeasurableSet E →
  μ (Ico (o+W*s) (o+W*t) ∩ (fun x => (x-o)/W) ⁻¹' E) = ν (Ico s t ∩ E)

/-- The law of the replacements. -/
theorem exists_outside (ν : Measure ℝ) [IsProbabilityMeasure ν] (hs : ∃ v, v ∉ Ico s t) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ v ∂ρ, v ∉ Ico s t) ∧
      ∀ E, MeasurableSet E → ν (Ico s t)ᶜ * ρ E = ν ((Ico s t)ᶜ ∩ E) := by
  have ht : MeasurableSet (Ico s t)ᶜ := measurableSet_Ico.compl
  by_cases h0 : ν (Ico s t)ᶜ = 0
  · obtain ⟨v, hv⟩ := hs
    refine ⟨Measure.dirac v, inferInstance, ?_, fun E _ => ?_⟩
    · rw [ae_dirac_eq]; exact hv
    · rw [h0, zero_mul, measure_inter_null_of_null_left _ h0]
  · refine ⟨ν[|(Ico s t)ᶜ], cond_isProbabilityMeasure h0, ae_cond_mem ht, fun E _ => ?_⟩
    rw [mul_comm, cond_mul_eq_inter ht]

open scoped Classical in
/-- One observation: moved if it is in the window, replaced otherwise. -/
def moveOne (o W s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ Ico (o+W*s) (o+W*t) then (p.1-o)/W else p.2

theorem moveOne_measurable (o W s t : ℝ) : Measurable (moveOne o W s t) := by
  unfold moveOne
  exact Measurable.ite (measurable_fst measurableSet_Ico) (by fun_prop) measurable_snd

theorem moveOne_law [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : Agree μ ν o W s t)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ E, MeasurableSet E → ν (Ico s t)ᶜ * ρ E = ν ((Ico s t)ᶜ ∩ E)) :
    MeasurePreserving (moveOne o W s t) (μ.prod ρ) ν := by
  refine ⟨moveOne_measurable o W s t, Measure.ext fun E hE => ?_⟩
  set A := Ico (o+W*s) (o+W*t) with hA
  have hs : MeasurableSet A := measurableSet_Ico
  have ht : MeasurableSet (Ico s t) := measurableSet_Ico
  have h1 : moveOne o W s t ⁻¹' E = ((A ∩ (fun x => (x-o)/W) ⁻¹' E) ×ˢ univ) ∪ (Aᶜ ×ˢ E) := by
    ext ⟨x, v⟩
    by_cases hx : x ∈ A <;> simp [moveOne, hx, ← hA]
  have h2 : Disjoint ((A ∩ (fun x => (x-o)/W) ⁻¹' E) ×ˢ (univ : Set ℝ)) (Aᶜ ×ˢ E) :=
    disjoint_left.mpr fun p hp hq => hq.1 hp.1.1
  have h3 : μ A = ν (Ico s t) := by simpa using h univ MeasurableSet.univ
  rw [Measure.map_apply (moveOne_measurable o W s t) hE, h1,
    measure_union h2 (hs.compl.prod hE), Measure.prod_prod, Measure.prod_prod, measure_univ,
    mul_one, h E hE, prob_compl_eq_one_sub hs, h3, ← prob_compl_eq_one_sub ht, hρ E hE,
    inter_comm, inter_comm _ E, ← sdiff_eq, measure_inter_add_sdiff _ ht]

/-- **Coupling.** V are the replacements. For almost every V and every X the counts of X and of the
image agree in the window. -/
theorem exists_move [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hW : 0 < W)
    (h : Agree μ ν o W s t) (n : ℕ) :
    ∃ (Q : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure Q)
      (Φ : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ),
      MeasurePreserving Φ ((sampleLaw n μ).prod Q) (iidLaw ν n) ∧
      ∀ᵐ V ∂Q, ∀ X l r, s ≤ l → r ≤ t →
        sampleMass (Φ (X, V)) l r = sampleMass X (o+W*l) (o+W*r) := by
  obtain ⟨ρ, hρ, hout, hE⟩ := exists_outside ν (s := s) (t := t) ⟨t, fun h => lt_irrefl _ h.2⟩
  refine ⟨sampleLaw n ρ, by unfold sampleLaw; infer_instance,
    fun p i => moveOne o W s t (p.1 i, p.2 i), ?_, ?_⟩
  · have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => μ)
      (fun _ => ρ)).symm
    exact (measurePreserving_pi (fun _ : Fin n => μ.prod ρ) (fun _ => ν)
      fun _ => moveOne_law h hE).comp h1
  · have h1 : ∀ᵐ V ∂sampleLaw n ρ, ∀ i, V i ∉ Ico s t := ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => ρ) i).quasiMeasurePreserving.ae hout
    filter_upwards [h1] with V hV X l r hl hr
    rw [sampleMass_card, sampleMass_card]
    congr 2
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    have h2 (l r : ℝ) : (X i-o)/W ∈ Ico l r ↔ X i ∈ Ico (o+W*l) (o+W*r) := by
      rw [mem_Ico, mem_Ico, le_div_iff₀ hW, div_lt_iff₀ hW]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hx : X i ∈ Ico (o+W*s) (o+W*t)
    · simp only [moveOne, hx, ite_true]; exact h2 l r
    · simp only [moveOne, hx, ite_false]
      refine ⟨fun h => absurd ⟨hl.trans h.1, h.2.trans_le hr⟩ (hV i), fun h => absurd ?_ hx⟩
      have h3 := (h2 l r).mpr h
      exact (h2 s t).mp ⟨hl.trans h3.1, h3.2.trans_le hr⟩

end OracleCount.HalfRisk
