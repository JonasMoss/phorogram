module

public import Count.Isometry
public import Count.Moments
public import Count.Excursion
public import Count.SignMesh

/-! Passage from predictable mesh policies to the sign integral. -/

open MeasureTheory ProbabilityTheory Filter Real Set OracleCount.Dyadic
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℝ} {τ : Ω → Finset ℝ}

omit [IsProbabilityMeasure P] in
private lemma dominated_limit {F : ℕ → Ω → ℝ} {f b : Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) P) (hb : Integrable b P)
    (hd : ∀ n, ∀ᵐ w ∂P, |F n w| ≤ b w)
    (hl : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (f w))) :
    Integrable f P ∧ Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (∫ w, f w ∂P)) := by
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,
    tendsto_integral_of_dominated_convergence b hm hb (by simpa using hd) hl⟩
  filter_upwards [hl, ae_all_iff.mpr hd] with w hw hdw
  simpa using le_of_tendsto hw.abs (Eventually.of_forall hdw)

private lemma limit_moments {F : ℕ → Ω → ℝ} {f Z : Ω → ℝ} {c : ℝ}
    (hz : Integrable Z P) (hz₂ : Integrable (fun w => Z w ^ 2) P)
    (hm : ∀ n, Measurable (F n) ∧ (∫ w, F n w ∂P) = 0 ∧ (∫ w, (F n w)^2 ∂P) ≤ 1)
    (hd : ∀ n, ∀ᵐ w ∂P, |F n w| ≤ |Z w| + c)
    (hl : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (f w))) :
    Integrable f P ∧ Integrable (fun w => f w ^ 2) P ∧
      (∫ w, f w ∂P) = 0 ∧ (∫ w, f w ^ 2 ∂P) ≤ 1 := by
  obtain ⟨hi, ht⟩ := dominated_limit (F := F) (fun n => (hm n).1.aestronglyMeasurable)
    (hz.abs.add (integrable_const c)) hd hl
  have hb : Integrable (fun w => 2*Z w^2 + 2*c^2) P :=
    (hz₂.const_mul 2).add (integrable_const _)
  have hd₂ (n : ℕ) : ∀ᵐ w ∂P, |(F n w)^2| ≤ 2*Z w^2 + 2*c^2 := by
    filter_upwards [hd n] with w hw
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (Z w)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hw 2).trans (by linarith [sq_nonneg (|Z w| - c)])
  obtain ⟨hi₂,ht₂⟩ := dominated_limit (F := fun n w => (F n w)^2)
    (f := fun w => f w ^ 2) (fun n => ((hm n).1.pow_const 2).aestronglyMeasurable)
    hb hd₂ (hl.mono fun w hw => hw.pow 2)
  exact ⟨hi,hi₂,tendsto_nhds_unique ht
    (tendsto_const_nhds.congr (fun n => (hm n).2.1.symm)),
    le_of_tendsto ht₂ (Eventually.of_forall fun n => (hm n).2.2)⟩

theorem MeshLaws.sign_moments (h : MeshLaws P ε τ) :
    let M := fun w => signIntegral ε (τ w)
    Integrable M P ∧ Integrable (fun w => M w ^ 2) P ∧
    (∫ w, M w ∂P) = 0 ∧ (∫ w, M w ^ 2 ∂P) ≤ 1 := by
  obtain ⟨hz,hz₂,_⟩ := h.end_moments
  have ha : ∀ n k, k < n → ∀ v, |signPolicy ε n k v| ≤ 1 := by
    intro n k _ v
    unfold signPolicy
    split <;> simp
  refine limit_moments (F := fun n => signMesh ε τ (n+1)) (c := 2/ε) hz hz₂ ?_
    (fun n => h.sign_bound (Nat.succ_pos n)) ?_
  · intro n
    obtain ⟨hm,_,_,h₀,h₁⟩ := h.mesh_moments ha (Nat.succ_pos n)
    exact ⟨hm,h₀,h₁⟩
  · exact h.sign_limit.mono fun _ hw => hw.comp (tendsto_add_atTop_nat 1)

/-- The reference event is chosen before any target curve. -/
theorem MeshLaws.positive_excursion (h : MeshLaws P ε τ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1/256 ≤ P.real E ∧
      ∀ w ∈ E, (∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1) ∧
        1/8 < max (preState ε (τ w) 1) 0 - signIntegral ε (τ w) := by
  obtain ⟨hz,hz₂,hz₄,ez,ez₂,ez₄⟩ := h.end_moments
  obtain ⟨hm,hm₂,em,em₂⟩ := h.sign_moments
  exact excursion_event h.interior hz hz₂ hz₄ ez ez₂ ez₄ hm hm₂ em em₂

end OracleCount
