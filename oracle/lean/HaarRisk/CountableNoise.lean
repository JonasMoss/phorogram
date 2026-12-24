module
public import HaarRisk.NoiseEnvelope
import Mathlib.Tactic

/-! A single integrable envelope for countably many competing families.
Finite subfamilies use the common bound on their pooled bins. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
    {s b K : ℝ}

theorem countable_noise {ι : Type*} [Countable ι]
    (h : ∀ P : Bins, NoiseBound μ X P s b K) (hX : ∀ t, Measurable (X t)) (hK : 0 ≤ K)
    (J : ι → Bins) (hsep : ∀ i, Separated (J i))
    (hw : ∀ i, ∀ e ∈ J i, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ s ≤ e.2-e.1 ∧ e.2-e.1 ≤ b) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω, 0 ≤ Z ω) ∧ (∫ ω, Z ω ∂μ) ≤ K ∧
      ∀ᵐ ω ∂μ, ∀ i, noiseSum (fun t => X t ω) (J i) ≤ Z ω := by
  classical
  let V (i : ι) (ω : Ω) := ENNReal.ofReal (noiseSum (fun t => X t ω) (J i))
  have hm (i : ι) : Measurable (V i) := by
    unfold V noiseSum
    fun_prop
  let F (I : Finset ι) (ω : Ω) := ⨆ i : I, V i.val ω
  have hF (I : Finset ι) : Measurable (F I) := Measurable.iSup fun i => hm i.val
  have hmono : Monotone F := by
    intro I I' hsub ω
    exact iSup_le fun i => le_iSup (fun j : I' => V j.val ω) ⟨i.val,hsub i.property⟩
  let U (ω : Ω) := ⨆ I : Finset ι, F I ω
  have hU : Measurable U := Measurable.iSup hF
  have hI : ∫⁻ ω, U ω ∂μ ≤ ENNReal.ofReal K := by
    unfold U
    rw [lintegral_iSup_directed_of_measurable hF hmono.directed_le]
    refine iSup_le fun I => ?_
    obtain ⟨Y,hY,hy,hk,hs⟩ := h (I.biUnion J)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hk)
    rw [ofReal_integral_eq_lintegral_ofReal hY (ae_of_all _ hy)]
    apply lintegral_mono
    intro ω
    apply iSup_le
    intro i
    refine ENNReal.ofReal_le_ofReal (hs ω (J i.val) ?_ (hsep i.val) (hw i.val))
    exact fun e he => Finset.mem_biUnion.mpr ⟨i.val,i.property,he⟩
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI
  have hae := ae_lt_top hU hfin
  refine ⟨fun ω => (U ω).toReal,integrable_toReal_of_lintegral_ne_top hU.aemeasurable hfin,
    fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · rw [integral_toReal hU.aemeasurable hae]
    exact (ENNReal.le_ofReal_iff_toReal_le hfin hK).mp hI
  filter_upwards [hae] with ω hω
  intro i
  apply (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp
  refine le_trans ?_ (le_iSup (fun I : Finset ι => F I ω) {i})
  exact le_iSup (fun j : (↑({i} : Finset ι)) => V j.val ω) ⟨i,by simp⟩

end OracleCount.HaarRisk
