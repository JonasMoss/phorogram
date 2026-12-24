module

public import HaarRisk.GaussianMax
public import HaarRisk.CountableNoise
import Mathlib.Tactic

/-! # Simultaneous noise bounds for all real endpoints

Take a countable dense subset inside the admissible configurations of every
finite size. This keeps the same width bounds even when both are active.
For continuous paths the simultaneous bound extends by closedness. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.HaarRisk
namespace ContinuousMax

private abbrev Config (s b : ℝ) (n : ℕ) :=
  {p : Fin n → ℝ × ℝ // Function.Injective p ∧ Separated (Finset.univ.image p) ∧
    ∀ e ∈ Finset.univ.image p, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ s ≤ e.2-e.1 ∧ e.2-e.1 ≤ b}

variable {s b : ℝ} {n : ℕ}

private def family (p : Config s b n) : Bins := Finset.univ.image p.val

private theorem continuous_sum {B : ℝ → ℝ} (hc : ContinuousOn B (Icc 0 1)) (hs : 0 < s) :
    Continuous (fun p : Config s b n => noiseSum B (family p)) := by
  have eq (p : Config s b n) : noiseSum B (family p) =
      ∑ i, (B (p.val i).2-B (p.val i).1)^2/((p.val i).2-(p.val i).1) :=
    Finset.sum_image p.property.1.injOn
  simp_rw [eq]
  refine continuous_finsetSum _ fun i _ => ?_
  have hp : Continuous (fun p : Config s b n => p.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  have hw (p : Config s b n) :=
    p.property.2.2 (p.val i) (Finset.mem_image_of_mem p.val (Finset.mem_univ i))
  have h₁ : Continuous (fun p : Config s b n => B (p.val i).1) :=
    hc.comp_continuous hp.fst fun p => ⟨(hw p).1,by linarith [(hw p).2.1,(hw p).2.2.1]⟩
  have h₂ : Continuous (fun p : Config s b n => B (p.val i).2) :=
    hc.comp_continuous hp.snd fun p => ⟨by linarith [(hw p).1,(hw p).2.2.1],(hw p).2.1⟩
  exact ((h₂.sub h₁).pow 2).div (hp.snd.sub hp.fst) fun p => (hs.trans_le (hw p).2.2.1).ne'

private theorem enumerate (J : Bins) (hsep : Separated J)
    (hw : ∀ e ∈ J, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ s ≤ e.2-e.1 ∧ e.2-e.1 ≤ b) :
    ∃ p : Config s b J.card, family p = J := by
  let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let p := fun i => (e i).val
  have hp : Finset.univ.image p = J := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  exact ⟨⟨p,Subtype.val_injective.comp e.injective,hp.symm ▸ hsep,
    by rw [hp]; exact hw⟩,hp⟩

end ContinuousMax
open ContinuousMax

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
    {s b K : ℝ} {A : ℝ → ℝ}

public theorem continuous_noise (h : ∀ P : Bins, NoiseBound μ X P s b K)
    (hX : ∀ t, Measurable (X t)) (hK : 0 ≤ K) (hs : 0 < s)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 1)) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω, 0 ≤ Z ω) ∧ (∫ ω, Z ω ∂μ) ≤ K ∧
      ∀ᵐ ω ∂μ, ∀ J : Bins, Separated J →
        (∀ e ∈ J, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ s ≤ e.2-e.1 ∧ e.2-e.1 ≤ b) →
        noiseSum (fun t => X t ω) J ≤ Z ω := by
  choose S hS hd using fun n => TopologicalSpace.exists_countable_dense (Config s b n)
  have (n : ℕ) : Countable (S n) := (hS n).to_subtype
  let J := fun i : Σ n : ℕ, ↥(S n) => family i.2.val
  obtain ⟨Z,hZ,hZ0,hZK,hb⟩ := countable_noise h hX hK J
    (fun i => i.2.val.property.2.1) (fun i => i.2.val.property.2.2)
  refine ⟨Z,hZ,hZ0,hZK,?_⟩
  filter_upwards [hc,hb] with ω hω hω'
  intro B hsep hw
  obtain ⟨p,hp⟩ := enumerate B hsep hw
  rw [← hp]
  have hcl : IsClosed {q : Config s b B.card | noiseSum (fun t => X t ω) (family q) ≤ Z ω} :=
    isClosed_le (continuous_sum hω hs) continuous_const
  exact (closure_minimal (fun q hq => hω' ⟨B.card,⟨q,hq⟩⟩) hcl) (hd B.card p)

public theorem gaussian_maximal_continuous (h : GaussianClock μ X A) (hs : 0 < s)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 1)) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω, 0 ≤ Z ω) ∧
      (∫ ω, Z ω ∂μ) ≤ 48/s*(A 1-A 0) ∧
      ∀ᵐ ω ∂μ, ∀ J : Bins, Separated J →
        (∀ e ∈ J, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ s ≤ e.2-e.1 ∧ e.2-e.1 ≤ 2*s) →
        noiseSum (fun t => X t ω) J ≤ Z ω := by
  have hA : A 0 ≤ A 1 := h.control.mono (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  exact continuous_noise (fun P => gaussian_maximal h P hs) h.measurable
    (mul_nonneg (by positivity) (sub_nonneg.mpr hA)) hs hc

public theorem gaussian_maximal_above_continuous (h : GaussianClock μ X A) (hs : 0 < s)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 1)) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω, 0 ≤ Z ω) ∧
      (∫ ω, Z ω ∂μ) ≤ 96/s*(A 1-A 0) ∧
      ∀ᵐ ω ∂μ, ∀ J : Bins, Separated J →
        (∀ e ∈ J, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ s ≤ e.2-e.1 ∧ e.2-e.1 ≤ 1) →
        noiseSum (fun t => X t ω) J ≤ Z ω := by
  have hA : A 0 ≤ A 1 := h.control.mono (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  exact continuous_noise (fun P => gaussian_maximal_above h P hs) h.measurable
    (mul_nonneg (by positivity) (sub_nonneg.mpr hA)) hs hc

end OracleCount.HaarRisk
