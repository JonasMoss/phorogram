module
public import Penalised.FastCombMix
import Mathlib.Tactic

/-! A common independent comparison path transfers a crossing estimate from independent bridge redraws to an arbitrary coupling. No regular conditional probability is needed. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombTransfer
open Real Set MeasureTheory ProbabilityTheory RefreshNormal PressureGaussian CombSpace CombMix
open scoped Classical

variable {m q : ℕ} {d l r δ : ℝ} {v : Vec m} {S : Set (Vec m × Vec m)}

theorem reverse (hs : MeasurableSet S) (hv : PressureGaussian.energy v = 1)
    (hp : proj m q d l r v = 0) (hd : 0 ≤ δ)
    (h : ∀ a, (trial m).real (duo q d l r v a ⁻¹' S) ≤ δ) :
    ((gaussian m).prod (gaussian m)).real (link q d l r ⁻¹' (Prod.swap ⁻¹' S)) ≤ δ := by
  refine average q d l r v (hs.preimage measurable_swap) hv hp hd ?_
  intro a
  have swap : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Prod.swap : Vec m × Vec m → _))
      (trial m) (trial m) := (MeasurePreserving.id normal).prod Measure.measurePreserving_swap
  have hm : Measurable (duo q d l r v a) := by
    have hi := (proj m q d l r).continuous_of_finiteDimensional.measurable
    unfold duo CombMix.draw
    fun_prop
  exact (swap.measureReal_preimage (hs.preimage hm).nullMeasurableSet).trans_le (h a)

def cross (f : Vec m → ℝ) := {p : Vec m × Vec m | 0 ≤ f p.1 ∧ f p.2 ≤ 0}

theorem measurable_cross {f : Vec m → ℝ} (hf : Measurable f) : MeasurableSet (cross f) :=
  (measurableSet_le measurable_const (hf.comp measurable_fst)).inter
    (measurableSet_le (hf.comp measurable_snd) measurable_const)

theorem same {z z' : Vec m} (h : CombFine.Local q d l r (z-z')) (a : Vec m) :
    CombRedraw.replace m q d l r (z,a) = CombRedraw.replace m q d l r (z',a) := by
  have he := fixed h
  rw [map_sub] at he
  change z - proj m q d l r z + _ = z' - proj m q d l r z' + _
  have h₁ := congrArg (fun u => u - proj m q d l r z + proj m q d l r a)
    (sub_eq_iff_eq_add.mp he.symm)
  exact h₁.trans (by dsimp; abel)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → Vec m} {E : Set Ω} {f : Vec m → ℝ}

theorem coupled (hx : MeasurePreserving X μ (gaussian m)) (hy : MeasurePreserving Y μ (gaussian m))
    (hf : Measurable f) (hv : PressureGaussian.energy v = 1)
    (hp : proj m q d l r v = 0) (hd : 0 ≤ δ)
    (h : ∀ a, (trial m).real (duo q d l r v a ⁻¹' cross f) ≤ δ)
    (he : ∀ ω ∈ E, CombFine.Local q d l r (X ω-Y ω) ∧ 0 ≤ f (X ω) ∧ f (Y ω) ≤ 0) :
    μ.real E ≤ 2*δ := by
  let U := link q d l r ⁻¹' cross f
  let V := link q d l r ⁻¹' (Prod.swap ⁻¹' cross f)
  let γ := gaussian m
  have hs := measurable_cross hf
  have hx' := hx.prod (MeasurePreserving.id γ)
  have hy' := hy.prod (MeasurePreserving.id γ)
  have hx₁ : (μ.prod γ).real (Prod.map X id ⁻¹' U) ≤ δ :=
    (hx'.measureReal_preimage (hs.preimage (link_meas q d l r)).nullMeasurableSet).trans_le
      (average q d l r v hs hv hp hd h)
  have hy₁ : (μ.prod γ).real (Prod.map Y id ⁻¹' V) ≤ δ :=
    (hy'.measureReal_preimage ((hs.preimage measurable_swap).preimage
      (link_meas q d l r)).nullMeasurableSet).trans_le (reverse hs hv hp hd h)
  have incl : E ×ˢ (univ : Set (Vec m)) ⊆ (Prod.map X id ⁻¹' U) ∪ (Prod.map Y id ⁻¹' V) := by
    rintro ⟨ω,a⟩ ⟨hω,_⟩
    obtain ⟨hl,ha,hb⟩ := he ω hω
    rcases le_total (f (CombRedraw.replace m q d l r (X ω,a))) 0 with h'|h'
    · exact Or.inl ⟨ha,h'⟩
    rw [same hl a] at h'
    exact Or.inr ⟨h',hb⟩
  have ht := (measureReal_mono (μ := μ.prod γ) incl).trans
    ((measureReal_union_le _ _).trans (add_le_add hx₁ hy₁))
  simpa only [measureReal_prod_prod,probReal_univ,mul_one,two_mul] using ht

end OracleCount.Penalised.Extreme.Fast.CombTransfer
