module

public import Penalised.FastModulus
public import HaarRisk.PaperKmt
import Mathlib.Tactic

/-! A single KMT envelope controls all half-open bins, including bins chosen
after inspecting the sample. Rightmost quantiles preserve strict-left counts
even when the density vanishes on an interval. -/
open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast

/-- The error is in raw count units. The bridge runs on probability time. -/
def IntervalKMT (C c : ℝ) : Prop :=
  ∀ {f g : ℝ → ℝ}, Dens f g → ∀ n : ℕ, 0 < n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → Fin n → ℝ) (B : ℝ → Ω → ℝ) (D : Ω → ℝ),
      MeasurePreserving X μ (iidLaw (densLaw f) n) ∧ HaarRisk.StandardBridge μ B ∧
      Measurable D ∧ (∀ ω, 0 ≤ D ω) ∧
      (∀ᵐ ω ∂μ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        |centered (densLaw f) (X ω) a b - √(n:ℝ)*(B (prim f b) ω - B (prim f a) ω)| ≤ 2*D ω) ∧
      (∀ x : ℝ, 0 ≤ x → μ.real {ω | C * log n + x < D ω} ≤ C * exp (-c*x))

theorem intervalKMT_of_uniform {C c : ℝ} (hk : HaarRisk.UniformKMT C c) :
    IntervalKMT C c := by
  intro f g hf n hn
  obtain ⟨Ω, m, μ, hμ, U, B, D, hU, hB, hm, hp, hd, ht⟩ := hk n hn
  have h1 : H1Density f := by
    obtain ⟨hac, hsq⟩ := h1_iff.mpr ⟨g, hf.int 0 1, hf.sq 0 1,
      fun x _ => by rw [← hf.ftc]; ring⟩
    exact ⟨hac, hsq, fun x _ => hf.nonneg x, hf.mass⟩
  refine ⟨Ω, m, μ, hμ, fun ω => HaarRisk.quantSample f (U ω), B, D,
    (HaarRisk.quantSample_law h1 n).comp hU, hB, hm, hp, ?_, ht⟩
  filter_upwards [hd, hU.quasiMeasurePreserving.ae (HaarRisk.uniformTime_mem n)] with ω hw hu
  have point (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      |(n:ℝ)*(leftCDF (HaarRisk.quantSample f (U ω)) x - prim f x) -
        √(n:ℝ)*B (prim f x) ω| ≤ D ω := by
    have he : prim (ext f) x = prim f x := by
      refine intervalIntegral.integral_congr fun t ht => ext_eq ?_
      rw [uIcc_of_le hx.1] at ht
      exact ⟨ht.1, ht.2.trans hx.2⟩
    rw [HaarRisk.quantSample_left h1 hu hx, he]
    exact hw _ ⟨prim_zero.symm.trans_le (hf.mono hx.1), (hf.mono hx.2).trans_eq hf.prim_one⟩
  intro a b ha hab hb
  rw [centered_eq hf hn _ ha hab hb, massErr, sampleMass_eq _ hab]
  have h := (abs_sub _ _).trans (add_le_add (point b ⟨ha.trans hab, hb⟩)
    (point a ⟨ha, hab.trans hb⟩))
  convert h using 1
  · congr 1
    ring
  · ring

theorem exists_intervalKMT : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ IntervalKMT C c := by
  obtain ⟨C, c, hC, hc, hk⟩ := HaarRisk.exists_uniformKMT
  exact ⟨C, c, hC, hc, intervalKMT_of_uniform hk⟩

end OracleCount.Penalised.Extreme.Fast
