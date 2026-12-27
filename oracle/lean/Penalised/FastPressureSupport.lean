module
public import Penalised.FastPressureValue
import Mathlib.Tactic

/-! One-unit optimality sandwiches the expected long loss between two finite pressure differences. Only the original estimator is evaluated. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureSupport
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedFamily PressureValue MarkedSplit AttainedPrice AttainedInfimum MarkedResponse
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

def V (α γ : ℝ) (f : ℝ → ℝ) (N : ℕ → ℕ) (W h L z : ℕ → ℝ) (v : ℝ) (i : ℕ) :=
  pressure α γ f (N i) (W i) (h i) (L i) (z i) v

def changeAt (α γ : ℝ) (f : ℝ → ℝ) (N : ℕ → ℕ) (W h L z : ℕ → ℝ) (v : ℝ) (i : ℕ) :=
  V α γ f N W h L z v i - V α γ f N W h L z 0 i

theorem support (r : Row N L h W z f α fit) (hf : H1Density f)
    (P : Conditions f D S b U) (hg : 0 ≤ γ) :
    ∀ᶠ i in atTop, ∀ v : ℝ, 0 ≤ changeAt α γ f N W h L z v i +
      v * MarkedSplit.long γ f (fit i) (h i) (L i) + h i := by
  have := hf.prob
  filter_upwards [bounds r.reg hf P r.power hg,LocateExpected.integrable r hf P hg,
    r.reg.pos,r.near] with i hb hi hh he v
  obtain ⟨X,hX⟩ := he.exists
  obtain ⟨e,he',_⟩ := hX.valid.1.covers 0 ⟨le_rfl,zero_lt_one⟩
  have hu : W i ≤ 1 := by
    obtain ⟨h₁,_,h₂⟩ := hX.valid.1.proper _ he'
    linarith [hX.valid.2 _ he']
  have hi' (v : ℝ) := PressureValue.integrable (μ := data f (N i)) hf.dens.cont hg hu (hb (z i) v)
  have hc : Integrable (fun X => PressureValue.charge γ f (h i) (L i) X (fit i X)) (data f (N i)) :=
    (hi _).const_mul _
  have hs := integral_mono_ae (hi' 0)
    (((hi' v).add (hc.const_mul v)).add (integrable_const (h i)))
    (he.mono fun X hx => support_point X hh.le (hb (z i) v) hx)
  rw [integral_add' ((hi' v).add (hc.const_mul v)) (integrable_const (h i)),
    integral_add' (hi' v) (hc.const_mul v),integral_const,probReal_univ,one_smul] at hs
  unfold changeAt V pressure MarkedSplit.long
  rw [integral_const_mul] at hs
  unfold PressureValue.charge at hs
  rw [integral_const_mul] at hs
  linarith only [hs]

end OracleCount.Penalised.Extreme.Fast.PressureSupport
