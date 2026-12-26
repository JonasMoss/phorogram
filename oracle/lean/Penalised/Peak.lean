module
public import Penalised.Marked
import Mathlib.Tactic

/-! A measurable event on a single 12-unit block. The witness is a time
in a compact interval, so projection preserves closedness. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

abbrev Clock := Icc (0:ℝ) 12

def Peak (M ε r : ℝ) (b : Block) (τ : Clock) : Prop :=
  |(τ:ℝ)-6| ≤ r ∧
  (∀ x : Clock, |b x / M - tent 6 x| ≤ ε) ∧
  ∀ x : Clock, |(x:ℝ)-6| ≤ r → |(τ:ℝ)-x|/2 ≤ b τ / M - b x / M

def peakEvent (M ε r : ℝ) : Set Block := {b | ∃ τ, Peak M ε r b τ}

theorem peak_closed (M ε r : ℝ) : IsClosed (peakEvent M ε r) := by
  let K : Set (Block × Clock) := {z | Peak M ε r z.1 z.2}
  have h : IsClosed K := by
    unfold K Peak
    simp only [ofPred_and,ofPred_forall]
    refine (isClosed_le (by fun_prop) continuous_const).inter (IsClosed.inter
      (isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)))
  have he : peakEvent M ε r = Prod.fst '' K := by
    ext b
    simp [peakEvent,K]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ h

/-- Scale chosen so the rescaled quadratic drift is tiny throughout the block. -/
def SmallDrift (θ M ε : ℝ) : Prop := 0 < M ∧ ε ≤ 1/64 ∧ |θ| ≤ M * ε / 144

theorem SmallDrift.bound {θ M ε q : ℝ} (h : SmallDrift θ M ε) (hq : |q| ≤ 1/4) :
    |θ/(1-q)/(2*M)| ≤ ε/144 := by
  obtain ⟨hm,_,ht⟩ := h
  have he : 0 ≤ ε := by nlinarith [abs_nonneg θ]
  have hd : 3/4 ≤ 1-q := by linarith [(abs_le.mp hq).2]
  rw [abs_div,abs_div,abs_of_pos (by linarith : 0 < 1-q),
    abs_of_pos (by positivity : 0 < 2*M),div_le_iff₀ (by positivity : 0 < 2*M),
    div_le_iff₀ (by linarith : 0 < 1-q)]
  nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hm.le he)]

theorem Peak.drift {M ε r : ℝ} {b : Block} {τ : Clock} (h : Peak M ε r b τ)
    {k : ℝ} (hk : |k| ≤ ε/144) (he : ε ≤ 1/64) (x : Clock) :
    |b x / M + k*(x:ℝ)^2 - tent 6 x| ≤ 2*ε ∧
    (|(x:ℝ)-6| ≤ r → |(τ:ℝ)-x|/3 ≤
      b τ / M + k*(τ:ℝ)^2 - (b x / M + k*(x:ℝ)^2)) := by
  have hx := x.property
  have ht := τ.property
  constructor
  · have hd : |k*(x:ℝ)^2| ≤ ε := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (x:ℝ))]
      have hu : (x:ℝ)^2 ≤ 144 := by nlinarith [hx.1,hx.2]
      nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg k)]
    exact abs_le.mpr (by constructor <;>
      linarith [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp (h.2.1 x)).1,(abs_le.mp (h.2.1 x)).2])
  · intro hr
    have ha : |(τ:ℝ)+x| ≤ 24 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2,hx.1,hx.2])
    have hb : |k*((τ:ℝ)+x)| ≤ 1/6 := by
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg k)]
    have hc : |k*((τ:ℝ)+x)*((τ:ℝ)-x)| ≤ 1/6*|(τ:ℝ)-x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    nlinarith [(abs_le.mp hc).1,h.2.2 x hr]

end OracleCount.Penalised.Local
