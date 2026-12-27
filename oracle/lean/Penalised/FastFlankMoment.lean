module
public import Penalised.FastFlankRefresh
import Mathlib.Tactic

/-! The second moment of the unnormalised count change pays the logarithmic bound only on actual changes. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankMoment
open Real Set MeasureTheory ProbabilityTheory Filter Topology PressureGrid PressureGaussian PressureSlope RigidityTheorem RigidityWinner RefreshNormal FlankLocal FlankTotal RefreshFrame RefreshPilot RefreshPlan RefreshGrid RefreshSupport RefreshSwap FlankGaussian FlankRefresh
open scoped Classical

variable {m : ℕ} {G : Grid m} {p t l r : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → Vec m}

def number (G : Grid m) (t : ℝ) (z : Vec m) : ℝ := (select G (t • z)).card

theorem meas (G : Grid m) (t : ℝ) : Measurable (number G t) :=
  ((winner G).obs (fun _ D => (D.card:ℝ)) (fun _ => measurable_const)).comp
    (by fun_prop)

theorem bounded (hp : 125 ≤ p) (h : Experiment G p) (t : ℝ) (z : Vec m) :
    number G t z ≤ 2*p^(40:ℝ) := by
  have hh := mul_pos (Nat.cast_pos.mpr G.size) G.pos
  have he := (abs_le.mp (rate_bound G h.full.half (t • z))).2
  rw [PressureGrid.rate,div_le_iff₀ hh] at he
  have hd := h.fine.trans (div_le_self zero_le_one (by linarith [RigidityScale.large hp]))
  refine he.trans ?_
  gcongr
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hd).trans h.dimension

theorem lp (hp : 125 ≤ p) (h : Experiment G p) (t : ℝ) (hx : Measurable X) :
    MemLp (fun ω => number G t (X ω)) 2 μ :=
  MemLp.of_bound ((meas G t).comp hx).aestronglyMeasurable (2*p^(40:ℝ))
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ number G t (X ω) from Nat.cast_nonneg _)]
      exact bounded hp h t _)

def change (G : Grid m) (t : ℝ) (X Y : Ω → Vec m) := {ω | number G t (X ω) ≠ number G t (Y ω)}

theorem second (hp : 125 ≤ p) (h : Experiment G p)
    (hx : Measurable X) (hy : Measurable Y) {E : Set Ω} (he : MeasurableSet E)
    (hr : μ.real E ≤ 2*p^(-226:ℝ))
    (hb : ∀ ω ∉ E, |number G t (X ω) - number G t (Y ω)| ≤ FlankTotal.cost p) :
    Integrable (fun ω => (number G t (X ω) - number G t (Y ω))^2) μ ∧
    (∫ ω, (number G t (X ω) - number G t (Y ω))^2 ∂μ) ≤
      8*p^(-146:ℝ) + μ.real (change G t X Y)*(FlankTotal.cost p)^2 := by
  have hd : MeasurableSet (change G t X Y) :=
    (measurableSet_eq_fun ((meas G t).comp hx) ((meas G t).comp hy)).compl
  have hi := (integrable_const (μ := μ) ((2*p^(40:ℝ))^2)).indicator he
  have hj := (integrable_const (μ := μ) ((FlankTotal.cost p)^2)).indicator hd
  have hk : Integrable (fun ω => (number G t (X ω) - number G t (Y ω))^2) μ :=
    ((lp hp h t hx).sub (lp hp h t hy)).integrable_sq
  refine ⟨hk,(integral_mono hk (hi.add hj) ?_).trans ?_⟩
  · intro ω
    simp only [Pi.add_apply]
    by_cases hx' : ω ∈ E
    · rw [indicator_of_mem hx']
      refine le_add_of_le_of_nonneg ?_ (indicator_nonneg (fun _ _ => sq_nonneg _) _)
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ?_) 2
      have hn (z) : 0 ≤ number G t z := Nat.cast_nonneg _
      constructor <;> linarith only [bounded hp h t (X ω),bounded hp h t (Y ω),hn (X ω),hn (Y ω)]
    rw [indicator_of_notMem hx',zero_add]
    by_cases hh : ω ∈ change G t X Y
    · rw [indicator_of_mem hh,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb ω hx') 2
    have hz : number G t (X ω) = number G t (Y ω) := of_not_not hh
    rw [indicator_of_notMem hh,hz,sub_self]
    norm_num
  rw [integral_add' hi hj,integral_indicator_const _ he,integral_indicator_const _ hd,
    smul_eq_mul,smul_eq_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans_eq ?_) le_rfl
  have hp' : 0 < p := by linarith
  rw [mul_pow,← rpow_mul_natCast hp'.le,
    show (40:ℝ)*(↑(2:ℕ):ℝ) = 80 by norm_num,
    show (-146:ℝ) = -226+80 by norm_num,rpow_add hp']
  ring

end OracleCount.Penalised.Extreme.Fast.FlankMoment
