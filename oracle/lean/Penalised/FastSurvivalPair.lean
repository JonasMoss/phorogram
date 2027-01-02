module
public import Penalised.FastSurvivalTail
import Mathlib.Tactic

/-! Joint pruning bounds using independent exterior and interior tests. The two interior spans may meet at an endpoint. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalPair
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalEvents SurvivalTail
open scoped Classical

structure Barrier where
  h : ℝ
  n : ℕ
  u : ℝ
  b : ℝ
  A : ℝ
  B : ℝ
  mesh : 0 < h
  steps : 0 < n
  slope : 0 ≤ b
  intercept : 0 ≤ A
  small : u ≤ A * √h
  drift : b * √(n*h) ≤ B

variable (P : Barrier) {x y : ℝ} {r s : ℕ}

def Barrier.K := factor P.A P.B

theorem Barrier.one : 1 ≤ P.K :=
  factor_ge_one P.intercept ((mul_nonneg P.slope (sqrt_nonneg _)).trans P.drift)

theorem Barrier.pos : 0 < P.K := zero_lt_one.trans_le P.one

def Barrier.test (x : ℝ) (r s : ℕ) :=
  left x P.h r P.u P.b ∩ right x P.h s P.u P.b

def Barrier.node (x : ℝ) := P.test x P.n P.n

theorem Barrier.span (x : ℝ) (r s : ℕ) :
    onSpan (x-r*P.h) (x+s*P.h) (P.test x r s) := by
  have := P.mesh
  exact ((span_left P.mesh.le).extend le_rfl (le_add_of_nonneg_right (by positivity))).inter
    ((span_right P.mesh.le).extend (sub_le_self _ (by positivity)) le_rfl)

theorem Barrier.meas (x : ℝ) : MeasurableSet (P.node x) := (P.span _ _ _).meas

theorem Barrier.truncate (hr : r ≤ P.n) (hs : s ≤ P.n) : P.node x ⊆ P.test x r s :=
  fun _ hw => ⟨fun i hi => hw.1 i (hi.trans hr),fun i hi => hw.2 i (hi.trans hs)⟩

theorem Barrier.short (hr : r ≤ P.n) : P.b * √(r*P.h) ≤ P.B :=
  (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) P.mesh.le)) P.slope).trans P.drift

theorem Barrier.estimate (hx : r*P.h ≤ x) (hr : 0 < r) (hs : 0 < s)
    (hrn : r ≤ P.n) (hsn : s ≤ P.n) :
    wiener.real (P.test x r s) ≤ P.K^2 / (√r * √s) := by
  have hx' := (mul_nonneg (Nat.cast_nonneg _) P.mesh.le).trans hx
  rw [Barrier.test,SurvivalEvents.split (span_left P.mesh.le) (span_right P.mesh.le)
    (sub_nonneg.mpr hx) hx' le_rfl,le_div_iff₀ (by positivity)]
  have hl := left_bound hx hr P.mesh P.intercept P.slope P.small (P.short hrn)
  have hu := right_bound hx' P.mesh P.intercept P.slope P.small (P.short hsn)
  rw [mul_comm, mul_mul_mul_comm, sq]
  exact mul_le_mul hl hu (mul_nonneg (sqrt_nonneg _) measureReal_nonneg) P.pos.le

theorem Barrier.single (hx : P.n*P.h ≤ x) :
    wiener.real (P.node x) ≤ P.K^2 / P.n := by
  simpa only [Barrier.node, Real.mul_self_sqrt (Nat.cast_nonneg _)] using
    P.estimate hx P.steps P.steps le_rfl le_rfl

theorem Barrier.pair (hx : P.n*P.h ≤ x) (hr : 0 < r) (hrn : r ≤ P.n)
    (hxy : x + r*P.h ≤ y - r*P.h) :
    wiener.real (P.node x ∩ P.node y) ≤ P.K^4 / (P.n * (r:ℝ)) := by
  have hm := P.mesh
  have hn := P.steps
  have hx0 := (mul_nonneg (Nat.cast_nonneg _) hm.le).trans hx
  have hy : 0 ≤ y - r*P.h := (show 0 ≤ x+r*P.h by positivity).trans hxy
  refine (measureReal_mono (inter_subset_inter (P.truncate le_rfl hrn)
    (P.truncate hrn le_rfl))).trans ?_
  rw [SurvivalEvents.split (P.span _ _ _) (P.span _ _ _) (sub_nonneg.mpr hx) hy hxy]
  refine (mul_le_mul (P.estimate hx hn hr le_rfl hrn)
    (P.estimate (sub_nonneg.mp hy) hr hn hrn le_rfl) measureReal_nonneg (by positivity)).trans_eq ?_
  rw [div_mul_div_comm,mul_comm (√r) (√P.n),← sq (√P.n*√r), mul_pow, sq_sqrt (Nat.cast_nonneg _),
    sq_sqrt (Nat.cast_nonneg _)]
  ring

end OracleCount.Penalised.Extreme.Fast.SurvivalPair
