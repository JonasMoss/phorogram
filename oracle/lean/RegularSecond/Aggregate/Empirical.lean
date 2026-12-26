module

public import RegularSecond.Aggregate.Weights

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

/-- The actual screened triangle weight before normalization. -/
def localWeight (h : ℝ → ℝ) (k : ℕ) (d : Draw) : ℝ :=
  let a := emp d h
  let b := emp d (fun x => h x ^ 2)
  let cost := N d * (2*b - (N d + 1)*a^2) / (N d - 1)
  if a * √(N d) ≥ 4 then exp (-cost/4) / k else 0

private theorem cap_cost {n a b : ℝ} (hn : 2 ≤ n) (hb : 0 ≤ b) :
    -(n * (2*b - (n+1)*a^2) / (n-1)) / 4 ≤ 1/2 + n*((1+2/(n-1))*a^2)/4 := by
  have hd : 0 < n-1 := by linarith
  field_simp
  nlinarith

theorem screened (h : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) : Admissible h (localWeight h k) := by
  constructor
  · intro d
    unfold localWeight
    dsimp only
    split <;> positivity
  intro d hn
  rw [← exp_add]
  unfold localWeight
  dsimp only
  split
  · refine (div_le_self (exp_pos _).le (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans ?_
    have hb : 0 ≤ emp d (fun x => h x ^ 2) := by
      have hN : 0 < N d := by linarith
      unfold emp
      positivity
    exact exp_le_exp.mpr (cap_cost hn hb)
  · positivity

theorem uniform_controlled (hf : UnitDensity f f') :
    Controlled f (fun d m => exp (1/2) * distance m d.X (fun _ => 1)) := by
  have hw : Admissible (fun _ => 0) (fun _ => exp (1/2)) := by
    exact ⟨fun _ => (exp_pos _).le, fun d _ => by simp [rate, emp]⟩
  have hit := controlled hf zero_feature hw
  unfold component model at hit
  simpa only [mul_zero, add_zero] using hit

theorem dictionary_controlled (hf : UnitDensity f f') (s : Finset ℕ) :
    Controlled f (fun d m => ∑ w ∈ s,
      let step := max 1 (w / 4)
      let centers := Finset.range (64 / step + 1)
      ∑ j ∈ centers,
        let h := triangle w (j * step)
        let a := emp d h
        let b := emp d (fun x => h x ^ 2)
        let cost := N d * (2*b - (N d + 1)*a^2) / (N d - 1)
        if a * √(N d) ≥ 4 then
          exp (-cost/4) / centers.card * distance m d.X (model h a)
        else 0) := by
  apply controlled_sum
  intro w _
  dsimp only
  apply controlled_sum
  intro j _
  let step := max 1 (w / 4)
  let k := (Finset.range (64 / step + 1)).card
  have hk : 1 ≤ k := by unfold k; rw [Finset.card_range]; exact Nat.le_add_left 1 _
  have hit := controlled hf (hat_feature w (j*step)) (screened _ hk)
  unfold component localWeight at hit
  simpa only [ite_mul, zero_mul, k, step] using hit

/-- The frozen rule on the unit interval, including the uniform model and
all screened triangles, recovers the unique hindsight count in probability. -/
theorem exact_empirical_unit (hf : UnitDensity f f') : Exact f empiricalUnit := by
  apply finish hf
  exact (uniform_controlled hf).add (dictionary_controlled hf {2,4,6,8,10})

end OracleCount.RegularSecond.Aggregate
