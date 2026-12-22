import Subdivision

/-! The exact square-root split in the single-pilot construction. -/
namespace Phorograms.Pilot
open Histogram MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

def train (i : ℕ) := Nat.sqrt (i+1024)
def fresh (i : ℕ) := i+1024-train i
def scale (i : ℕ) := (fresh i : ℝ)^((1:ℝ)/3)

lemma train_large (i : ℕ) : 32 ≤ train i := Nat.le_sqrt.mpr (by omega)
lemma total (i : ℕ) : train i + fresh i = i+1024 :=
  Nat.add_sub_of_le (Nat.sqrt_le_self _)
lemma enough (i : ℕ) : train i * (train i-1) ≤ fresh i := by
  have h : train i * train i ≤ i+1024 := Nat.sqrt_le _
  rw [Nat.mul_sub, mul_one]
  unfold fresh
  omega
lemma smaller (i : ℕ) : train i ≤ fresh i := by
  have := train_large i
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < train i-1)).trans (enough i)
lemma pos_scale (i : ℕ) : 0 < scale i := by
  have hp : 0 < fresh i := lt_of_lt_of_le (by have := train_large i; omega) (smaller i)
  unfold scale
  positivity
lemma cube_scale (i : ℕ) : scale i ^ 3 = fresh i := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
lemma grows : Tendsto train atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*b)] with i hi
  exact Nat.le_sqrt.mpr (by omega)

lemma vanishing_fraction :
    Tendsto (fun i => (train i:ℝ)/fresh i) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => train i-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [grows.eventually (eventually_ge_atTop (b+1))] with i hi
    omega
  have hv : Tendsto (fun i => (1:ℝ)/((train i-1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
  · intro i; positivity
  intro i
  have hl := train_large i
  have hs := smaller i
  have hp : 0 < (fresh i:ℝ) := by exact_mod_cast (by omega : 0 < fresh i)
  have hp' : 0 < ((train i-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < train i-1)
  rw [div_le_div_iff₀ hp hp',one_mul]
  exact_mod_cast enough i

/-- Total sizes i+1024 run through every integer for which the pilot
has at least two bins. The result includes densities with zeros. -/
theorem square_root_pilot {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g d : ℝ → ℝ} (H : Density f g) (H2 : Second g d)
    (U : ∀ i, Fin (train i) → Ω → ℝ) (Y : ∀ i, Fin (fresh i) → Ξ → ℝ)
    (S : ∀ i, Sample μ (U i) f) (T : ∀ i, Sample ν (Y i) f) :
    Tendsto (fun i : ℕ => ((i:ℝ)+1024)^((2:ℝ)/3) *
      ∫ ω, ν[(learned (U i) ω (train_large i) (pos_scale i)).error (Y i) f] ∂μ)
      atTop (𝓝 (oracle f g)) := by
  have ht := histogram_pilot H H2 train fresh scale grows train_large smaller
    pos_scale cube_scale vanishing_fraction U Y S T
  have he (i : ℕ) : (train i:ℝ) + fresh i = (i:ℝ)+1024 := by exact_mod_cast total i
  simp_rw [he] at ht
  exact ht

lemma sharp_integrand (f g : ℝ) :
    value (g^2/12) f = 3/(2 * (6:ℝ)^((1:ℝ)/3)) * |f*g|^((2:ℝ)/3) := by
  unfold value
  rw [show 2*(g^2/12)*f^2 = |f*g|^2 / 6 by rw [sq_abs]; ring,
    Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast_mul (abs_nonneg _)]
  norm_num
  ring
end
end Phorograms.Pilot
