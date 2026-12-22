module

public import Count.Tube
public import Count.Energy

/-! Bounds for the initial list and for the endpoint and variation cost.
A curve which ever meets the tube has an initial value in a controlled
range, irrespective of how it was chosen. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {u v Z : ℝ → ℝ} {y ε : ℝ}

theorem HasEnergyOn.unit_movement (hu : HasEnergyOn u 0 1 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : |u t - u 0| ≤ 1 := by
  have h := hu.oscillation_sq (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩) ht
  rw [one_mul, sub_zero, abs_of_nonneg ht.1] at h
  nlinarith [ht.2]

theorem initial_of_hit (hu : HasEnergyOn u 0 1 1)
    (hz : ∀ t ∈ Icc (0:ℝ) 1, |Z t| ≤ 8*y)
    (hhit : ∃ t ∈ Icc (0:ℝ) 1, |Z t - u t| ≤ 2) : |u 0| ≤ 8*y+3 := by
  obtain ⟨t, ht, h⟩ := hhit
  have h₁ := hu.unit_movement ht
  rw [abs_sub_comm] at h h₁
  have h₂ := abs_sub_le (u 0) (Z t) 0
  rw [sub_zero, sub_zero] at h₂
  linarith only [h, h₁, h₂, hz t ht, abs_sub_le (u 0) (u t) (Z t)]

theorem base_bound (hu : HasEnergyOn u 0 1 1) (hy : 1 ≤ y) (h0 : |u 0| ≤ 8*y+3)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ 1) :
    ∀ t ∈ Icc (0:ℝ) 1, |v t| ≤ 16*y := by
  intro t ht
  have h₁ := hv t ht
  rw [abs_sub_comm] at h₁
  have h₂ := abs_sub_le (v t) (u 0) 0
  rw [sub_zero, sub_zero] at h₂
  linarith only [hy, h0, h₁, h₂, hu.unit_movement ht, abs_sub_le (v t) (u t) (u 0)]

theorem approx_endpoint (hu : HasEnergyOn u 0 1 1)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ 1) :
    |v 1 - v 0| ≤ 3 := by
  have h₁ := hv 1 ⟨zero_le_one, le_rfl⟩
  rw [abs_sub_comm] at h₁
  linarith only [h₁, hv 0 ⟨le_rfl, zero_le_one⟩, hu.unit_movement ⟨zero_le_one, le_rfl⟩,
    abs_sub_le (v 1) (u 1) (v 0), abs_sub_le (u 1) (u 0) (v 0)]

theorem Tube.Path.cost_le (p : Tube.Path ε) (hy : 1 ≤ y) (h0 : p.X 0 = Z 0 - v 0)
    (h1 : p.X p.n = Z 1 - v 1) (hz0 : Z 0 = 0) (hz1 : |Z 1| ≤ 8*y)
    (hvar : (∑ i ∈ Finset.range p.n, Tube.variation (p.m i)) ≤ 2)
    (hv : |v 1 - v 0| ≤ 3) : p.cost ≤ 16*y := by
  have h := abs_sub (Z 1) (v 1 - v 0)
  rw [cost, h1, h0, hz0, show Z 1 - v 1 - (0 - v 0) = Z 1 - (v 1 - v 0) by ring]
  linarith only [h, hy, hz1, hvar, hv]

end OracleCount
