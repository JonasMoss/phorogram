module
public import Count.Sample
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Algebra.Ring.Real

/-! A bound on the right-continuous empirical process at rational times is a bound on
the strict-left process at every time, with the same constant, ties included. -/
open Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {n : ℕ}

private theorem rat_frequently {t : ℝ} (ht : 0 < t) :
    ∃ᶠ s in 𝓝[<] t, ∃ q : ℚ, (q:ℝ) = s ∧ 0 < s ∧ s < t := by
  rw [frequently_iff]
  intro V hV
  obtain ⟨l,hl,hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp hV
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hl ht)
  exact ⟨q,hs ⟨(le_max_left _ _).trans_lt hq,hq'⟩,q,rfl,(le_max_right _ _).trans_lt hq,hq'⟩

private theorem right_eventually (u : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, rightCDF u s = leftCDF u t := by
  have h : ∀ i, ∀ᶠ s in 𝓝[<] t, (u i ≤ s ↔ u i < t) := by
    intro i
    rcases lt_or_ge (u i) t with hi | hi
    · filter_upwards [Ioo_mem_nhdsLT hi] with s hs
      exact ⟨fun _ => hi,fun _ => hs.1.le⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨fun h => h.trans_lt hs,fun h => absurd h hi.not_gt⟩
  filter_upwards [eventually_all.mpr h] with s hs
  simp only [rightCDF,leftCDF,hs]

/-- Rational right-count bounds give strict-left bounds at every positive time. -/
theorem left_of_rat {u : Fin n → ℝ} {b : ℝ → ℝ} {t a c d : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hb : ContinuousWithinAt b (Iio t) t)
    (h : ∀ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 → |a*(rightCDF u q - q) - c*b q| ≤ d) :
    |a*(leftCDF u t - t) - c*b t| ≤ d := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] t) (𝓝 t) := nhdsWithin_le_nhds
  have hl : Tendsto (fun s => |a*(leftCDF u t - s) - c*b s|) (𝓝[<] t)
      (𝓝 |a*(leftCDF u t - t) - c*b t|) :=
    (((tendsto_const_nhds.sub hid).const_mul a).sub (hb.tendsto.const_mul c)).abs
  refine le_of_tendsto_of_frequently hl
    (((rat_frequently ht.1).and_eventually (right_eventually u t)).mono ?_)
  rintro s ⟨⟨q,rfl,h0,h1⟩,hs⟩
  rw [← hs]
  exact h q ⟨h0.le,h1.le.trans ht.2⟩

/-- An observation exactly at the threshold is not counted on the left. -/
example : leftCDF (fun _ : Fin 1 => (1/2:ℝ)) (1/2) = 0 ∧
    rightCDF (fun _ : Fin 1 => (1/2:ℝ)) (1/2) = 1 := by
  simp [leftCDF,rightCDF]

end OracleCount.HaarRisk
