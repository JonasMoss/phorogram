module

public import Count.BufferBase

/-! A single choice of tolerances for the deterministic buffer estimates. -/

open Real Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

structure BufferParams (η H L d ρ γ : ℝ) : Prop where
  height : 1 ≤ H
  wide : 100*H ≤ L
  hd : 0 < d
  hd1 : d ≤ 1
  fine : 0 < ρ
  small : 4*ρ ≤ d
  tube : 0 < γ
  flat : 4*γ ≤ ρ^2
  budget : 12*ρ^2*(8*L+2) ≤ d^3
  cheap : 26*d^3 ≤ 3/4
  eta : 0 < η
  anchor : γ ≤ η*√d/2
  energy : 52*d^3 ≤ η^2
  swing : 52*d^2*(4*L+1) ≤ (η/2)^2

private theorem small_positive {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f) (ha : f 0 < a) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ a :=
  (hf.continuousAt.continuousWithinAt.tendsto.eventually (Iio_mem_nhds ha)).mono
    fun _ hx => le_of_lt hx

/-- First choose the central length d, then the mesh tolerance ρ,
then the tube radius γ. All choices precede the sample. -/
theorem buffer_params {η H L : ℝ} (he : 0 < η) (hh : 1 ≤ H) (hw : 100*H ≤ L) :
    ∃ d ρ γ, BufferParams η H L d ρ γ := by
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have h1 := small_positive (f := id) continuous_id (a := 1) zero_lt_one
  have hcost := small_positive (f := fun x => 26*x^3) (by fun_prop) (a := 3/4) (by norm_num)
  have hen := small_positive (f := fun x => 52*x^3) (by fun_prop) (a := η^2)
    (by simpa using pow_pos he 2)
  have hsw := small_positive (f := fun x => 52*x^2*(4*L+1)) (by fun_prop) (a := (η/2)^2)
    (by simpa using pow_pos (half_pos he) 2)
  obtain ⟨d, hd, hd1, hc, hE, hs⟩ := (hpos.and (h1.and (hcost.and (hen.and hsw)))).exists
  have hsml := small_positive (f := fun x => 4*x) (by fun_prop) (a := d) (by simpa)
  have hbud := small_positive (f := fun x => 12*x^2*(8*L+2)) (by fun_prop) (a := d^3)
    (by simpa using pow_pos hd 3)
  obtain ⟨ρ, hρ, hsm, hb⟩ := (hpos.and (hsml.and hbud)).exists
  let γ := min (ρ^2/4) (η*√d/2)
  exact ⟨d,ρ,γ,hh,hw,hd,hd1,hρ,hsm,by unfold γ; positivity,
    (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp (min_le_left _ _),hb,hc,he,
    min_le_right _ _,hE,hs⟩

end OracleCount
