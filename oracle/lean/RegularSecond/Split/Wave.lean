module
public import RegularSecond.Split.WavePiece
public import RegularSecond.Split.WaveProfile

/-! # The wave pair separating integer and half-integer inverse widths -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineValues Wave

/-- Two translates of a single differentiated tapered cosine. Their
relative shift picks out the phase at which the resonance disappears. -/
theorem waves : WaveLemma := by
  intro rev ρ τ D ε hρ hρ1 hτ hD hε
  obtain ⟨ψ,hψ,z,hI⟩ := exists_bump (half_pos hρ)
  rw [show ρ/2/4 = ρ/8 by ring,show ρ/2/2 = ρ/4 by ring] at z
  obtain ⟨ψ₁,ψ₂,C,H,hC,hwave⟩ := wave_facts hψ z (by positivity) (by linarith) (by linarith)
  set I := ∫ x, ψ x^2 with hId
  set V := ∫ x, |2*ψ x*ψ₁ x| with hVd
  set W := ∫ x, ψ₁ x ^ 2 with hWd
  have hV : 0 ≤ V := integral_nonneg fun _ => abs_nonneg _
  let κ := min (1/1000) (ε/(304*D))
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ1 : κ ≤ 1/1000 := min_le_left _ _
  have hκ2 : 304*κ*D ≤ ε := by
    rw [show 304*κ*D = κ*(304*D) by ring,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  let T := 4*V/I + 1
  have hT : 0 < T := by unfold T; positivity
  have hT1 : 4*V ≤ T*I := by rw [← div_le_iff₀ hI]; unfold T; linarith
  refine ⟨κ,hκ,T,hT,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0,amplitude hD hI hC hτ,ht.eventually_ge_atTop (1/κ),
    ht.eventually_ge_atTop (T/κ),ht.eventually_ge_atTop (40*V/I),
    ht.eventually_ge_atTop (V/(κ*I)),ht.eventually_ge_atTop (W/(κ*I)),
    ht.eventually_ge_atTop (2/ρ)] with N hN ham hNκ hNT hNV hv hw hNρ
  rw [div_le_iff₀ hκ,mul_comm] at hNκ hNT
  rw [div_le_iff₀ hI] at hNV
  rw [div_le_iff₀ (by positivity : 0 < κ*I)] at hv hw
  rw [div_le_iff₀ hρ] at hNρ
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNV' : V ≤ κ*N*I := by linarith
  have hNW : W ≤ κ*N^2*I := by
    have he := mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 (by norm_num : 2 ≠ 0))
      (show 0 ≤ κ*I by positivity)
    linarith
  obtain ⟨β,hβ,hb,hsm⟩ := ham
  obtain ⟨w1,w2,w3,w4,w5⟩ := hwave β N hβ hN
  have hpiece {c d : ℝ} := piece (c := c) (d := d) hρ hC hβ hsm w1 w2 w3 w4 w5 z
  have hz := z_mem rev
  obtain ⟨p₁,e₁⟩ := hpiece (le_refl (2:ℝ)) (by linarith)
  obtain ⟨p₂,e₂⟩ := hpiece (c := 3) (d := Wave.center rev N)
    (by have := hz.1; unfold Wave.center; exact le_add_of_nonneg_right (by positivity))
    (by unfold Wave.center; refine add_le_add le_rfl ?_; rw [div_le_iff₀ (by positivity)]; linarith [hz.2])
  refine ⟨_,_,_,_,p₁,p₂,profile H (by linarith) hId.symm hI hκ hκ1 hκ2 hN hNκ hNT hb
    (fun h a hh => ?_) (fun h a hh hband => ?_) (fun h a hh hfar => ?_)⟩
  · exact congrArg₂ (· + ·) (e₁ h a hh) (e₂ h a hh)
  · exact near H hId.symm hI hκ (by linarith) hNV' hNW hh hband β a
  · exact far H hId.symm hVd.symm hI hT hT1 hNV hh hfar β a

end OracleCount.RegularSecond.Split
