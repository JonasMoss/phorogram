module

public import LineCount.Modulus
public import SharpCount.SharpCountMain
import Mathlib.Tactic

/-!
# Partitions of [0,1] for the uniform density

A flat density has no bias, so one bin between two places is a good comparison. Its loss is of order
o(k^(1/3)) at once for all places that are not very close to each other. By the sharp count for the
uniform density, all partitions with a loss of this order have o(k^(2/3)) occupied bins.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Few
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
variable {ψ : ℝ → ℝ} {ε δ : ℝ}

theorem ext_one (h1 : ∀ x ∈ Icc (0:ℝ) 1, ψ x = 1) : ext ψ = fun _ => 1 :=
  funext fun x => h1 _ (clip_mem x)

/-- The limit constant of the count is zero. -/
theorem rate_flat (h1 : ∀ x ∈ Icc (0:ℝ) 1, ψ x = 1) :
    ∫ x in (0:ℝ)..1, (ψ x * |deriv ψ x|)^(1/3:ℝ) = 0 := by
  refine intervalIntegral.integral_zero_ae ?_
  filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx hx'
  rw [uIoc_of_le zero_le_one] at hx'
  have h2 : x ∈ Ioo (0:ℝ) 1 := ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
  have h3 : ψ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Icc_mem_nhds h2.1 h2.2] with y hy using h1 y hy
  rw [h3.deriv_eq, deriv_const, abs_zero, mul_zero, Real.zero_rpow (by norm_num)]

/-- The count errors of all intervals that are not very short. -/
theorem flat_errors (h : H1Density ψ) (h1 : ∀ x ∈ Icc (0:ℝ) 1, ψ x = 1) {s : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) : ∃ A : ℝ, 1 ≤ A ∧ Mostly ψ δ fun k Y => ∀ l r, 0 ≤ l → r ≤ 1 →
      A^2/cube k^2 ≤ r-l → k*massErr (ext ψ) Y l r^2 ≤ s*cube k*(r-l) := by
  obtain ⟨C, hC, hmod⟩ := OracleCount.LineCount.modulus_long
  let A := max 1 (C/(s*δ))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  have hAC : C/A/s ≤ δ := by
    have : C/(s*δ) ≤ A := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨A, hA1, Mostly.of_bad ?_⟩
  filter_upwards [cube_atTop.eventually_ge_atTop 2, cube_atTop.eventually_ge_atTop A] with k hk hkA
  have hT : 0 < cube k := by linarith
  have e1 : √((cube k/A)^2) = cube k/A := Real.sqrt_sq (by positivity)
  have hR1 : 1 ≤ (cube k/A)^2 := one_le_pow₀ (by rwa [one_le_div hA0])
  have hR2 : (cube k/A)^2 ≤ 2*cube k^2 := by
    have : cube k/A ≤ cube k := div_le_self hT.le hA1
    have := pow_le_pow_left₀ (by positivity) this 2
    nlinarith [sq_nonneg (cube k)]
  obtain ⟨Z, z0, zi, ze, hZ⟩ := hmod _ _ h.dens (fun x _ => by rw [ext_one h1]; norm_num) k hk
    _ hR1 hR2
  rw [h.law_ext] at z0 zi ze hZ
  have := sampleLaw_prob h k
  have h2 := markov_scale (C := C/A) (R := cube k) (s := s) z0 zi
    (ze.trans_eq (by rw [e1]; ring)) hT hs
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans (h2.trans hAC)
  filter_upwards [hZ] with Y hY hbad
  change ¬ _ at hbad
  by_contra! hlt
  refine hbad fun l r hl hr hlr => ?_
  have h3 : 1/(cube k/A)^2 ≤ r-l := by
    refine le_trans (le_of_eq ?_) hlr
    field_simp
  have h4 : 0 ≤ r-l := le_trans (by positivity) h3
  exact (hY l r hl hr h3).trans (mul_le_mul_of_nonneg_right hlt.le h4)

/-- What the count on the line needs to know about a sample of the uniform density. -/
def FlatEvent (ψ : ℝ → ℝ) (ε e : ℝ) (k : ℕ) (Y : Fin k → ℝ) : Prop :=
  ∃ d W S : ℝ, 0 < d ∧ d ≤ 1/2 ∧
    (∀ a b, 0 ≤ a → b ≤ 1 → d ≤ b-a → ∃ D, Patch (fun _ => True) a b D ∧
      k*lossOf (ext ψ) Y D ≤ W) ∧
    (∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ d → k*sampleMass Y l r ≤ S) ∧
    3*S + 3 ≤ ε*cube k^2 ∧
    ∀ P, FreePartition P → k*histLoss (ext ψ) Y P ≤ 6*W + e*cube k →
      occupied Y P + 2*S + 2 ≤ ε*cube k^2

/-- One bin between two places. -/
theorem single_patch {a b : ℝ} (hab : a < b) : Patch (fun _ => True) a b {(a,b)} := by
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun t ht => ?_⟩
  · rw [Finset.mem_singleton.mp he]; exact ⟨le_rfl, hab, le_rfl⟩
  · exact .inl ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hd).symm)
  · exact ⟨_, Finset.mem_singleton_self _, ht⟩

/-- **The uniform density on [0,1].** -/
theorem flat_events (h : H1Density ψ) (h1 : ∀ x ∈ Icc (0:ℝ) 1, ψ x = 1) (hε : 0 < ε)
    (hδ : 0 < δ) : ∃ e : ℝ, 0 < e ∧ Mostly ψ δ (FlatEvent ψ ε e) := by
  obtain ⟨e₀, he₀, hups⟩ := ups_limit h (half_pos hε) (show 0 < δ/3 by positivity)
  rw [rate_flat h1, mul_zero] at hups
  set s := e₀/12 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨A, hA, herr⟩ := flat_errors h h1 hs0 (show 0 < δ/3 by positivity)
  let c := s*A^2 + 1 + A^2
  have hc : 0 < c := by positivity
  refine ⟨e₀/2, by positivity, (hups.and (herr.and ((WHP.of_ae (occupied_le_ups h)).mostly
    (show 0 < δ/3 by positivity)))).transfer (by linarith) ?_⟩
  filter_upwards [cube_atTop.eventually_ge_atTop 1, cube_atTop.eventually_ge_atTop (2*A^2),
    cube_atTop.eventually_ge_atTop (2*(3*c+3)/ε)] with k hk1 hkA hkε Y ⟨g1, g2, g3⟩
  set T := cube k with hTd
  have hT : 0 < T := by linarith
  have hkT : (k:ℝ) = T^3 := (cube_pow k).symm
  have hk0 : (0:ℝ) < k := by rw [hkT]; positivity
  have hTT : T ≤ T^2 := by nlinarith
  have hcT : 2*(3*c+3)*T ≤ ε*T^2 := by
    rw [div_le_iff₀ hε] at hkε
    nlinarith
  have hcont : Continuous (ext ψ) := h.dens.cont
  have hd0 : 0 < A^2/T^2 := by positivity
  have hd1 : A^2/T^2 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  refine ⟨A^2/T^2, s*T, c*T, hd0, hd1, fun a b ha hb hab => ?_, fun l r hl hlr hr hd => ?_, ?_,
    fun P hP hPl => ?_⟩
  · -- one bin
    have hlt : a < b := by linarith
    refine ⟨{(a,b)}, single_patch hlt, ?_⟩
    have h2 : lossOf (ext ψ) Y {(a,b)} = massErr (ext ψ) Y a b^2/(b-a) := by
      rw [lossOf, Finset.sum_singleton, binLossOf_bias hcont Y hlt]
      have h3 := bias_le hcont hlt.le 1
      have h4 := bias_nonneg (f := ext ψ) hlt.le
      rw [ext_one h1] at h3 h4 ⊢
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        intervalIntegral.integral_zero] at h3
      linarith
    rw [h2, mul_div_assoc', div_le_iff₀ (by linarith)]
    exact g2 a b ha hb hab
  · -- few observations in short intervals
    set d := A^2/T^2 with hdd
    set l' := min l (1-d)
    have b1 : 0 ≤ l' := le_min hl (by linarith)
    have b2 : r ≤ l'+d := by
      rcases min_choice l (1-d) with h3 | h3
      · have : l' = l := h3
        linarith
      · have : l' = 1-d := h3
        linarith
    have b3 : l'+d ≤ 1 := by have := min_le_right l (1-d); linarith
    have b4 : sampleMass Y l r ≤ sampleMass Y l' (l'+d) := by
      rw [sampleMass_card, sampleMass_card]
      have : l' ≤ l := min_le_left _ _
      gcongr
    have b5 := g2 l' (l'+d) b1 b3 (by rw [add_sub_cancel_left])
    rw [add_sub_cancel_left] at b5
    have b6 : prim (ext ψ) (l'+d) - prim (ext ψ) l' = d := by
      rw [prim_sub hcont, ext_one h1, intervalIntegral.integral_const, smul_eq_mul]; ring
    have b7 : sampleMass Y l' (l'+d) = massErr (ext ψ) Y l' (l'+d) + d := by
      rw [massErr, b6]; ring
    set x := massErr (ext ψ) Y l' (l'+d)
    have b8 : k*x ≤ (s*A^2+1)*T := by
      have b9 : (k*x)^2 ≤ s*A^2*T^2 := by
        calc (k*x)^2 = k*(k*x^2) := by ring
          _ ≤ k*(s*T*d) := by gcongr
          _ = _ := by rw [hkT, hdd]; field_simp
      refine le_of_sq_le_sq (b9.trans ?_) (by positivity)
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
      nlinarith [sq_nonneg (s*A^2), mul_pos hs0 (show 0 < A^2 by positivity)]
    have b9 : k*d = A^2*T := by rw [hkT, hdd]; field_simp
    calc k*sampleMass Y l r ≤ k*(x+d) := by rw [← b7]; gcongr
      _ = k*x + k*d := by ring
      _ ≤ (s*A^2+1)*T + A^2*T := by rw [b9]; gcongr
      _ = c*T := by simp only [c]; ring
  · nlinarith
  · have h2 : Excess ψ Y P e₀ := by
      refine ⟨hP, ?_⟩
      have h3 := mul_nonneg hk0.le (oracleLoss_nonneg ψ Y)
      rw [GeneralPilot.histLoss_ext] at hPl
      change _ ≤ _ + e₀*T
      have : 6*(s*T) + e₀/2*T = e₀*T := by rw [hs]; ring
      linarith
    have h3 := g1 P h2
    have h4 := g3 P hP
    rw [sub_zero, cube_sq, abs_le, div_le_iff₀ (by positivity)] at h3
    have h5 := h3.2
    change _ ≤ ε/2*T^2 at h5
    nlinarith

end TameBins.Few
