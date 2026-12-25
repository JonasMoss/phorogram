module

public import TameBins.FewMain
import Mathlib.Tactic

/-!
# A majorant that depends on the observations in the interval only

`flat_local` is `Few.flat_piece` with a majorant that is a function of the observations in the
interval, and a bound for its mean given the number of these observations. The proof is the same.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Few
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
open OracleCount.LineCount hiding flat_piece

/-- **One interval**, with a local majorant. -/
theorem flat_local : ∃ C : ℝ, 0 < C ∧ ∀ {D : Set ℝ} {f : ℝ → ℝ}, Density f → D.OrdConnected →
    ∀ u w q, Win f u w q → FlatOn f u (u+w) → ∀ n : ℕ, 1 ≤ n*q → ∃ V : ∀ k, (Fin k → ℝ) → ℝ,
      (∀ k, Integrable (V k) (iidLaw (densLaw (ext (unitFun f u w q))) k)) ∧
      (∀ k, (∫ y, V k y ∂iidLaw (densLaw (ext (unitFun f u w q))) k) ≤
        C*((k:ℝ)^(2/3:ℝ) + 1 + ((k:ℝ) - n*q)^2/(n*q)^(2/3:ℝ))) ∧
      (∀ k, ∀ᵐ y ∂iidLaw (densLaw (ext (unitFun f u w q))) k, 0 ≤ V k y) ∧
      ∀ᵐ X ∂samples f n, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        (meets X B (Ico u (u+w)):ℝ) ≤ V _ (sub u w (inside X (Ico u (u+w))) X) := by
  obtain ⟨C, hC, hstat⟩ := flat_stat
  refine ⟨C+1156, by positivity, fun {D f} hf hO u w q hW hflat n hν => ?_⟩
  have hw := hW.hw
  have hq := hW.hq
  have : IsProbabilityMeasure (tailLaw f) := hf.prob
  have hφ := hflat.flat hW
  have hD := hW.h1.dens
  have := hD.prob
  set φ := ext (unitFun f u w q) with hφd
  set ν := n*q
  have hν0 : 0 ≤ ν := by positivity
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    simp only [ν, h0, Nat.cast_zero, zero_mul] at hν; linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hν1 : 0 < ν := by linarith
  have hvar := hφ.variation hD fun x hx => by
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx.1, hx.2.le⟩)]
    refine (Filter.EventuallyEq.deriv_eq ?_).symm
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using ext_eq hy
  choose Q q1 q2 q3 using hstat _ _ hD hφ hvar
  set R := ν^(2/3:ℝ)
  have hR0 : 0 < R := Real.rpow_pos_of_pos hν1 _
  have hRν : R ≤ ν := by
    calc R ≤ ν^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hν (by norm_num)
      _ = ν := Real.rpow_one ν
  have hcR : 4/ν+1152/R ≤ 1156/R := by
    have : 4/ν ≤ 4/R := by gcongr
    calc _ ≤ 4/R+1152/R := by linarith
      _ = _ := by ring
  rw [samples_eq_tail]
  refine ⟨fun k y => Q k y + (12 + (4/ν+1152/R)*((k:ℝ) - ν)^2),
    fun k => (q1 k).add (integrable_const _), fun k => ?_, fun k => ?_, ?_⟩
  · rw [integral_add (q1 k) (integrable_const _), integral_const, probReal_univ, one_smul]
    have h1 := mul_le_mul_of_nonneg_right hcR (sq_nonneg ((k:ℝ)-ν))
    have h2 : 0 ≤ (k:ℝ)^(2/3:ℝ) := by positivity
    have h3 : 0 ≤ ((k:ℝ)-ν)^2/R := by positivity
    have h4 : 1156/R*((k:ℝ)-ν)^2 = 1156*(((k:ℝ)-ν)^2/R) := by ring
    nlinarith [q2 k, mul_nonneg hC.le h3]
  · filter_upwards [q3 k] with y hy
    have := hy.1
    positivity
  · filter_upwards [sub_ae hW.piece hf q3] with X ⟨hQ0, hX⟩
    have hS := sub_subSample X u hw
    set N := (inside X (Ico u (u+w))).card
    set Y := sub u w (inside X (Ico u (u+w))) X
    change ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → (meets X B (Ico u (u+w)):ℝ) ≤
      Q _ Y + (12 + (4/ν+1152/R)*((N:ℝ) - ν)^2)
    have hmt (B) (hB : NearD D f X 1 B) : (meets X B (Ico u (u+w)):ℝ) ≤ N := by
      exact_mod_cast meets_le_tally hB.1.1 _
    have p1 : 0 ≤ 4/ν*((N:ℝ)-ν)^2 := by positivity
    have p2 : 0 ≤ 1152/R*((N:ℝ)-ν)^2 := by positivity
    rcases lt_or_ge (cube N) 2 with h2 | h2
    · refine ⟨1, one_pos, fun B hB => (hmt B hB).trans ?_⟩
      have h3 : (N:ℝ) ≤ 8 := by
        rw [← cube_pow N]
        calc cube N^3 ≤ 2^3 := pow_le_pow_left₀ (cube_nonneg N) h2.le 3
          _ = 8 := by norm_num
      linarith
    rcases lt_or_ge (N:ℝ) (ν/2) with h3 | h3
    · refine ⟨1, one_pos, fun B hB => (hmt B hB).trans ?_⟩
      have h4 : ν ≤ 4/ν*((N:ℝ)-ν)^2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hν1]
        nlinarith
      linarith
    have hN' : (0:ℝ) < N := by linarith
    have hN : 0 < N := by exact_mod_cast hN'
    have hT : 0 < cube N := by linarith
    obtain ⟨W, V, hV0, hsum, w1, w2, hV⟩ := hX h2
    let K := 24*cube N*(N*(2*((n/N:ℝ)^2*w)))
    have hK : 0 ≤ K := by positivity
    refine ⟨1/(K+1), by positivity, fun B hB => ?_⟩
    have hcount := count_le hB hO hf hW hS hn hN (by positivity)
      (show 0 < 1/cube N^2 by positivity)
      (by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith)
      (show 0 ≤ 24*cube N by positivity) hV0 w1 w2 hV
    refine hcount.trans ?_
    have hF : (∫ x in (0:ℝ)..1, φ x^2) ≤ 4 := by
      have h4 := intervalIntegral.integral_mono_on (g := fun _ => (4:ℝ)) zero_le_one
        ((hD.cont.pow 2).intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const
        fun x hx => by
          have := hφ.bounds x hx
          show φ x^2 ≤ 4
          nlinarith
      simpa using h4
    have hr1 : 24*cube N*(N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, φ x^2))) ≤
        1152/R*((N:ℝ)-ν)^2 := by
      have h4 : (q*n/N-1)^2 = ((N:ℝ)-ν)^2/N^2 := by
        simp only [ν]; field_simp; ring
      rw [h4]
      have h5 : cube N/N ≤ 2/R := by
        rw [div_le_div_iff₀ hN' hR0]
        have h6 : R ≤ 2*cube N^2 := by
          have h7 : R ≤ (2*(N:ℝ))^(2/3:ℝ) := Real.rpow_le_rpow hν0 (by linarith) (by norm_num)
          rw [Real.mul_rpow (by norm_num) hN'.le, cube_sq] at h7
          have h8 : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
            calc (2:ℝ)^(2/3:ℝ) ≤ 2^(1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact h7.trans (by gcongr)
        rw [← cube_pow N]
        nlinarith [mul_le_mul_of_nonneg_left h6 hT.le]
      calc _ ≤ 24*cube N*(N*(6*(((N:ℝ)-ν)^2/N^2)*4)) := by gcongr
        _ = 576*((N:ℝ)-ν)^2*(cube N/N) := by field_simp; ring
        _ ≤ 576*((N:ℝ)-ν)^2*(2/R) := by gcongr
        _ = _ := by ring
    have hr2 : 24*cube N*(N*(2*((n/N:ℝ)^2*w*(1/(K+1))))) ≤ 1 := by
      have h4 : 24*cube N*(N*(2*((n/N:ℝ)^2*w*(1/(K+1))))) = K/(K+1) := by
        simp only [K]; ring
      rw [h4, div_le_one (by positivity)]; linarith
    linarith

end TameBins.Sure
