module

public import TameBins.FewCount
public import LineCount.FlatPiece
import Mathlib.Tactic

/-!
# The mean number of bins in an interval where f is monotone and nearly constant

`flat_piece` is `LineCount.flat_piece` for any density that is an H¹ function on the interval.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Few
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
open OracleCount.LineCount hiding flat_piece

/-- **One interval**: the bound C (nq)^(2/3) with q the mass of the interval. -/
theorem flat_piece : ∃ C : ℝ, 0 < C ∧ ∀ {D : Set ℝ} {f : ℝ → ℝ}, Density f → D.OrdConnected →
    ∀ u w q, Win f u w q → FlatOn f u (u+w) → ∀ n : ℕ,
      MeetD D f n (Ico u (u+w)) (C*(n*q)^(2/3:ℝ)) := by
  obtain ⟨C, hC, hstat⟩ := flat_stat
  refine ⟨2*C+2324, by positivity, fun {D f} hf hO u w q hW hflat n => ?_⟩
  have hw := hW.hw
  have hq := hW.hq
  have : IsProbabilityMeasure (tailLaw f) := hf.prob
  have hφ := hflat.flat hW
  have hD := hW.h1.dens
  set φ := ext (unitFun f u w q) with hφd
  set ν := n*q
  have hν0 : 0 ≤ ν := by positivity
  rcases le_or_gt ν 1 with hν | hν
  · refine MeetD.mono (meetD_tally (n := n) hf measurableSet_Ico) le_rfl ?_
    rw [hW.real]
    have h1 : ν ≤ ν^(2/3:ℝ) := by
      rcases hν0.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by norm_num)]
      · calc ν = ν^(1:ℝ) := (Real.rpow_one ν).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 hν (by norm_num)
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    simp only [ν, h0, Nat.cast_zero, zero_mul] at hν; linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hν1 : 0 < ν := by linarith
  have hvar := hφ.variation hD fun x hx => by
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx.1, hx.2.le⟩)]
    refine (Filter.EventuallyEq.deriv_eq ?_).symm
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using ext_eq hy
  choose Q q1 q2 q3 using hstat _ _ hD hφ hvar
  obtain ⟨i1, i2⟩ := sub_integral (n := n) hW.piece hf q1 q2
  obtain ⟨m1, m2, m3, m4⟩ := tally_moments (n := n) (ν := tailLaw f)
    (measurableSet_Ico (a := u) (b := u+w))
  rw [hW.real] at m2 m3 m4
  set R := ν^(2/3:ℝ)
  have hR0 : 0 < R := Real.rpow_pos_of_pos hν1 _
  have hR1 : 1 ≤ R := Real.one_le_rpow hν.le (by norm_num)
  have hRν : R ≤ ν := by
    calc R ≤ ν^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hν.le (by norm_num)
      _ = ν := Real.rpow_one ν
  have hR2 : ν/R ≤ R := by
    rw [div_le_iff₀ hR0]
    calc ν = ν^(1:ℝ) := (Real.rpow_one ν).symm
      _ ≤ ν^(2/3+2/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hν.le (by norm_num)
      _ = R*R := Real.rpow_add hν1 _ _
  unfold MeetD
  rw [samples_eq_tail]
  refine ⟨fun X => Q _ (sub u w (inside X (Ico u (u+w))) X) +
    (12 + (4/ν+1152/R)*((tally X (Ico u (u+w)):ℝ) - ν)^2), i1.add ((integrable_const _).add
      (m3.const_mul _)), ?_, ?_⟩
  · have e1 := integral_add (f := fun X : Fin n → ℝ => Q _ (sub u w (inside X (Ico u (u+w))) X))
      (g := fun X => 12 + (4/ν+1152/R)*((tally X (Ico u (u+w)):ℝ) - ν)^2) i1
      ((integrable_const _).add (m3.const_mul _))
    rw [e1, integral_add (integrable_const _) (m3.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    have e2 : (∫ X, C*(tally X (Ico u (u+w)):ℝ)^(2/3:ℝ) ∂OracleCount.sampleLaw n (tailLaw f)) ≤
        2*C*R := by
      have hdom (X : Fin n → ℝ) : C*(tally X (Ico u (u+w)):ℝ)^(2/3:ℝ) ≤
          C*R + C*R/ν*(tally X (Ico u (u+w)):ℝ) := by
        set N : ℝ := (tally X (Ico u (u+w)):ℝ)
        have hN : 0 ≤ N := Nat.cast_nonneg _
        have h1 : N^(2/3:ℝ) ≤ R*(1+N/ν) := by
          have h2 : N^(2/3:ℝ) = R*(N/ν)^(2/3:ℝ) := by
            rw [← Real.mul_rpow hν0 (by positivity), mul_div_cancel₀ _ hν1.ne']
          rw [h2]
          refine mul_le_mul_of_nonneg_left ?_ hR0.le
          have h3 := (abs_le.mp (rpow_near_one (x := N/ν) (by positivity))).2
          rcases le_total (N/ν) 1 with h4 | h4
          · have := Real.rpow_le_one (show 0 ≤ N/ν by positivity) h4 (show (0:ℝ) ≤ 2/3 by norm_num)
            have : 0 ≤ N/ν := by positivity
            linarith
          · rw [abs_of_nonneg (by linarith)] at h3; linarith
        calc _ ≤ C*(R*(1+N/ν)) := mul_le_mul_of_nonneg_left h1 hC.le
          _ = _ := by ring
      have hint : Integrable (fun X : Fin n → ℝ => C*R + C*R/ν*(tally X (Ico u (u+w)):ℝ))
          (OracleCount.sampleLaw n (tailLaw f)) := (integrable_const _).add (m1.const_mul _)
      refine (integral_mono_of_nonneg (ae_of_all _ fun X => by positivity) hint
        (ae_of_all _ hdom)).trans ?_
      rw [integral_add (integrable_const _) (m1.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, m2]
      refine le_of_eq ?_
      field_simp; ring
    have e3 : (4/ν+1152/R)*(∫ X, ((tally X (Ico u (u+w)):ℝ) - ν)^2
        ∂OracleCount.sampleLaw n (tailLaw f)) ≤ 8 + 2304*R := by
      calc _ ≤ (4/ν+1152/R)*(2*ν) := by gcongr
        _ = 8 + 2304*(ν/R) := by field_simp; ring
        _ ≤ _ := by linarith
    linarith [i2.trans e2]
  · filter_upwards [sub_ae hW.piece hf q3] with X ⟨hQ0, hX⟩
    have hS := sub_subSample X u hw
    set N := (inside X (Ico u (u+w))).card
    have hNt : tally X (Ico u (u+w)) = N := rfl
    rw [hNt]
    set Y := sub u w (inside X (Ico u (u+w))) X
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

end TameBins.Few
