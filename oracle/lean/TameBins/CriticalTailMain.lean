module

public import TameBins.CriticalInterface
public import TameBins.CriticalTailStat
public import TameBins.FewPiece
import Mathlib.Tactic

/-!
# Lemma 3: the tail of the count in a window

`tail_goal`: on a window where `f` is monotone and nearly constant, with `ν = n q` observations in
mean, the bins that meet the window exceed `C ν^(2/3)` by a quantity with mean at most
`ϱ ν^(2/3)`. The proof is that of `Few.flat_piece`, with `tail_stat` in place of `flat_stat`.
The random part of `tail_stat` is small, and the deterministic part goes into `C`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Tail
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
open OracleCount.LineCount

/-- The cube root of a nonnegative real number. -/
theorem exists_root {ν : ℝ} (hν : 0 ≤ ν) : ∃ s : ℝ, 0 ≤ s ∧ ν = s^3 ∧ ν^(2/3:ℝ) = s^2 := by
  refine ⟨ν^(1/3:ℝ), by positivity, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hν]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hν]; norm_num

/-- `2^(2/3) ≤ 2`. -/
theorem two_rpow_le : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
  calc (2:ℝ)^(2/3:ℝ) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

/-- Concavity of `x^(2/3)`, in the weak form `E N^(2/3) ≤ 2 (E N)^(2/3)`. -/
theorem mean_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → ℝ} (hN : ∀ x, 0 ≤ N x) (hi : Integrable N μ) {ν : ℝ} (hν : 0 < ν)
    (hm : ∫ x, N x ∂μ = ν) : ∫ x, N x^(2/3:ℝ) ∂μ ≤ 2*ν^(2/3:ℝ) := by
  set R := ν^(2/3:ℝ)
  have hR0 : 0 < R := by positivity
  have hdom (x : Ω) : N x^(2/3:ℝ) ≤ R + R/ν*N x := by
    have h2 : N x^(2/3:ℝ) = R*(N x/ν)^(2/3:ℝ) := by
      rw [← Real.mul_rpow hν.le (div_nonneg (hN x) hν.le), mul_div_cancel₀ _ hν.ne']
    have h3 := (abs_le.mp (rpow_near_one (x := N x/ν) (div_nonneg (hN x) hν.le))).2
    have h4 : (N x/ν)^(2/3:ℝ) ≤ 1 + N x/ν := by
      have : 0 ≤ N x/ν := div_nonneg (hN x) hν.le
      rcases le_total (N x/ν) 1 with h5 | h5
      · have := Real.rpow_le_one this h5 (show (0:ℝ) ≤ 2/3 by norm_num)
        linarith
      · rw [abs_of_nonneg (by linarith)] at h3; linarith
    rw [h2]
    calc R*(N x/ν)^(2/3:ℝ) ≤ R*(1 + N x/ν) := mul_le_mul_of_nonneg_left h4 hR0.le
      _ = _ := by ring
  have hint : Integrable (fun x => R + R/ν*N x) μ := (integrable_const _).add (hi.const_mul _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => by have := hN x; positivity) hint
    (ae_of_all _ hdom)).trans ?_
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hm]
  refine le_of_eq ?_
  field_simp; ring

/-- The case `ν/2 ≤ N ≤ 2ν` of Lemma 3: `Few.count_le` with the bounds of `tail_stat`. -/
theorem count_case {f : ℝ → ℝ} {D : Set ℝ} {u w q : ℝ} {n N : ℕ} {X : Fin n → ℝ}
    {Y : Fin N → ℝ} (hf : Density f) (hD : IsDomain f D) (hW : Win f u w q)
    (hφ : Flat (ext (unitFun f u w q))) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hN1 : n*q/2 ≤ N) (hN2 : N ≤ 2*(n*q)) {B₀ K Q₀ W V δ : ℝ} (hB₀ : 1 ≤ B₀) (hK : 0 ≤ K)
    (hV0 : 0 ≤ V) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/2)
    (hsum : V + 3*W + B₀*cube N*(6*W) ≤ Q₀ + K*cube N^2)
    (w1 : ∀ a b, 0 ≤ a → b ≤ 1 → δ ≤ b-a →
      ∃ D, Patch (fun _ => True) a b D ∧ N*lossOf (ext (unitFun f u w q)) Y D ≤ W)
    (w2 : ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ δ → N*sampleMass Y l r ≤ W)
    (hV : ∀ P, FreePartition P →
      (occupied Y P:ℝ) ≤ V + B₀*cube N*(N*histLoss (ext (unitFun f u w q)) Y P)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → (meets X B (Ico u (u+w)):ℝ) ≤
      Q₀ + 48*B₀/(n*q)^(2/3:ℝ)*((N:ℝ)-n*q)^2 + (2*K*(n*q)^(2/3:ℝ) + 4) := by
  have hw := hW.hw
  have hq := hW.hq
  have hD' := hW.h1.dens
  set φ := ext (unitFun f u w q) with hφd
  set ν := n*q with hνd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hν0 : 0 < ν := by positivity
  set R := ν^(2/3:ℝ)
  have hR0 : 0 < R := by positivity
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT : 0 < cube N := by unfold cube; positivity
  let K' := B₀*cube N*(N*(2*((n/N:ℝ)^2*w)))
  have hA : 0 ≤ B₀*cube N := mul_nonneg (by linarith) hT.le
  have hK' : 0 ≤ K' := mul_nonneg hA (by positivity)
  refine ⟨1/(K'+1), by positivity, fun B hB => ?_⟩
  have hcount := Few.count_le hB hD.interval hf hW hS hn hN (by positivity) hδ0 hδ1
    hA hV0 w1 w2 hV
  rw [← hφd] at hcount
  have hF : (∫ x in (0:ℝ)..1, φ x^2) ≤ 4 := by
    have h4 := intervalIntegral.integral_mono_on (g := fun _ => (4:ℝ)) zero_le_one
      ((hD'.cont.pow 2).intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const
      fun x hx => by
        have := hφ.bounds x hx
        rw [Pi.pow_apply]
        nlinarith
    simpa using h4
  have hr1 : B₀*cube N*(N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, φ x^2))) ≤
      48*B₀/R*((N:ℝ)-ν)^2 := by
    have h4 : (q*n/N-1)^2 = ((N:ℝ)-ν)^2/N^2 := by
      rw [hνd]; field_simp; ring
    rw [h4]
    have h5 : cube N/N ≤ 2/R := by
      rw [div_le_div_iff₀ hN' hR0]
      have h6 : R ≤ 2*cube N^2 := by
        have h7 : R ≤ (2*(N:ℝ))^(2/3:ℝ) := Real.rpow_le_rpow hν0.le (by linarith) (by norm_num)
        rw [Real.mul_rpow (by norm_num) hN'.le, cube_sq] at h7
        exact h7.trans (mul_le_mul_of_nonneg_right two_rpow_le (by positivity))
      rw [← cube_pow N]
      nlinarith [mul_le_mul_of_nonneg_left h6 hT.le]
    have h6 : 0 ≤ 24*B₀*((N:ℝ)-ν)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    calc _ ≤ B₀*cube N*(N*(6*(((N:ℝ)-ν)^2/N^2)*4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hF (by positivity)) hN'.le) hA
      _ = 24*B₀*((N:ℝ)-ν)^2*(cube N/N) := by field_simp; ring
      _ ≤ 24*B₀*((N:ℝ)-ν)^2*(2/R) := mul_le_mul_of_nonneg_left h5 h6
      _ = _ := by ring
  have hr2 : B₀*cube N*(N*(2*((n/N:ℝ)^2*w*(1/(K'+1))))) ≤ 1 := by
    have h4 : B₀*cube N*(N*(2*((n/N:ℝ)^2*w*(1/(K'+1))))) = K'*(1/(K'+1)) := by ring
    rw [h4, mul_one_div, div_le_one (by linarith)]; linarith
  have hT2 : cube N^2 ≤ 2*R := by
    have h7 : (N:ℝ)^(2/3:ℝ) ≤ (ν*2)^(2/3:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow hν0.le (by norm_num), cube_sq] at h7
    calc cube N^2 ≤ R*2^(2/3:ℝ) := h7
      _ ≤ R*2 := mul_le_mul_of_nonneg_left two_rpow_le hR0.le
      _ = _ := by ring
  have hKT : K*cube N^2 ≤ 2*K*R := by nlinarith
  have e : B₀*cube N*(6*W + N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, φ x^2) +
      2*((n/N:ℝ)^2*w*(1/(K'+1))))) = B₀*cube N*(6*W) +
      B₀*cube N*(N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, φ x^2))) +
      B₀*cube N*(N*(2*((n/N:ℝ)^2*w*(1/(K'+1))))) := by ring
  linarith

/-- **Lemma 3 (tail).** -/
theorem _root_.TameBins.Profile.Tails.tail_goal : TailGoal := by
  intro ϱ hϱ
  obtain ⟨T₀, K, B₀, hT₀, hK, hB₀, hstat⟩ := tail_stat (show 0 < ϱ/8 by positivity)
  set c := 48*B₀
  have hc : 0 ≤ c := by show 0 ≤ 48*B₀; linarith
  set s₀ := 1 + 2*(8+2*c)/ϱ
  have hs₀ : 1 ≤ s₀ := by
    have : 0 ≤ 2*(8+2*c)/ϱ := by positivity
    linarith
  refine ⟨T₀^3 + 2*K + 4, s₀^3, by positivity, fun f D hf hD u w q hW hflat n hν => ?_⟩
  have hw := hW.hw
  have hq := hW.hq
  have : IsProbabilityMeasure (tailLaw f) := hf.prob
  have hφ := hflat.flat hW
  have hD' := hW.h1.dens
  set φ := ext (unitFun f u w q) with hφd
  set ν := n*q with hνd
  have hν0 : 0 ≤ ν := by positivity
  obtain ⟨s, hs0, hνs, hRs⟩ := exists_root hν0
  have hss₀ : s₀ ≤ s := by
    rw [hνs] at hν
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0 hν
  have hs1 : 1 ≤ s := hs₀.trans hss₀
  have hν1 : 1 ≤ ν := by rw [hνs]; nlinarith
  have hνp : 0 < ν := by linarith
  set R := ν^(2/3:ℝ)
  have hR1 : 1 ≤ R := by rw [hRs]; nlinarith
  have hR0 : 0 < R := by linarith
  have hνR : ν/R = s := by rw [hνs, hRs]; field_simp
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    simp only [ν, h0, Nat.cast_zero, zero_mul] at hν1; linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  choose Q q0 q1 q2 q3 using hstat _ _ hD' hφ
  obtain ⟨i1, i2⟩ := TameBins.sub_integral (n := n) hW.piece hf q1 q2
  obtain ⟨m1, m2, m3, m4⟩ := tally_moments (n := n) (ν := tailLaw f)
    (measurableSet_Ico (a := u) (b := u+w))
  rw [hW.real, ← hνd] at m2 m3 m4
  unfold BoundD
  rw [samples_eq_tail]
  have hU0 (X : Fin n → ℝ) : 0 ≤ Q _ (sub u w (inside X (Ico u (u+w))) X) +
      (4/ν+c/R)*((tally X (Ico u (u+w)):ℝ) - ν)^2 := by
    have := q0 _ (sub u w (inside X (Ico u (u+w))) X)
    exact add_nonneg this (mul_nonneg (add_nonneg (by positivity) (div_nonneg hc hR0.le))
      (sq_nonneg _))
  refine ⟨fun X => Q _ (sub u w (inside X (Ico u (u+w))) X) +
    (4/ν+c/R)*((tally X (Ico u (u+w)):ℝ) - ν)^2, hU0, i1.add (m3.const_mul _), ?_, ?_⟩
  · rw [integral_add i1 (m3.const_mul _), integral_const_mul]
    have e2 : (∫ X, ϱ/8*(tally X (Ico u (u+w)):ℝ)^(2/3:ℝ) ∂OracleCount.sampleLaw n (tailLaw f)) ≤
        ϱ/4*R := by
      rw [integral_const_mul]
      have := mean_rpow_le (fun X => Nat.cast_nonneg _) m1 hνp m2
      calc ϱ/8*_ ≤ ϱ/8*(2*R) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have e3 : (4/ν+c/R)*(∫ X, ((tally X (Ico u (u+w)):ℝ) - ν)^2
        ∂OracleCount.sampleLaw n (tailLaw f)) ≤ ϱ/2*R := by
      have hcR : 0 ≤ 4/ν+c/R := add_nonneg (by positivity) (div_nonneg hc hR0.le)
      calc _ ≤ (4/ν+c/R)*(2*ν) := mul_le_mul_of_nonneg_left m4 hcR
        _ = 8 + 2*c*(ν/R) := by field_simp; ring
        _ ≤ ϱ/2*R := by
          rw [hνR, hRs]
          have h1 : (8+2*c)*s₀ ≤ ϱ/2*s₀*s₀ := by
            have : 2*(8+2*c)/ϱ ≤ s₀ := by linarith
            rw [div_le_iff₀ hϱ] at this
            nlinarith
          have h2 : ϱ/2*s₀*s ≤ ϱ/2*s*s := by gcongr
          nlinarith
    have : 0 ≤ ϱ*R := by positivity
    linarith [i2.trans e2]
  · filter_upwards [TameBins.sub_ae hW.piece hf q3] with X hX
    have hS := sub_subSample X u hw
    set N := (inside X (Ico u (u+w))).card
    have hNt : tally X (Ico u (u+w)) = N := rfl
    rw [hNt]
    set Y := sub u w (inside X (Ico u (u+w))) X
    have hQ0 := q0 _ Y
    have hmt (B) (hB : NearD D f X 1 B) : (meets X B (Ico u (u+w)):ℝ) ≤ N := by
      exact_mod_cast meets_le_tally hB.1.1 _
    have p1 : 0 ≤ 4/ν*((N:ℝ)-ν)^2 := by positivity
    have p2 : 0 ≤ c/R*((N:ℝ)-ν)^2 := mul_nonneg (div_nonneg hc hR0.le) (sq_nonneg _)
    have hCR : T₀^3 + 2*K + 4 ≤ (T₀^3 + 2*K + 4)*R := le_mul_of_one_le_right (by positivity) hR1
    have hsplit : (4/ν+c/R)*((N:ℝ)-ν)^2 = 4/ν*((N:ℝ)-ν)^2 + c/R*((N:ℝ)-ν)^2 := by ring
    have hT3 : 0 ≤ T₀^3 := by positivity
    have hCR' : 2*K*R + 4 ≤ (T₀^3 + 2*K + 4)*R := by nlinarith
    rcases lt_or_ge (cube N) T₀ with h2 | h2
    · refine ⟨1, one_pos, fun B hB => ?_⟩
      have h3 : (N:ℝ) ≤ T₀^3 := by
        rw [← cube_pow N]
        exact pow_le_pow_left₀ (cube_nonneg N) h2.le 3
      have := hmt B hB
      linarith
    have hfar : (N:ℝ) < ν/2 ∨ 2*ν < N → (N:ℝ) ≤ 4/ν*((N:ℝ)-ν)^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hνp]
      rintro (h3 | h3) <;> nlinarith
    rcases lt_or_ge (N:ℝ) (ν/2) with h3 | h3
    · refine ⟨1, one_pos, fun B hB => ?_⟩
      have := hfar (.inl h3)
      have := hmt B hB
      linarith
    rcases lt_or_ge (2*ν) N with h4 | h4
    · refine ⟨1, one_pos, fun B hB => ?_⟩
      have := hfar (.inr h4)
      have := hmt B hB
      linarith
    have hN' : (0:ℝ) < N := by linarith
    have hN : 0 < N := by exact_mod_cast hN'
    obtain ⟨W, V, δ, hV0, hδ0, hδ1, hsum, w1, w2, hV⟩ := hX h2
    obtain ⟨τ, hτ, hτB⟩ := count_case hf hD hW hφ hS hn hN h3 h4 hB₀ hK hV0 hδ0 hδ1 hsum w1 w2 hV
    refine ⟨τ, hτ, fun B hB => ?_⟩
    have h5 : (meets X B (Ico u (u+w)):ℝ) ≤ Q _ Y + c/R*((N:ℝ)-ν)^2 + (2*K*R + 4) := hτB B hB
    linarith

end TameBins.Profile.Tails.Tail
