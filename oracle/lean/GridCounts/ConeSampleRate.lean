module
public import GridCounts.ConeFixedBlocks
public import GridCounts.ConeSampleKnot
public import GridCounts.ConeSamplePacking
import Mathlib.Tactic

/-! # A common knot on the physical grid for the fixed sample

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Measure the length
of the test interval in units of an upper bound W on the local scale.
All hypotheses on sample size, mesh and the recorded interval are
finite inequalities. The constants are uniform in the price and target.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem fixed_sample_rate {m M : ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) :
    ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K ∧
    ∀ {n : ℕ} {a δ A B L U σ W d : ℝ},
      0 < n → 0 ≤ A → A ≤ B → B ≤ 1 → (densLaw f).real (Ioc A B) ≤ 1/2 →
      A ≤ L → U ≤ B → 0 < W → L+W*d ≤ U → 0 < δ → K ≤ (n:ℝ)*δ →
      σ ≠ 0 → PhysicalSlope A B σ f →
      (∀ x ∈ Icc A B, ∃ h : ℝ, δ*K ≤ h ∧ h ≤ W ∧ (n:ℝ)*h^3*σ^2 = f x) →
      (iidLaw (densLaw f) n).real {w | ¬ SampleKnot f n (draw n w) a δ A B L U σ} ≤
        C * exp (-c*√d) := by
  obtain ⟨C,p,J,hC,hp,hJ,hmiss⟩ := fixed_blocks_miss hf hm hl hu
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hM := hm.trans_le ((hl 0 h0).trans (hu 0 h0))
  let K := max J (10^11)
  let t := m/(2*M)
  let c := min (1/8*p) (t*1/4)
  have ht : 0 < t := by unfold t; positivity
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let C' := max (C * (1+16*1/t)) (exp (c*K))
  have hK : J ≤ K := le_max_left _ _
  refine ⟨C',c,K,(exp_pos _).trans_le (le_max_right _ _),hc,hJ.trans hK,?_⟩
  intro n a δ A B L U σ W d hn ha hab hb hmass hL hU hw hlen hδ hcount hσ hs hscale
  rcases le_total (√d) K with hsmall|hlarge
  · refine (measureReal_mono (subset_univ _)).trans ?_
    rw [probReal_univ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    rw [← exp_add,one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left hsmall hc.le]
  have hd : 513^2 ≤ d := by
    have hk : 513 ≤ √d := le_trans (by norm_num : (513:ℝ) ≤ 10^11)
      ((le_max_right _ _).trans hlarge)
    have hd' := Real.sqrt_pos.mp (show 0 < √d by linarith)
    exact (pow_le_pow_left₀ (by norm_num) hk 2).trans_eq (sq_sqrt hd'.le)
  obtain ⟨r,V,hlo,hhi,he,hdj,hv⟩ := pack_sample_blocks a ha hb hL hU hw hd hlen
    hδ hJ (hK.trans hcount) hscale
  have hfail := hmiss V hn ha hab hmass (hK.trans hlarge) he hdj
  have hrate := Trial.sqrt_rate (zero_le_one.trans hC)
    (by norm_num : (0:ℝ) < 1/8) zero_lt_one zero_lt_one hp ht
    (d := d) (r := r) (R := √d) (by linarith only [hlo]) (by simpa using hhi)
    (by simp) hfail
  refine (measureReal_mono ?_).trans (hrate.2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
  rintro w hbad ⟨i,t,htip⟩
  obtain ⟨hy,ho,hm',hl',hu'⟩ := hv i
  exact hbad ((V i).forces hn hf (fun x hx => hm.trans_le (hl x hx)) hs hσ
    hy ho hm' hl' hu' htip)

end OracleCount.GridCone
