module

public import TameBins.SparseProbConst
public import TameBins.SparseProbFew
public import TameBins.SparseProbGreedy
import Mathlib.Tactic

/-!
# The sparse law, probability: one far region

P7 of the note and the section after it: `prob_goal : ProbGoal`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse
open OracleCount

namespace Prob

theorem map_prob {f : ℝ → ℝ} (hf : Density f) (n : ℕ) (r₀ : ℝ) :
    IsProbabilityMeasure ((tailLaw f).map (place f n r₀)) := by
  have := hf.tail
  exact (Measure.isProbabilityMeasure_map_iff (place_cont hf).measurable.aemeasurable).2 this

/-- A property of the places is at most as likely as for a sample from their law. -/
theorem transfer {f : ℝ → ℝ} (hf : Density f) (n : ℕ) (r₀ : ℝ) (S : Set (Fin n → ℝ)) :
    samples f n {X | (fun i => place f n r₀ (X i)) ∈ S} ≤
      sampleLaw n ((tailLaw f).map (place f n r₀)) S := by
  have := hf.tail
  have hm := (place_cont (n := n) (r₀ := r₀) hf).measurable
  have := map_prob hf n r₀
  rw [samples_eq_tail, sampleLaw, sampleLaw,
    ← Measure.pi_map_pi (f := fun _ => place f n r₀) fun _ => hm.aemeasurable]
  exact Measure.le_map_apply (Measurable.of_eval fun i =>
    hm.comp (measurable_pi_apply i)).aemeasurable S

theorem transfer_real {f : ℝ → ℝ} (hf : Density f) (n : ℕ) (r₀ : ℝ) (S : Set (Fin n → ℝ)) :
    (samples f n).real {X | (fun i => place f n r₀ (X i)) ∈ S} ≤
      (sampleLaw n ((tailLaw f).map (place f n r₀))).real S := by
  have := hf.tail
  have := map_prob hf n r₀
  exact ENNReal.toReal_mono (measure_ne_top _ _) (transfer hf n r₀ S)

/-- The number of points near the ends is small. -/
theorem border_tendsto {Y : ℕ → ℝ} (hY : Tendsto Y atTop atTop) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    Tendsto (fun n => (3 / 2 : ℝ) ^ (-(3 * ε * Y n)) * Real.exp (ε * Y n + 5 / 2 * T))
      atTop (𝓝 0) := by
  have h0 : 1 / 3 < Real.log (3 / 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    refine (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) three_ne_zero).1 ?_
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h1 : 0 < (3 * Real.log (3 / 2) - 1) * ε := mul_pos (by linarith) hε
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hY.const_mul_atTop h1)).const_mul
    (Real.exp (5 / 2 * T))
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  rw [Function.comp, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem lastIn_eq_zero {n : ℕ} (r₀ : ℝ) (r₁ : EReal) (X : Fin n → ℝ) (P : Bins) {k : ℕ}
    (hk : n < k) : lastIn r₀ r₁ X P k = 0 := by
  rw [lastIn]
  refine (Set.ncard_eq_zero (P.finite_toSet.subset (Set.sep_subset _ _))).2 ?_
  refine Set.eq_empty_iff_forall_notMem.2 fun e he => ?_
  have h1 := he.2.1
  rw [tally_Ico] at h1
  have h2 := tally_le X (Ico e.1 e.2)
  have h3 : tally X (Ico e.1 e.2) = k := by exact_mod_cast h1
  omega

/-- The last step: from the greedy bins to the sparse law. -/
theorem combine {a g q : ℕ → ℝ} {L γ η ε T Y : ℝ} {k₀ : ℕ} (ha : Summable a) (hg : ∀ k, 0 ≤ g k)
    (hgs : HasSum g L) (hq : ∀ k, 0 ≤ q k) (hqs : HasSum q 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hY : 0 < Y) (hε : 0 < ε) (hε1 : ε < 1) (hT : T = (1 - ε) * Y)
    (h1 : |L / T - γ| ≤ η) (h2 : ∀ k < k₀, |g k / T - γ * q k| ≤ η)
    (h3 : 1 - ε ≤ ∑ k ∈ Finset.range k₀, q k) (h4 : (2 * k₀ + 1) * η ≤ ε)
    (h5 : ∑' k, |a k - g k| ≤ 8 * ε * Y) : ∑' k, |a k - γ * q k * Y| ≤ 12 * ε * Y := by
  have hT0 : 0 < T := by rw [hT]; exact mul_pos (by linarith) hY
  obtain ⟨s1, h6⟩ := sum_sizes hg hgs hq hqs hγ hγ1 hT0 h1 h2 h3 h4
  have s2 : Summable fun k => |a k - g k| := (ha.sub hgs.summable).abs
  have s3 : Summable fun k => γ * (Y - T) * q k := hqs.summable.mul_left _
  have hYT : Y - T = ε * Y := by rw [hT]; ring
  have h7 : ∀ k, |a k - γ * q k * Y| ≤ |a k - g k| + |g k - γ * q k * T| + γ * (Y - T) * q k :=
    fun k => by
      have e : a k - γ * q k * Y = (a k - g k) + (g k - γ * q k * T) + -(γ * (Y - T) * q k) := by
        ring
      have h8 : 0 ≤ γ * (Y - T) * q k := mul_nonneg (mul_nonneg hγ (by rw [hYT]; positivity)) (hq k)
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_neg, abs_of_nonneg h8]
  have s4 := (s2.add s1).add s3
  have h8 : ∑' k, |a k - γ * q k * Y| ≤ _ :=
    Summable.tsum_le_tsum h7 (s4.of_nonneg_of_le (fun _ => abs_nonneg _) h7) s4
  rw [(s2.add s1).tsum_add s3, s2.tsum_add s1, tsum_mul_left, hqs.tsum_eq, hYT] at h8
  have h9 : ε * T ≤ ε * Y := by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    rw [hT]; nlinarith
  have h10 : γ * (ε * Y) ≤ 1 * (ε * Y) := mul_le_mul_of_nonneg_right hγ1 (by positivity)
  linarith

theorem gamma_le : √(Real.exp 1) / 2 ≤ 1 := by
  have : √(Real.exp 1) ≤ 2 := by
    rw [Real.sqrt_le_left two_pos.le]; linarith [Real.exp_one_lt_d9]
  linarith

end Prob

open Prob

/-- **Probability.** The deterministic comparison with the greedy rule gives the sparse law of the
bins in one far region. -/
theorem prob_goal : ProbGoal := by
  intro hD ε hε
  set e := min (ε / 12) (1 / 50) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 50 := min_le_right _ _
  have he2 : 12 * e ≤ ε := by linarith [min_le_left (ε / 12) (1 / 50 : ℝ)]
  obtain ⟨B, M, T, K, μ₀, ν, μ, δ, hc⟩ := exists_constants he0 he1
  obtain ⟨hν, hμ⟩ := const_pos hc
  refine ⟨δ, hc.delta.1, hc.delta.2, fun f D z r₀ r₁ Y hF hYn hY => ?_⟩
  have hf : Density f := hF.exists.choose_spec.density
  have := hf.tail
  have hYT := tendsto_length hY
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 1 - e ≤ ∑ k ∈ Finset.range k₀, sparse (k + 1) :=
    (Greedy.hasSum_sparse.tendsto_sum_nat.eventually
      (Ici_mem_nhds (show 1 - e < 1 by linarith))).exists
  set η := e / (2 * k₀ + 1)
  have hη : 0 < η := by positivity
  have hη1 : (2 * k₀ + 1) * η ≤ e := by simp only [η]; exact (by field_simp : _ = e).le
  have hp : ∀ n, IsProbabilityMeasure ((tailLaw f).map (place f n (r₀ n))) := fun n =>
    map_prob hf n (r₀ n)
  have t1 := typical_fail (hF.mono fun n h => Prob.spread h) hYT hYn he0 (by linarith) hη k₀
  have t2 := border_tendsto hYT he0 T
  filter_upwards [hF, eventually_large hY he0 hc.delta.1 hμ hν, hYT.eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * (B + 3 : ℝ) ^ 2),
    t1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 he0)), t2.eventually (ge_mem_nhds he0),
    err_tendsto.eventually (ge_mem_nhds he0)] with n g1 g2 g3 g4 g5 g6 g7
  have hprob := hp n
  set V := place f n (r₀ n)
  set Λ := sampleLaw n ((tailLaw f).map V)
  have hsp : IsProbabilityMeasure (samples f n) := by
    rw [samples_eq_tail]; infer_instance
  let S₁ : Set (Fin n → ℝ) :=
    {Z | 4 * e * Y n < num (pts (Y n) Z) (loose (pts (Y n) Z) e (Y n) B M T K μ₀)}
  let S₂ : Set (Fin n → ℝ) :=
    {Z | ¬Greedy.Typical η k₀ ((1 - e) * Y n) (pts (Y n) Z ∩ Ioc 0 ((1 - e) * Y n))}
  have b1 : (samples f n).real {X | (fun i => V (X i)) ∈ S₁} ≤ e + e :=
    (transfer_real hf n (r₀ n) S₁).trans ((loose_fail (Prob.spread g1) hc g4 g3).trans (by gcongr))
  have b2 : (samples f n).real {X | (fun i => V (X i)) ∈ S₂} ≤ e :=
    (transfer_real hf n (r₀ n) S₂).trans (ENNReal.toReal_le_of_le_ofReal he0.le g5)
  have b3 := (err_fail hf (Nat.lt_of_lt_of_le one_pos g1.one_le) (r₀ n)).trans g7
  have b4 : (samples f n).real {X | ¬Function.Injective X} = 0 := by
    rw [measureReal_def, show samples f n {X | ¬Function.Injective X} = 0 from
      ae_injective f n, ENNReal.toReal_zero]
  refine (measureReal_mono (h₂ := measure_ne_top _ _) (fun X hX => ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add b1 b2)) b3)) b4.le).trans
        (by linarith)))
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_not, S₁, S₂, not_lt] at hno
  obtain ⟨⟨⟨h1, l, h2, h3, h4⟩, h5⟩, h6⟩ := hno
  obtain ⟨τ, hτ, h7⟩ := hD f D n δ z (r₀ n) (r₁ n) (Y n) g1 e B M T K μ₀ ν μ hc _ g2 X h6 h5
  refine hX ⟨τ, hτ, fun P hP => ?_⟩
  have hm := marks_eq g1 X
  have h8 : Greedy.Upto (marks f (r₀ n) (r₁ n) X) ((1 - e) * Y n) l := by
    rw [hm]; exact h2.congr (by rw [inter_assoc, inter_self])
  have h9 := h7 P hP l h8
  rw [hm] at h9
  have h10 : ∑' k, |(lastIn (r₀ n) (r₁ n) X P (k + 1) : ℝ) - Greedy.sizeCount l (k + 1)| ≤
      8 * e * Y n := by
    refine h9.trans ?_
    change 2 * (num (pts (Y n) fun i => V (X i))
      (loose (pts (Y n) fun i => V (X i)) e (Y n) B M T K μ₀) : ℝ) ≤ _
    linarith
  obtain ⟨u, -, h11, -⟩ := h8
  refine (combine (k₀ := k₀) (η := η) ?_ (fun k => Nat.cast_nonneg _)
    (hasSum_sizeCount (bins_pos h11)) (fun k => Greedy.sparse_nonneg _) Greedy.hasSum_sparse
    (by positivity) gamma_le g3 he0 (by linarith) rfl h3 (fun k hk => h4 (k + 1) (by omega) hk)
    hk₀ hη1 h10).trans (mul_le_mul_of_nonneg_right he2 g3.le)
  refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk => ?_
  rw [lastIn_eq_zero _ _ _ _ (by have := Finset.mem_range.not.1 hk; omega), Nat.cast_zero]

end TameBins.Sparse
