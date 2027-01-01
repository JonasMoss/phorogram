module

public import TameBins.CriticalInterface
import Mathlib.Tactic

/-!
# The laws near index 3/2, and the full contents law

Lemma H8 and the theorem of `oracle/notes/contents-proof.md`. `laws_high_of`: the laws of the contents
tend to the Borel law as the index increases to 3/2 (Lemma 8), given the profile where there are
many observations (Lemma 7). `contents_of`: the full contents law, given this and the law at index
3/2 with an infinite integral. `tame_contents_of`: the same for tame densities.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open OracleCount OracleCount.SharpCount

namespace Contents

variable {ρ : ℕ → ℝ → ℝ} {k : ℕ} {p M L η : ℝ}

/-! ### Lemma 8 -/

/-- The part of the integral beyond `M`, if `s^(1/3) ρ_k(s)` is within `η` of `L` there. -/
theorem far_part (h : IsProfile ρ) (hp : 1 ≤ p) (hp' : p < 3 / 2) (hM : 0 < M)
    (hη : ∀ s ∈ Ioi M, |s ^ (1 / 3 : ℝ) * ρ k s - L| ≤ η) :
    |(1 / p - 2 / 3) * (∫ s in Ioi M, ρ k s * s ^ (-(1 / p))) - L * M ^ (-(1 / p - 2 / 3))| ≤
      η * M ^ (-(1 / p - 2 / 3)) := by
  have hα : 0 < 1 / p - 2 / 3 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  set α := 1 / p - 2 / 3 with hαd
  have hlt : -1 - α < -1 := by linarith
  have hi : IntegrableOn (fun s : ℝ => s ^ (-1 - α)) (Ioi M) := integrableOn_Ioi_rpow_of_lt hlt hM
  have hI : α * ∫ s in Ioi M, s ^ (-1 - α) = M ^ (-α) := by
    rw [integral_Ioi_rpow_of_lt hlt hM, show -1 - α + 1 = -α by ring, neg_div_neg_eq,
      mul_div_cancel₀ _ hα.ne']
  have key : |(∫ s in Ioi M, ρ k s * s ^ (-(1 / p))) - ∫ s in Ioi M, L * s ^ (-1 - α)| ≤
      ∫ s in Ioi M, η * s ^ (-1 - α) := by
    rw [← integral_sub (Laws.int_far h k hp hp' hM) (hi.const_mul L),
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.const_mul η)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all volume fun s hs => ?_))
    have hs0 : 0 < s := hM.trans hs
    have e : ρ k s * s ^ (-(1 / p)) - L * s ^ (-1 - α) =
        (s ^ (1 / 3 : ℝ) * ρ k s - L) * s ^ (-1 - α) := by
      rw [show -(1 / p) = 1 / 3 + (-1 - α) by rw [hαd]; ring, Real.rpow_add hs0]; ring
    rw [e, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hη s hs) (Real.rpow_nonneg hs0.le _)
  rw [integral_const_mul, integral_const_mul] at key
  have h2 := mul_le_mul_of_nonneg_left key hα.le
  rw [← abs_of_pos hα, ← abs_mul, abs_of_pos hα] at h2
  calc _ = |α * ((∫ s in Ioi M, ρ k s * s ^ (-(1 / p))) - L * ∫ s in Ioi M, s ^ (-1 - α))| := by
        rw [mul_sub, ← hI]; ring_nf
    _ ≤ _ := h2
    _ = _ := by rw [← hI]; ring

/-- The part up to `M` is bounded. -/
theorem near_part (h : IsProfile ρ) (hM : 0 ≤ M) : ∃ C : ℝ, ∀ p ∈ Ioo (5 / 4 : ℝ) (3 / 2),
    |∫ s in Ioc 0 M, ρ k s * s ^ (-(1 / p))| ≤ C := by
  refine ⟨∫ s in Ioc 0 M, (ρ 0 s * s ^ (-(1 / (5 / 4)) : ℝ) + ρ 0 s * s ^ (-(1 / (3 / 2)) : ℝ)),
    fun p hp => ?_⟩
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((Laws.int_near (p := 5 / 4) h 0 (by norm_num) hM).add
    (Laws.int_near (p := 3 / 2) h 0 (by norm_num) hM))
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_))
  exact Laws.dominated h k (by linarith [hp.1]) (by norm_num) hp.1.le hp.2.le hs.1

theorem gap_tendsto : Tendsto (fun p : ℝ => 1 / p - 2 / 3) (𝓝[<] (3 / 2)) (𝓝 0) := by
  have : ContinuousAt (fun p : ℝ => 1 / p - 2 / 3) (3 / 2) := by fun_prop (disch := norm_num)
  have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (3 / 2)))
  norm_num at h ⊢
  exact h

/-- The weights near `p = 3/2`. -/
theorem weight_high (h : IsProfile ρ)
    (hL : Tendsto (fun s : ℝ => s ^ (1 / 3 : ℝ) * ρ k s) atTop (𝓝 L)) :
    Tendsto (fun p : ℝ => (1 / p - 2 / 3) * weight ρ p k) (𝓝[<] (3 / 2)) (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨M, hM, h1⟩ : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Ioi M, |s ^ (1 / 3 : ℝ) * ρ k s - L| ≤ ε / 4 := by
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((hL.eventually (Metric.closedBall_mem_nhds L (by positivity : 0 < ε / 4))).and
        (eventually_gt_atTop 0))
    exact ⟨M, (hM M le_rfl).2, fun s hs => (hM s (le_of_lt hs)).1⟩
  obtain ⟨C, hC⟩ := near_part (k := k) h hM.le
  have hpow : Tendsto (fun p : ℝ => M ^ (-(1 / p - 2 / 3))) (𝓝[<] (3 / 2)) (𝓝 1) := by
    have := (Real.continuousAt_const_rpow (a := M) (b := -0) hM.ne').tendsto.comp gap_tendsto.neg
    simpa [Function.comp_def] using this
  have e1 : Tendsto (fun p : ℝ => (1 / p - 2 / 3) * C + ε / 4 * M ^ (-(1 / p - 2 / 3)) +
      |L * M ^ (-(1 / p - 2 / 3)) - L|) (𝓝[<] (3 / 2)) (𝓝 (ε / 4)) := by
    simpa using ((gap_tendsto.mul_const C).add (hpow.const_mul (ε / 4))).add
      ((hpow.const_mul L).sub_const L).abs
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (5 / 4 : ℝ) < 3 / 2),
    e1.eventually_lt_const (by linarith : ε / 4 < ε)] with p hp h2
  have hα : 0 ≤ 1 / p - 2 / 3 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by linarith [hp.1])]; linarith [hp.2]
  have h3 := far_part (k := k) h (by linarith [hp.1]) hp.2 hM h1
  have h4 : |(1 / p - 2 / 3) * ∫ s in Ioc 0 M, ρ k s * s ^ (-(1 / p))| ≤ (1 / p - 2 / 3) * C := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (hC p hp) hα
  have h5 : weight ρ p k = (∫ s in Ioc 0 M, ρ k s * s ^ (-(1 / p))) +
      ∫ s in Ioi M, ρ k s * s ^ (-(1 / p)) := by
    rw [weight, ← Ioc_union_Ioi_eq_Ioi hM.le, setIntegral_union
      (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (Laws.int_near h k (by linarith [hp.1]) hM.le)
      (Laws.int_far h k (by linarith [hp.1]) hp.2 hM)]
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ h2
  rw [h5, mul_add]
  set A := (1 / p - 2 / 3) * ∫ s in Ioc 0 M, ρ k s * s ^ (-(1 / p))
  set B := (1 / p - 2 / 3) * ∫ s in Ioi M, ρ k s * s ^ (-(1 / p))
  set m := L * M ^ (-(1 / p - 2 / 3))
  calc |A + B - L| = |A + (B - m) + (m - L)| := by ring_nf
    _ ≤ |A| + |B - m| + |m - L| := abs_add_three _ _ _
    _ ≤ _ := by gcongr

end Contents

open Contents in
/-- **Lemma 8.** The laws tend to the Borel law as the index increases to 3/2. -/
theorem laws_high_of (h : ProfileHigh) : LawsHigh := by
  intro ρ hρ k hk
  have h1 := (weight_high hρ (h ρ hρ k)).div (weight_high hρ (h ρ hρ 0))
    (by simpa [mass₀] using countC_pos.ne')
  have e : countC * mass₀ k / (countC * mass₀ 0) = borelMass k := by
    rw [mul_div_mul_left _ _ countC_pos.ne']
    simp [mass₀, show k ≠ 0 by omega]
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 3 / 2)] with p hp
  have h2 : 1 / p - 2 / 3 ≠ 0 := by
    refine ne_of_gt ?_
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by linarith [hp.1])]; linarith [hp.2]
  simp only [Pi.div_apply, lawOf, hp.1.ne', ite_false]
  exact mul_div_mul_left _ _ h2

/-! ### The full contents law -/

namespace Contents

/-- A weaker property is also likely. -/
theorem likely_mono {f : ℝ → ℝ} {D : Set ℝ} (hf : Density f) {A A' : ℕ → List ℕ → Prop}
    (h : Likely f D A) (hA : ∀ n c, A n c → A' n c) : Likely f D A' := by
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h
  have := hf.prob_samples n
  exact measureReal_mono (fun X hX hX' => hX ⟨hX'.1, fun c hc => hA n c (hX'.2 c hc)⟩)
    (measure_ne_top _ _)

open Assembly in
/-- `low_of` for the laws of fixed functions `ρ`. The proof is the same. -/
theorem low_law_of {ρ : ℕ → ℝ → ℝ} (hρ : IsProfile ρ) {f : ℝ → ℝ} {D : Set ℝ} (hf : Shape f)
    (hl : LogShape f) (hD : IsDomain f D) (h2 : index f < 3 / 2) {ε : ℝ} (hε : 0 < ε) :
    Likely f D fun _ c => ∑' k, |share c (k + 1) - lawOf ρ (index f).toReal (k + 1)| ≤ ε := by
  obtain ⟨hw, hq, -⟩ := laws_goal ρ hρ
  rcases (one_le_index f).eq_or_lt with h1 | h1
  · refine likely_mono hf.density (sparse_law f D hf hl hD h1.symm ε hε) fun n c h => ?_
    simpa only [← h1, ENNReal.toReal_one, lawOf, ite_true] using h.2
  · obtain ⟨hp1, hp2⟩ := index_real h1 h2
    obtain ⟨g1, g2⟩ := hq _ ⟨hp1.le, hp2⟩
    obtain ⟨g3, g4⟩ := hw _ ⟨hp1, hp2⟩
    exact law_of_window hρ hf hl hD h1 h2 g3 g4 g1 g2 hε

/-- The family of laws: `lawOf ρ` below 3/2, and the Borel law from 3/2 on. -/
def full (ρ : ℕ → ℝ → ℝ) (p : ℝ≥0∞) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if p < 3 / 2 then lawOf ρ p.toReal k else borelMass k

theorem full_low {ρ : ℕ → ℝ → ℝ} {p : ℝ≥0∞} {k : ℕ} (hk : k ≠ 0) (hp : p < 3 / 2) :
    full ρ p k = lawOf ρ p.toReal k := by simp [full, hk, hp]

theorem full_high {ρ : ℕ → ℝ → ℝ} {p : ℝ≥0∞} (k : ℕ) (hp : 3 / 2 ≤ p) :
    full ρ p k = borelMass k := by
  by_cases hk : k = 0 <;> simp [full, hk, hp.not_gt]

theorem real_mem {p : ℝ≥0∞} (h1 : 1 ≤ p) (h2 : p < 3 / 2) : p.toReal ∈ Ico (1 : ℝ) (3 / 2) := by
  have ht : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine ⟨?_, ?_⟩
  · simpa using ENNReal.toReal_mono h2.ne_top h1
  · simpa using ENNReal.toReal_strict_mono ht h2

/-- **Continuity on `[1, ∞]`.** -/
theorem full_cont (h : LawsHigh) {ρ : ℕ → ℝ → ℝ} (hρ : IsProfile ρ) {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (fun p => full ρ p k) (Ici 1) := by
  have hk0 : k ≠ 0 := by omega
  have ht : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by finiteness
  intro p hp
  rcases lt_trichotomy p (3 / 2) with h1 | rfl | h1
  · have h2 : ContinuousWithinAt (fun p : ℝ≥0∞ => lawOf ρ p.toReal k) (Ici 1 ∩ Iio (3 / 2)) p :=
      ((laws_goal ρ hρ).2.2 k hk _ (real_mem hp h1)).comp
        (ENNReal.continuousAt_toReal h1.ne_top).continuousWithinAt fun q hq => real_mem hq.1 hq.2
    refine ((continuousWithinAt_inter (Iio_mem_nhds h1)).1 h2).congr_of_eventuallyEq ?_
      (full_low hk0 h1)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with q hq using full_low hk0 hq
  · have h2 : ContinuousWithinAt (fun p => full ρ p k) (Ici (3 / 2)) (3 / 2) :=
      (continuousWithinAt_const (b := borelMass k)).congr (fun q hq => full_high k hq)
        (full_high k le_rfl)
    have h3 : ContinuousWithinAt (fun p => full ρ p k) (Iio (3 / 2)) (3 / 2) := by
      have h4 : Tendsto ENNReal.toReal (𝓝[<] (3 / 2)) (𝓝[<] (3 / 2 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using (ENNReal.continuousAt_toReal ht).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio (3 / 2)))
        · filter_upwards [self_mem_nhdsWithin] with q hq
          simpa using ENNReal.toReal_strict_mono ht hq
      rw [ContinuousWithinAt, full_high k le_rfl]
      refine ((h ρ hρ k hk).comp h4).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq using (full_low hk0 hq).symm
    exact (h3.union h2).mono fun q _ => lt_or_ge q (3 / 2)
  · refine (ContinuousAt.congr (f := fun _ => borelMass k) continuousAt_const
      ?_).continuousWithinAt
    filter_upwards [lt_mem_nhds h1] with q hq using (full_high k (le_of_lt hq)).symm

end Contents

open Contents in
/-- **The full contents law**, from the law at index 3/2 with an infinite integral and the limit of
the laws there. -/
theorem contents_of (h : CriticalLaw) (h' : LawsHigh) : ContentsLaw := by
  obtain ⟨ρ, hρ⟩ := profile_goal
  refine ⟨full ρ, fun p hp => ?_, fun k hk => ?_, fun p hp k _ => full_high k hp,
    fun k hk => full_cont h' hρ hk, fun f D hf hl hD hs ε hε => ?_⟩
  · rcases lt_or_ge p (3 / 2) with h1 | h1
    · obtain ⟨g1, g2⟩ := (laws_goal ρ hρ).2.1 _ (real_mem hp h1)
      refine ⟨fun k => ?_, by simpa only [full_low (Nat.succ_ne_zero _) h1] using g2⟩
      rcases k with - | k
      · simp [full]
      · rw [full_low k.succ_ne_zero h1]; exact g1 k
    · simp only [full_high _ h1]
      have h2 := (hasSum_nat_add_iff' (f := borelMass) 1).2 hasSum_borelMass
      exact ⟨borelMass_nonneg, by simpa using h2⟩
  · have h1 : (1 : ℝ≥0∞) < 3 / 2 := by
      rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]; norm_num
    rw [full_low (by omega) h1]
    simp [lawOf]
  · rcases lt_or_ge (index f) (3 / 2) with h1 | h1
    · simpa only [full_low (Nat.succ_ne_zero _) h1] using low_law_of hρ hf hl hD h1 hε
    simp only [full_high _ h1]
    by_cases hi : Integrable (rate f)
    · obtain ⟨κ, -, h2⟩ := count_law
      exact likely_mono hf.density ((h2 f D hf hD hs hi).2 ε hε) fun n c h3 => h3.2
    · exact h f D hf hl hD (h1.eq_or_lt.resolve_right fun h2 =>
        hi (rate_integrable_of_index hf h2)).symm hi ε hε

/-- **The same for tame densities**: definable in an o-minimal structure with `exp`. There is one
family of laws for all such structures. -/
theorem tame_contents_of.{u, v} (h : ContentsLaw) : ∃ π : ℝ≥0∞ → ℕ → ℝ,
    (∀ p, 1 ≤ p → (∀ k, 0 ≤ π p k) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
    (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
    (∀ p, 3 / 2 ≤ p → ∀ k, 1 ≤ k → π p k = borelMass k) ∧
    (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Ici 1)) ∧
    ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], OMinimal L → DefinableFun L Real.exp →
      ∀ f D, DefinableFun L f → Density f → IsDomain f D → (∃ x, deriv f x ≠ 0) →
        ∀ ε : ℝ, 0 < ε → Likely f D fun _ c =>
          ∑' k, |share c (k + 1) - π (index f) (k + 1)| ≤ ε := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := h
  exact ⟨π, h1, h2, h3, h4, fun L _ hL he f D hf hd =>
    h5 f D (tame_shape L hL f hf hd) (tame_logShape L hL he f hf hd)⟩

end TameBins.Profile.Tails
