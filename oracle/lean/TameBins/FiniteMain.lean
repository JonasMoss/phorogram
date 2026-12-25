module

public import TameBins.FiniteSample
public import TameBins.ExampleSlope
import Mathlib.Tactic

/-!
# The count law from its parts

The short pieces are treated by Markov's inequality, the windows and the flat intervals one by one.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins
namespace Finite
open OracleCount (Bins occupied sizeCount meets borelMass borelMass_zero hasSum_borelMass)
open OracleCount.SharpCount (countC countC_pos)

variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {W F : Finset (ℝ × ℝ)} {S : ℕ → ℝ × ℝ} {M : ℕ → ℝ}
  {η θ C : ℝ}

theorem rate_nonneg (hf : Density f) (x : ℝ) : 0 ≤ rate f x :=
  Real.rpow_nonneg (mul_nonneg (hf.nonneg x) (abs_nonneg _)) _

/-- A density that is not a step function has a positive integral of the rate. -/
theorem rate_pos (hf : Shape f) (hi : Integrable (rate f)) (h : ∃ x, deriv f x ≠ 0) :
    0 < ∫ x, rate f x := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨b, hab, hb⟩ := exists_gap Z a
  have hc : Curved f a b := by
    rcases hZ a b hab hb with h | ⟨c, -, h⟩ | h
    · exact (ha (deriv_eq_zero_of_flat hab h)).elim
    · exact (ha (deriv_eq_zero_of_flat hab h)).elim
    · exact h
  rw [integral_pos_iff_support_of_nonneg (rate_nonneg hf.density) hi]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo a b) fun x hx => ?_)
  · rw [Real.volume_Ioo]; simpa using hab
  · exact (Real.rpow_pos_of_pos (mul_pos (hc.pos x hx) (abs_pos.2 (hc.slope x hx))) _).ne'

/-- Disjoint windows have at most the whole integral. -/
theorem windows_le (hf : Density f) (hi : Integrable (rate f)) (h : Exhaustion f η W F S M) :
    ∑ q ∈ W, ∫ x in q.1..q.1 + q.2, rate f x ≤ ∫ x, rate f x := by
  have e : ∀ q ∈ W, ∫ x in q.1..q.1 + q.2, rate f x = ∫ x in Ioc q.1 (q.1 + q.2), rate f x :=
    fun q hq => intervalIntegral.integral_of_le (by linarith [(h.window q hq).1])
  rw [Finset.sum_congr rfl e, ← integral_biUnion_finset W (fun _ _ => measurableSet_Ioc) ?_
    fun _ _ => hi.integrableOn]
  · exact setIntegral_le_integral hi (.of_forall (rate_nonneg hf))
  · intro p hp q hq hne
    refine disjoint_left.2 fun x hx hy => ?_
    rcases (h.disjoint p hp q hq).resolve_left hne with h | h
    · linarith [hx.2, hy.1]
    · linarith [hx.1, hy.2]

/-- Almost every sample has best contents, and bins that belong to them. -/
theorem ae_links (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    ∀ᵐ X ∂samples f n, (best f D X).Nonempty ∧ ∀ c ∈ best f D X, ∀ τ : ℝ, 0 < τ →
      ∃ B, NearD D f X τ B ∧ occupied X B = c.length ∧
        ∀ k, 1 ≤ k → sizeCount X B k = c.count k := by
  obtain ⟨a, ha, -⟩ := hf.exists_lt hD
  filter_upwards [ae_best_nonempty hf hD n, ae_injective f n, ae_not_last hf D n] with X h1 h2 h3
  exact ⟨h1.1, fun c hc τ hτ =>
    exists_nearD hf.integrable hD.interval ⟨a, ha⟩ h2 h3 hc hτ⟩

/-- **Markov's inequality for the short pieces.** -/
theorem few_pieces (hf : Density f) (hD : IsDomain f D) (hC : 0 < C)
    (hfew : ∀ a b M : ℝ, a ≤ b → MonoPiece f a b → (∀ x ∈ Ioo a b, f x ≤ M) → ∀ n : ℕ,
      MeetD D f n (Ioo a b) (C * (n * ((b - a) * M)) ^ (2 / 3 : ℝ)))
    (h : Exhaustion f η W F S M) (hθ : 0 < θ) (hn : 0 < n) :
    samples f n {X | ¬∃ U : ℕ → ℝ, (∀ k, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      (meets X B (Ioo (S k).1 (S k).2) : ℝ) ≤ U k) ∧
        ∀ A : Finset ℕ, ∑ k ∈ A, U k ≤ θ * (n : ℝ) ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * η / θ) := by
  have hR0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  choose U u1 u2 u3 using fun k => hfew (S k).1 (S k).2 (M k) (h.piece k).1 (h.piece k).2.1
    (h.piece k).2.2 n
  have hcost (k) : (n * (((S k).2 - (S k).1) * M k)) ^ (2 / 3 : ℝ) =
      (n : ℝ) ^ (2 / 3 : ℝ) * (((S k).2 - (S k).1) * M k) ^ (2 / 3 : ℝ) :=
    Real.mul_rpow (Nat.cast_nonneg n) (mul_nonneg (sub_nonneg.2 (h.piece k).1) (h.bound k))
  have h0 (k) : 0 ≤ (((S k).2 - (S k).1) * M k) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (sub_nonneg.2 (h.piece k).1) (h.bound k)) _
  simp only [hcost] at u2
  set R := (n : ℝ) ^ (2 / 3 : ℝ)
  have hU0 : ∀ᵐ X ∂samples f n, ∀ k, 0 ≤ U k X := by
    filter_upwards [ae_links hf hD n, ae_all_iff.2 u3] with X hX hX' k
    obtain ⟨c, hc⟩ := hX.1
    obtain ⟨τ, hτ, h1⟩ := hX' k
    obtain ⟨B, hB, -⟩ := hX.2 c hc τ hτ
    exact (Nat.cast_nonneg _).trans (h1 B hB)
  let V : (Fin n → ℝ) → ℝ≥0∞ := fun X => ∑' k, ENNReal.ofReal (U k X)
  have hVm : AEMeasurable V (samples f n) :=
    AEMeasurable.tsum fun k => (u1 k).aemeasurable.ennreal_ofReal
  have hV : ∫⁻ X, V X ∂samples f n ≤ ENNReal.ofReal (C * R * η) := by
    rw [lintegral_tsum fun k => (u1 k).aemeasurable.ennreal_ofReal]
    calc _ ≤ ∑' k, ENNReal.ofReal (C * (R * (((S k).2 - (S k).1) * M k) ^ (2 / 3 : ℝ))) := by
          refine tsum_le_tsum fun k => ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (u1 k) (hU0.mono fun X hX => hX k)]
          exact ENNReal.ofReal_le_ofReal (u2 k)
      _ = ENNReal.ofReal (∑' k, C * (R * (((S k).2 - (S k).1) * M k) ^ (2 / 3 : ℝ))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by have := h0 k; positivity)
            ((h.summable.mul_left _).mul_left _)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left, tsum_mul_left, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left h.small (by positivity)
  have hθR : 0 < θ * R := by positivity
  have hsub : {X | ¬∃ U : ℕ → ℝ, (∀ k, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      (meets X B (Ioo (S k).1 (S k).2) : ℝ) ≤ U k) ∧
        ∀ A : Finset ℕ, ∑ k ∈ A, U k ≤ θ * R} ≤ᵐ[samples f n]
      {X | ENNReal.ofReal (θ * R) ≤ V X} := by
    filter_upwards [hU0, ae_all_iff.2 u3] with X h1 h2 h3
    by_contra h4
    refine h3 ⟨fun k => U k X, h2, fun A => ?_⟩
    have h4 : V X < ENNReal.ofReal (θ * R) := not_le.1 h4
    have h5 := (sum_le_tsum A).trans_lt h4
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => h1 k] at h5
    exact ((ENNReal.ofReal_lt_ofReal_iff hθR).1 h5).le
  refine (measure_mono_ae hsub).trans ((meas_ge_le_lintegral_div hVm (by simpa using hθR)
    ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hV _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hθR]
  congr 1
  field_simp

/-- The limit, from bounds for the probability of the exceptional samples. -/
theorem likely (hf : Shape f) (hD : IsDomain f D) (hi : Integrable (rate f))
    (hI : 0 < ∫ x, rate f x) (hA : WindowGoal) (hB : FewGoal) (hC : FlatGoal) (hE : ExhaustGoal)
    {ε : ℝ} (hε : 0 < ε) : Likely f D fun n c =>
      |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - countC * ∫ x, rate f x| ≤ ε ∧
      ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε := by
  have hd := hf.density
  have hcC := countC_pos
  obtain ⟨C, hC0, hfew⟩ := hB
  set I := ∫ x, rate f x
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - ε / 4 ≤ ∑ k ∈ Finset.range K, borelMass (k + 1) := by
    have hps : HasSum (fun k => borelMass (k + 1)) 1 := by
      have := (hasSum_nat_add_iff' (f := borelMass) 1).mpr hasSum_borelMass
      simpa [borelMass_zero] using this
    exact (Tendsto.eventually_const_le (by linarith : 1 - ε / 4 < 1) hps.tendsto_sum_nat).exists
  obtain ⟨θ, hθ, hθ1, hθ2, hθ3⟩ : ∃ θ : ℝ, 0 < θ ∧ 5 * θ ≤ ε ∧ 5 * θ ≤ countC * I / 2 ∧
      9 * θ ≤ ε / (4 * (K + 1)) * (countC * I / 2) := by
    refine ⟨min (min (ε / 5) (countC * I / 2 / 5)) (ε / (4 * (K + 1)) * (countC * I / 2) / 9),
      by positivity, ?_, ?_, ?_⟩
    · linarith [(min_le_left (min (ε / 5) (countC * I / 2 / 5)) (ε / (4 * (K + 1)) *
        (countC * I / 2) / 9)).trans (min_le_left _ _)]
    · linarith [(min_le_left (min (ε / 5) (countC * I / 2 / 5)) (ε / (4 * (K + 1)) *
        (countC * I / 2) / 9)).trans (min_le_right _ _)]
    · linarith [min_le_right (min (ε / 5) (countC * I / 2 / 5)) (ε / (4 * (K + 1)) *
        (countC * I / 2) / 9)]
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun δ hδ => ?_⟩
  let η := min (θ / countC) (δ * θ / (2 * C))
  have hη : 0 < η := by positivity
  have hη1 : countC * η ≤ θ := by
    have := min_le_left (θ / countC) (δ * θ / (2 * C))
    rw [mul_comm]; exact (le_div_iff₀ hcC).1 this
  have hη2 : C * η / θ ≤ δ / 2 := by
    have := min_le_right (θ / countC) (δ * θ / (2 * C))
    rw [div_le_iff₀ hθ]
    have h1 := (le_div_iff₀ (by positivity)).1 this
    linarith
  obtain ⟨W, F, S, M, h⟩ := hE f hf hi η hη
  have hw1 : countC * I - θ ≤ countC * ∑ q ∈ W, ∫ x in q.1..q.1 + q.2, rate f x := by
    have := mul_le_mul_of_nonneg_left h.rate hcC.le
    rw [mul_add] at this
    linarith
  have hw2 := mul_le_mul_of_nonneg_left (windows_le hd hi h) hcC.le
  -- the exceptional samples
  let P : ℝ × ℝ → ∀ n : ℕ, Set (Fin n → ℝ) := fun q n => {X | ¬∃ τ : ℝ, 0 < τ ∧
    ∀ B, NearD D f X τ B → InsideLaw f q.1 q.2 (θ / (W.card + 1)) K X B}
  let Q : ℝ × ℝ → ∀ n : ℕ, Set (Fin n → ℝ) := fun q n => {X | ¬∃ τ : ℝ, 0 < τ ∧
    ∀ B, NearD D f X τ B →
      (meets X B (Ioo q.1 q.2) : ℝ) ≤ θ / (F.card + 1) * (n : ℝ) ^ (2 / 3 : ℝ)}
  have hP : Tendsto (fun n => ∑ q ∈ W, samples f n (P q n)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := W)]
    refine tendsto_finsetSum _ fun q hq => ?_
    obtain ⟨h1, ρ, h2, h3, h4⟩ := h.window q hq
    exact hA f D hd hD q.1 q.2 ρ h1 h2 h3 h4 _ (by positivity) K
  have hQ : Tendsto (fun n => ∑ q ∈ F, samples f n (Q q n)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := F)]
    refine tendsto_finsetSum _ fun q hq => ?_
    obtain ⟨h1, c, h2, h3⟩ := h.flat q hq
    exact hC f D hd hD q.1 q.2 c h1 h2 h3 _ (by positivity)
  have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 8) := by simpa using hδ
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * (W.card : ℝ) ≤ θ * (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * W.card / θ)] with n hn
    exact (div_le_iff₀' hθ).1 hn
  filter_upwards [eventually_gt_atTop 0, hP.eventually_lt_const hδ', hQ.eventually_lt_const hδ',
    hlarge] with n hn b1 b2 b3
  have b4 := few_pieces hd hD hC0 (hfew f D hd hD) h hθ hn
  have hcov := ae_samples hd n h.cover
  set G := {X : Fin n → ℝ | ¬∃ U : ℕ → ℝ, (∀ k, ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
      (meets X B (Ioo (S k).1 (S k).2) : ℝ) ≤ U k) ∧
        ∀ A : Finset ℕ, ∑ k ∈ A, U k ≤ θ * (n : ℝ) ^ (2 / 3 : ℝ)}
  have hsub : {X : Fin n → ℝ | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X,
      |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - countC * I| ≤ ε ∧
        ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε)} ≤ᵐ[samples f n]
      (G ∪ ((⋃ q ∈ W, P q n) ∪ ⋃ q ∈ F, Q q n) : Set (Fin n → ℝ)) := by
    filter_upwards [ae_links hd hD n, hcov] with X h1 h2 h3
    by_contra h4
    have h4 : X ∉ (G ∪ ((⋃ q ∈ W, P q n) ∪ ⋃ q ∈ F, Q q n) : Set (Fin n → ℝ)) := h4
    simp only [mem_union, mem_iUnion, not_or, not_exists] at h4
    obtain ⟨k1, k2, k3⟩ := h4
    refine h3 ⟨h1.1, fun c hc => ?_⟩
    exact good_sample hn hθ (by positivity) hε hK hθ1 hθ2 hθ3 h.disjoint h2 hw1 hw2 b3
      (fun q hq => not_not.1 (k2 q hq)) (fun q hq => not_not.1 (k3 q hq)) (not_not.1 k1)
      (h1.2 c hc)
  have hm : samples f n {X : Fin n → ℝ | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X,
      |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - countC * I| ≤ ε ∧
        ∑' k, |share c (k + 1) - borelMass (k + 1)| ≤ ε)} ≤ ENNReal.ofReal (3 / 4 * δ) := by
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    calc _ ≤ ENNReal.ofReal (δ / 2) + (ENNReal.ofReal (δ / 8) + ENNReal.ofReal (δ / 8)) := by
          refine add_le_add (b4.trans (ENNReal.ofReal_le_ofReal hη2))
            ((measure_union_le _ _).trans (add_le_add ?_ ?_))
          · exact (measure_biUnion_finset_le _ _).trans b1.le
          · exact (measure_biUnion_finset_le _ _).trans b2.le
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hm).trans_lt (by linarith)

end Finite

/-- **Assembly.** The count law follows from its four parts. -/
theorem assembly_goal : AssemblyGoal := fun hA hB hC hE =>
  ⟨OracleCount.SharpCount.countC, OracleCount.SharpCount.countC_pos, fun _ _ hf hD hne hi =>
    have hI := Finite.rate_pos hf hi hne
    ⟨hI, fun _ hε => Finite.likely hf hD hi hI hA hB hC hE hε⟩⟩

end TameBins
