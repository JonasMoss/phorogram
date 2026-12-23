module

public import BorelCounts.BorelLaw
import Mathlib.Tactic

/-! The Borel law for ordinary partitions close to the infimum, in total variation. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount
open BorelCounts (Near)
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins}

theorem WithHighProbability.forall_lt {P : ℕ → ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ k, WithHighProbability (P k)) (K : ℕ) :
    WithHighProbability fun n X => ∀ k < K, P k n X := by
  induction K with
  | zero =>
    exact fun δ hδ => Eventually.of_forall fun n =>
      ⟨univ, .univ, by simpa using hδ.le, fun X _ k hk => absurd hk (by omega)⟩
  | succ K ih =>
    refine (ih.and (h K)).transfer (Eventually.of_forall fun n X _ _ hX k hk => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
    · exact hX.1 k h'
    · exact hX.2

/-- Agreement on finitely many atoms bounds the distance of two probability sequences. -/
theorem sum_abs_le {p g : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hg : ∀ k, 0 ≤ g k) (hps : HasSum p 1)
    (hgs : HasSum g 1) {K : ℕ} {ε : ℝ} (hK : 1 - ε ≤ ∑ k ∈ Finset.range K, p k)
    (h : ∑ k ∈ Finset.range K, |g k - p k| ≤ ε) :
    Summable (fun k => |g k - p k|) ∧ ∑' k, |g k - p k| ≤ 4 * ε := by
  have hs : Summable fun k => |g k - p k| := (hgs.summable.sub hps.summable).abs
  refine ⟨hs, ?_⟩
  have h₁ := hps.summable.sum_add_tsum_nat_add K
  have h₂ := hgs.summable.sum_add_tsum_nat_add K
  rw [hps.tsum_eq] at h₁
  rw [hgs.tsum_eq] at h₂
  have h₃ : ∑' k, |g (k + K) - p (k + K)| ≤ ∑' k, (g (k + K) + p (k + K)) := by
    refine ((summable_nat_add_iff K).mpr hs).tsum_le_tsum (fun k => ?_)
      (((summable_nat_add_iff K).mpr hgs.summable).add ((summable_nat_add_iff K).mpr hps.summable))
    rw [abs_le]; constructor <;> linarith [hp (k + K), hg (k + K)]
  rw [((summable_nat_add_iff K).mpr hgs.summable).tsum_add
    ((summable_nat_add_iff K).mpr hps.summable)] at h₃
  have h₄ : ∑ k ∈ Finset.range K, p k - ∑ k ∈ Finset.range K, g k ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun k _ => ?_).trans h
    rw [abs_sub_comm]; exact le_abs_self _
  rw [← hs.sum_add_tsum_nat_add K]
  linarith

/-- Every occupied bin of an ordinary partition has one of the sizes `1,…,n`. -/
theorem sum_sizeCount (hn : 0 < n) (X : Fin n → ℝ) (B : Bins) :
    ∑ k ∈ Finset.range n, sizeCount X B (k + 1) = occupied X B := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard (e : ℝ × ℝ) : ∃ m : ℕ, m ≤ n ∧ (n : ℝ) * sampleMass X e.1 e.2 = m := by
    refine ⟨(Finset.univ.filter fun i => X i ∈ Set.Ico e.1 e.2).card,
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n), ?_⟩
    rw [sampleMass_card, mul_div_cancel₀ _ hn'.ne']
  choose m hmn hm using hcard
  have hocc : occupied X B = (B.filter fun e => 1 ≤ m e).card := by
    unfold occupied
    congr 1
    refine Finset.filter_congr fun e _ => ?_
    rw [← mul_pos_iff_of_pos_left hn', hm, Nat.cast_pos]; rfl
  rw [hocc, Finset.card_eq_sum_card_fiberwise (f := fun e => m e - 1) (t := Finset.range n)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [sizeCount, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun e _ => ?_
    rw [hm, Nat.cast_inj]; omega
  · intro e he
    have h₁ := (Finset.mem_filter.mp he).2
    have h₂ := hmn e
    simp only [Finset.coe_range, mem_Iio]; omega

theorem sizeCount_large (hn : 0 < n) (X : Fin n → ℝ) (B : Bins) {k : ℕ} (hk : n ≤ k) :
    sizeCount X B (k + 1) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sizeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ he
  rw [sampleMass_card, mul_div_cancel₀ _ hn'.ne', Nat.cast_inj] at he
  have := (Finset.card_le_univ (Finset.univ.filter fun i => X i ∈ Set.Ico e.1 e.2)).trans_eq
    (Fintype.card_fin n)
  omega

/-- **Borel law for ordinary partitions.** With probability tending to one there is a
tolerance below which every partition has nearly the Borel proportion of bins of size `k`. -/
theorem borel_law_near {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    WithHighProbability fun _ X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, Near density X τ B →
      0 < occupied X B ∧ |(sizeCount X B k : ℝ) / occupied X B - borelMass k| ≤ ε := by
  obtain ⟨c, hc, hlow⟩ := marked_lower
  refine ((borel_law hk hε).and hlow).transfer ?_
  filter_upwards [eventually_gt_atTop 0, cube_atTop.eventually_ge_atTop 1] with n hn hT X _ _ hX
  obtain ⟨τ, hτ, h⟩ := near_sizes (X := X) density_squareInt hn.ne'
  refine ⟨τ, hτ, fun B hB => ?_⟩
  obtain ⟨σ, C, hC, hocc, hsize⟩ := h B hB
  have h₁ := hX.1 σ C hC
  have h₂ := hX.2 σ C hC
  rw [← hocc] at h₁ h₂
  rw [← hsize k hk] at h₁
  have h0 : (0 : ℝ) < occupied X B := lt_of_lt_of_le (by positivity) h₂
  refine ⟨by exact_mod_cast h0, ?_⟩
  rw [div_sub' h0.ne', abs_div, abs_of_pos h0, div_le_iff₀ h0, mul_comm (occupied X B : ℝ)]
  exact h₁

/-- **Borel law in total variation.** The empirical law of the contents of the occupied bins
converges to Borel(1), uniformly over all partitions close enough to the infimum. -/
theorem borel_law_variation {ε : ℝ} (hε : 0 < ε) :
    WithHighProbability fun _ X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, Near density X τ B →
      0 < occupied X B ∧
      Summable (fun k : ℕ => |(sizeCount X B (k + 1) : ℝ) / occupied X B - borelMass (k + 1)|) ∧
      ∑' k : ℕ, |(sizeCount X B (k + 1) : ℝ) / occupied X B - borelMass (k + 1)| ≤ ε := by
  have hps : HasSum (fun k => borelMass (k + 1)) 1 := by
    have := (hasSum_nat_add_iff' (f := borelMass) 1).mpr hasSum_borelMass
    simpa [borelMass] using this
  obtain ⟨K, hK, hK1⟩ := ((hps.tendsto_sum_nat.eventually_const_le
    (show 1 - ε / 4 < 1 by linarith)).and (eventually_ge_atTop 1)).exists
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  refine (WithHighProbability.forall_lt (fun k => borel_law_near (k := k + 1) (by omega)
    (show 0 < ε / 4 / K by positivity)) K).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X _ _ hX
  choose! τ hτ h using hX
  obtain ⟨τ₀, h₀, hle⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ k < K, τ₀ ≤ τ k := by
    have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK1⟩
    refine ⟨(Finset.range K).inf' hne τ, (Finset.lt_inf'_iff _).mpr fun k hk =>
      hτ k (Finset.mem_range.mp hk), fun k hk => Finset.inf'_le _ (Finset.mem_range.mpr hk)⟩
  refine ⟨τ₀, h₀, fun B hB => ?_⟩
  have hB' (k : ℕ) (hk : k < K) := h k hk B ⟨hB.1, fun C hC => (hB.2 C hC).trans
    (by linarith [hle k hk])⟩
  have hocc := (hB' 0 hK1).1
  have hocc' : (0 : ℝ) < occupied X B := by exact_mod_cast hocc
  have hgs : HasSum (fun k => (sizeCount X B (k + 1) : ℝ) / occupied X B) 1 := by
    have hsum : ∑ k ∈ Finset.range n, (sizeCount X B (k + 1) : ℝ) / occupied X B = 1 := by
      rw [← Finset.sum_div, div_eq_one_iff_eq hocc'.ne']
      exact_mod_cast sum_sizeCount hn X B
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    have : sizeCount X B (k + 1) = 0 := sizeCount_large hn X B (by simpa using hk)
    simp [this]
  refine ⟨hocc, ?_⟩
  have := sum_abs_le (fun k => borelMass_nonneg _) (fun k => by positivity) hps hgs hK (by
    refine (Finset.sum_le_sum fun k hk => (hB' k (Finset.mem_range.mp hk)).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
  exact ⟨this.1, this.2.trans_eq (by ring)⟩

end OracleCount
