module

public import StepCounts.Uniform
public import Count.Mixture
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-! The exact law of the largest oracle count under the uniform density. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount
variable {n : ℕ}

def uniformLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure uniformLaw := ⟨by simp [uniformLaw]⟩

theorem uniform_ae (n : ℕ) : ∀ᵐ X ∂iidLaw uniformLaw n,
    (∀ i, X i ∈ Ico (0 : ℝ) 1) ∧ ∀ i, ∀ j ≤ n, X i ≠ (j : ℝ) / n := by
  have h₁ : ∀ᵐ x ∂uniformLaw, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have h₂ : ∀ᵐ x ∂uniformLaw, ∀ j : ℕ, x ≠ (j : ℝ) / n :=
    ae_all_iff.mpr fun j => ae_restrict_of_ae (Measure.ae_ne volume _)
  have h (i : Fin n) : ∀ᵐ X ∂iidLaw uniformLaw n,
      X i ∈ Ico (0 : ℝ) 1 ∧ ∀ j : ℕ, X i ≠ (j : ℝ) / n :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => uniformLaw) i).ae (h₁.and h₂)
  filter_upwards [ae_all_iff.mpr h] with X hX
  exact ⟨fun i => (hX i).1, fun i j _ => (hX i).2 j⟩

/-- The cells of a uniform sample are uniform on the n^n assignments. -/
theorem cell_law (hn : 0 < n) (Q : (Fin n → ℕ) → Prop) [DecidablePred Q] :
    (iidLaw uniformLaw n).real {X | Q (unitCell X)} =
      (((cells (Fin n) n).filter Q).card : ℝ) / (n : ℝ) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let R : (Fin n → ℕ) → Set (Fin n → ℝ) := fun c =>
    univ.pi fun i => Ico ((c i : ℝ) / n) (((c i : ℝ) + 1) / n)
  have hR (X : Fin n → ℝ) (hX : ∀ i, X i ∈ Ico (0 : ℝ) 1) (c : Fin n → ℕ) :
      X ∈ R c ↔ unitCell X = c := by
    simp only [R, mem_univ_pi, funext_iff, unitCell]
    refine forall_congr' fun i => ?_
    rw [Nat.floor_eq_iff (mul_nonneg hn'.le (hX i).1), mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn',
      mul_comm]
  have hae : {X | Q (unitCell X)} =ᵐ[iidLaw uniformLaw n] ⋃ c ∈ (cells (Fin n) n).filter Q, R c := by
    filter_upwards [uniform_ae n] with X hX
    change Q (unitCell X) ↔ X ∈ ⋃ c ∈ (cells (Fin n) n).filter Q, R c
    simp only [mem_iUnion, exists_prop, hR X hX.1]
    constructor
    · intro h
      refine ⟨unitCell X, Finset.mem_filter.mpr ⟨mem_cells.mpr fun i => ?_, h⟩, rfl⟩
      exact (Nat.floor_lt (mul_nonneg hn'.le (hX.1 i).1)).mpr (by nlinarith [(hX.1 i).2])
    · rintro ⟨c, hc, rfl⟩
      exact (Finset.mem_filter.mp hc).2
  have hm (c : Fin n → ℕ) : MeasurableSet (R c) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hv (c : Fin n → ℕ) (hc : c ∈ cells (Fin n) n) :
      (iidLaw uniformLaw n).real (R c) = 1 / (n : ℝ) ^ n := by
    have h₁ (i : Fin n) : uniformLaw (Ico ((c i : ℝ) / n) (((c i : ℝ) + 1) / n)) =
        ENNReal.ofReal (1 / n) := by
      have hs : Ico ((c i : ℝ) / n) (((c i : ℝ) + 1) / n) ⊆ Ico 0 1 := by
        refine Ico_subset_Ico (by positivity) ((div_le_one hn').mpr ?_)
        exact_mod_cast mem_cells.mp hc i
      rw [uniformLaw, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hs,
        Real.volume_Ico]
      congr 1; ring
    rw [measureReal_def, iidLaw, Measure.pi_pi]
    simp_rw [h₁]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), one_div, inv_pow, one_div]
  have hd : Set.PairwiseDisjoint (↑((cells (Fin n) n).filter Q)) R := by
    intro c _ d _ hcd
    rw [Function.onFun, disjoint_left]
    intro X hc hd
    apply hcd
    ext i
    have h₁ := hc i (mem_univ i)
    have h₂ := hd i (mem_univ i)
    simp only [mem_Ico, div_le_iff₀ hn', lt_div_iff₀ hn'] at h₁ h₂
    have a : (c i : ℝ) < d i + 1 := h₁.1.trans_lt h₂.2
    have b : (d i : ℝ) < c i + 1 := h₂.1.trans_lt h₁.2
    have a' : c i < d i + 1 := by exact_mod_cast a
    have b' : d i < c i + 1 := by exact_mod_cast b
    omega
  rw [measureReal_congr hae, measureReal_biUnion_finset hd fun c _ => hm c,
    Finset.sum_congr rfl fun c hc => hv c (Finset.mem_filter.mp hc).1, Finset.sum_const,
    nsmul_eq_mul, mul_one_div]

/-- **Birthday law, exact form.** The largest oracle count of n uniform observations equals r
with probability (r/n)(1-1/n)...(1-(r-1)/n). -/
theorem uniform_oracle_law {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (iidLaw uniformLaw n).real {X | IsGreatest (oracleCounts flat X) r} =
      r * n.descFactorial r / (n : ℝ) ^ (r + 1) := by
  classical
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hae : {X | IsGreatest (oracleCounts flat X) r} =ᵐ[iidLaw uniformLaw n]
      {X | (meetTimes (unitCell X) n).card = r} := by
    filter_upwards [uniform_ae n] with X hX
    have h := uniform_greatest hn hX.1 hX.2
    exact ⟨fun h' => h.unique h', fun h' => h' ▸ h⟩
  rw [measureReal_congr hae, cell_law hn fun c => (meetTimes c n).card = r]
  have h := (meet_counts hr n hn).2
  unfold exactly at h
  rw [h]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrn
  rw [Nat.add_sub_cancel_left, div_eq_div_iff (by positivity) (by positivity)]
  unfold abelWeight
  split_ifs with hm
  · subst hm; simp only [Nat.add_zero, pow_succ]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [show r + k.succ = k + (r + 1) by omega, pow_add, Nat.succ_sub_one]
    push_cast; ring

/-- **Birthday law, tail form.** -/
theorem uniform_oracle_tail {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (iidLaw uniformLaw n).real {X | ∃ m ∈ oracleCounts flat X, r ≤ m} =
      n.descFactorial r / (n : ℝ) ^ r := by
  classical
  have hn : 0 < n := by omega
  have hae : {X | ∃ m ∈ oracleCounts flat X, r ≤ m} =ᵐ[iidLaw uniformLaw n]
      {X | r ≤ (meetTimes (unitCell X) n).card} := by
    filter_upwards [uniform_ae n] with X hX
    have h := uniform_greatest hn hX.1 hX.2
    exact ⟨fun ⟨m, hm, hr⟩ => hr.trans (h.2 hm), fun h' => ⟨_, h.1, h'⟩⟩
  rw [measureReal_congr hae, cell_law hn fun c => r ≤ (meetTimes c n).card]
  have h := (meet_counts hr n hn).1
  unfold atLeast at h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [h, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
    Nat.sub_add_cancel hrn]

/-- The same number is the probability that r birthdays among n days are distinct. -/
theorem uniform_oracle_birthday {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (iidLaw uniformLaw n).real {X | ∃ m ∈ oracleCounts flat X, r ≤ m} =
      (Fintype.card (Fin r ↪ Fin n) : ℝ) / Fintype.card (Fin r → Fin n) := by
  rw [uniform_oracle_tail hr hrn, Fintype.card_embedding_eq]
  simp

end OracleCount
