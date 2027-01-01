module

public import StepCounts.Finest
public import StepCounts.Law
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Tactic

/-! # Bins are trees

n observations from the uniform density, and the finest best partition for ∫ (H - f)².

* `bins_are_trees`: the contents of its bins, from left to right, have the joint law of the sizes of
  the trees of a random map of n points to themselves, in random order.
* `bins_law`: the probability of k 0, …, k (r-1) is n!/n^n ∏ k^(k-1)/k!.
* `bins_count_trees`: the number of bins has the law of the number of points on cycles.
* `first_bin_law`, `first_bin_borel`: the law of the first bin, and its limit, the Borel law. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {n r : ℕ}

open Classical in
/-- Take a map g of n points to themselves at random, and then an order of its trees at random. This
is the probability that there are r trees and that they have k 0, …, k (r-1) points in this order.
The order is a list a of the points on cycles. -/
def treeProb (n : ℕ) (k : Fin r → ℕ) : ℝ :=
  (∑ g : Fin n → Fin n,
    ((Finset.univ.filter fun a : Fin r → Fin n => Lists g a ∧ ∀ i, (tree g (a i)).card = k i).card : ℝ) /
      (Finset.univ.filter fun a : Fin r → Fin n => Lists g a).card) / (n : ℝ) ^ n

theorem treeProb_eq (k : Fin r → ℕ) : treeProb n k =
    ((∑ b : Fin n → Fin r with sizes b = k, ∏ i, once {x // b x = i} : ℕ) : ℝ) / (n : ℝ) ^ n := by
  classical
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  have h := listed_card (ι := Fin n) (r := r) fun s => s = k
  have h0 : ∀ b : Fin n → Fin r, ∏ i, rooted {x // b x = i} = ∏ i, once {x // b x = i} :=
    fun b => Finset.prod_congr rfl fun i _ => rooted_eq_once _ {x // b x = i} rfl
  simp only [h0] at h
  rw [treeProb]
  congr 1
  rw [← mul_right_inj' hr, Finset.mul_sum]
  have h2 := congrArg (Nat.cast (R := ℝ)) h
  rw [Nat.cast_mul, Nat.cast_sum] at h2
  refine Eq.trans ?_ (h2.trans (by congr!))
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [funext_iff]
  by_cases hg : (roots g).card = r
  · rw [lists_card, ite_eq_left hg]; field_simp
  · have h3 : (Finset.univ.filter fun a : Fin r → Fin n => Lists g a) = ∅ :=
      Finset.card_eq_zero.1 (by rw [lists_card, ite_eq_right hg])
    have h4 : (Finset.univ.filter fun a : Fin r → Fin n =>
        Lists g a ∧ ∀ i, (tree g (a i)).card = k i) = ∅ := by
      rw [← Finset.filter_filter, h3, Finset.filter_empty]
    rw [h4]; simp

/-- **Bins are trees.** For n uniform observations the contents of the bins of the finest best
partition, from left to right, have the joint law of the sizes of the trees of a uniformly random
map of n points to themselves, listed in uniformly random order. -/
theorem bins_are_trees (hn : 0 < n) (k : Fin r → ℕ) :
    (iidLaw uniformLaw n).real {X | ∃ B, IsFinest flat X B ∧ HasContents X B k} = treeProb n k := by
  classical
  have hae : {X | ∃ B, IsFinest flat X B ∧ HasContents X B k} =ᵐ[iidLaw uniformLaw n]
      {X | ∃ b : Fin n → Fin r, Blocks (unitCell X) b ∧ sizes b = k} := by
    filter_upwards [uniform_ae n] with X hX
    exact finest_contents_iff hn hX.1 k
  rw [measureReal_congr hae, cell_law hn fun c => ∃ b : Fin n → Fin r, Blocks c b ∧ sizes b = k,
    treeProb_eq]
  have h := blocked_card (ι := Fin n) (r := r) fun s => s = k
  rw [Fintype.card_fin] at h
  congr 2
  refine Eq.trans ?_ (h.trans (by congr!))
  congr!

/-- Almost surely there is exactly one finest best partition. -/
theorem finest_ae (hn : 0 < n) : ∀ᵐ X ∂iidLaw uniformLaw n, ∃! B, IsFinest flat X B := by
  filter_upwards [uniform_ae n] with X hX using exists_finest hn hX.1

/-- It has the greatest number of occupied bins that is possible with nearly the least loss. -/
theorem finest_greatest (hn : 0 < n) : ∀ᵐ X ∂iidLaw uniformLaw n, ∀ B, IsFinest flat X B →
    IsGreatest (oracleCounts flat X) B.card := by
  filter_upwards [uniform_ae n] with X hX B hB
  rw [finest_card hn hX.1 hB]; exact uniform_greatest hn hX.1 hX.2

/-- **The law of the contents.** The bins contain k 0, …, k (r-1) observations with probability
n!/n^n ∏ k^(k-1)/k!, if the k i are positive with sum n. -/
theorem bins_law (hn : 0 < n) {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i) (hs : ∑ i, k i = n) :
    (iidLaw uniformLaw n).real {X | ∃ B, IsFinest flat X B ∧ HasContents X B k} =
      (n.factorial : ℝ) / (n : ℝ) ^ n * ∏ i, (k i : ℝ) ^ (k i - 1) / (k i).factorial := by
  classical
  rw [bins_are_trees hn, treeProb_eq]
  have h1 : ∑ b : Fin n → Fin r with sizes b = k, ∏ i, once {x // b x = i} =
      (Finset.univ.filter fun b : Fin n → Fin r => sizes b = k).card * ∏ i, k i ^ (k i - 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb => Finset.prod_congr rfl fun i _ => ?_
    have h2 : Fintype.card {x // b x = i} = k i := congrFun (Finset.mem_filter.1 hb).2 i
    rw [← rooted_eq_once _ {x // b x = i} rfl, rooted_card (h2 ▸ hk i), h2]
  have h2 := shares_card (ι := Fin n) k (by rw [hs, Fintype.card_fin])
  rw [Fintype.card_fin] at h2
  rw [h1, ← h2, Finset.prod_div_distrib]
  have h3 : ∏ i, ((k i).factorial : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  push_cast
  field_simp

/-- The number of maps with r points on cycles. -/
theorem cyclic_card (n r : ℕ) :
    (Finset.univ.filter fun g : Fin n → Fin n => (roots g).card = r).card = exactly (Fin n) n r := by
  have h := cells_blocks_card (ι := Fin n) (r := r)
  rw [Fintype.card_fin] at h
  rw [maps_card, h]
  exact Finset.sum_congr rfl fun b _ => Finset.prod_congr rfl fun i _ => rooted_eq_once _ _ rfl

/-- **The number of bins** has the law of the number of points on cycles of a random map. It is the
birthday law r (n)_r / n^(r+1). -/
theorem bins_count_trees (hr : 1 ≤ r) (hrn : r ≤ n) :
    (iidLaw uniformLaw n).real {X | ∃ B, IsFinest flat X B ∧ B.card = r} =
      ((Finset.univ.filter fun g : Fin n → Fin n => (roots g).card = r).card : ℝ) / (n : ℝ) ^ n ∧
    (iidLaw uniformLaw n).real {X | ∃ B, IsFinest flat X B ∧ B.card = r} =
      r * n.descFactorial r / (n : ℝ) ^ (r + 1) := by
  classical
  have hn : 0 < n := by omega
  have key {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
      (∃ B, IsFinest flat X B ∧ B.card = r) ↔ (meetTimes (unitCell X) n).card = r := by
    constructor
    · rintro ⟨B, hB, h⟩; rw [← finest_card hn hX hB, h]
    · intro h
      obtain ⟨B, hB, _⟩ := exists_finest hn hX
      exact ⟨B, hB, by rw [finest_card hn hX hB, h]⟩
  constructor
  · have hae : {X | ∃ B, IsFinest flat X B ∧ B.card = r} =ᵐ[iidLaw uniformLaw n]
        {X | (meetTimes (unitCell X) n).card = r} := by
      filter_upwards [uniform_ae n] with X hX using key hX.1
    rw [measureReal_congr hae, cell_law hn fun c => (meetTimes c n).card = r, cyclic_card]; rfl
  · rw [← uniform_oracle_law hr hrn]
    refine measureReal_congr ?_
    filter_upwards [uniform_ae n] with X hX
    have h := uniform_greatest hn hX.1 hX.2
    refine (key hX.1).trans ⟨fun h' => ?_, fun h' => h.unique h'⟩
    exact h' ▸ h

/-! ### The first bin -/

/-- The first bin of B holds k observations. -/
def FirstHolds (X : Fin n → ℝ) (B : Bins) (k : ℕ) : Prop :=
  ∃ d ∈ B, d.1 = 0 ∧ (Finset.univ.filter fun j => X j ∈ Ico d.1 d.2).card = k

theorem first_iff (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : (∃ B, IsFinest flat X B ∧ FirstHolds X B k) ↔
      below (unitCell X) k = k ∧ (meetTimes (unitCell X) k).card = 1 := by
  obtain ⟨r, hr⟩ : ∃ r, (meetTimes (unitCell X) (Fintype.card (Fin n))).card = r := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := exists_blocks (cell_mem hX) hr
  have hB := blockBins_finest hn hX hb
  have h0 : 0 < r := hr ▸ Finset.card_pos.2 ⟨_, mem_meetTimes.2 ⟨⟨by rw [Fintype.card_fin]; exact hn, le_rfl⟩, top_meets (cell_mem hX)⟩⟩
  set z : Fin r := ⟨0, h0⟩
  have hz : cum b (z+1) = cum b 1 := rfl
  have hcount : (Finset.univ.filter fun j => X j ∈ Ico (blockBin b z).1 (blockBin b z).2).card =
      cum b 1 := by
    rw [cum]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [blockBin, mem_Ico, ← not_lt, cell_lt hX, cell_lt hX, hb.lt x _ z.2, hb.lt x _ z.2.le]
    simp [z]
  have hmeet (m : ℕ) : m ∈ meetTimes (unitCell X) n ↔
      ∃ i : Fin r, cum b (i+1) = m := by
    have := hb.meets
    rw [Fintype.card_fin] at this
    rw [this]; simp
  have hle (i : Fin r) : cum b 1 ≤ cum b (i+1) :=
    cum_mono b (by omega)
  have h1 : (∃ B, IsFinest flat X B ∧ FirstHolds X B k) ↔ cum b 1 = k := by
    constructor
    · rintro ⟨B, hB', d, hd, hd0, hc⟩
      rw [hB'.unique hB] at hd
      obtain ⟨i, rfl⟩ := mem_blockBins.1 hd
      have : i = z := (blockBin_left hn hb).injective (by
        rw [hd0]; simp [blockBin, z, cum_zero])
      rw [← hcount, ← this, hc]
    · intro h
      exact ⟨_, hB, _, mem_blockBins.2 ⟨z, rfl⟩, by simp [blockBin, z, cum_zero], hcount.trans h⟩
  rw [h1]
  constructor
  · rintro rfl
    have h2 := (hmeet _).2 ⟨z, hz⟩
    refine ⟨(mem_meetTimes.1 h2).2, Finset.card_eq_one.2 ⟨cum b 1, ?_⟩⟩
    ext m
    rw [Finset.mem_singleton]
    constructor
    · intro hm
      obtain ⟨⟨h3, h4⟩, h5⟩ := mem_meetTimes.1 hm
      obtain ⟨i, hi⟩ := (hmeet m).1 (mem_meetTimes.2 ⟨⟨h3, h4.trans hkn⟩, h5⟩)
      exact le_antisymm h4 (hi ▸ hle i)
    · rintro rfl; exact mem_meetTimes.2 ⟨⟨hk, le_rfl⟩, (mem_meetTimes.1 h2).2⟩
  · rintro ⟨h2, h3⟩
    obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h3
    have h4 : k ∈ meetTimes (unitCell X) k := mem_meetTimes.2 ⟨⟨hk, le_rfl⟩, h2⟩
    obtain ⟨i, hi⟩ := (hmeet k).1 (mem_meetTimes.2 ⟨⟨hk, hkn⟩, h2⟩)
    obtain ⟨⟨h5, _⟩, h6⟩ := mem_meetTimes.1 ((hmeet _).2 ⟨z, hz⟩)
    have h7 : cum b 1 ∈ meetTimes (unitCell X) k := mem_meetTimes.2 ⟨⟨h5, hi ▸ hle i⟩, h6⟩
    rw [hm, Finset.mem_singleton] at h4 h7
    rw [h7, h4]

/-- **The first bin.** It holds k observations with probability C(n,k) k^(k-1) (n-k)^(n-k) / n^n. -/
theorem first_bin_law {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (iidLaw uniformLaw n).real {X | ∃ B, IsFinest flat X B ∧ FirstHolds X B k} =
      n.choose k * ((k : ℝ) ^ (k - 1) * ((n - k : ℕ) : ℝ) ^ (n - k)) / (n : ℝ) ^ n := by
  classical
  have hn : 0 < n := by omega
  have hae : {X | ∃ B, IsFinest flat X B ∧ FirstHolds X B k} =ᵐ[iidLaw uniformLaw n]
      {X | below (unitCell X) k = k ∧ (meetTimes (unitCell X) k).card = 1} := by
    filter_upwards [uniform_ae n] with X hX using first_iff hn hX.1 hk hkn
  have h1 : exactly (Fin k) k 1 = k ^ (k - 1) := by
    have h2 := rooted_card (κ := Fin k) (by simpa using hk)
    rwa [rooted_eq_once _ (Fin k) rfl, once, Fintype.card_fin] at h2
  rw [measureReal_congr hae, cell_law hn fun c => below c k = k ∧ (meetTimes c k).card = 1,
    split_count hkn, h1]
  push_cast; rfl

/-- **The Borel law.** The probability that the first bin holds k observations tends to
e^(-k) k^(k-1) / k!. -/
theorem first_bin_borel {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n => (iidLaw uniformLaw n).real {X | ∃ B, IsFinest flat X B ∧ FirstHolds X B k})
      atTop (𝓝 (Real.exp (-k) * (k : ℝ) ^ (k - 1) / k.factorial)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ((k : ℝ) / n)) atTop (𝓝 k) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h2 := (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k h1).div_const (k : ℝ)
  have e : (k : ℝ) ^ k = k ^ (k - 1) * k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have h3 : Real.exp (-k) * (k : ℝ) ^ k / k.factorial / k =
      Real.exp (-k) * (k : ℝ) ^ (k - 1) / k.factorial := by rw [e]; field_simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [first_bin_law hk hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hk.trans hn
  have h4 : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by rw [Nat.cast_sub hn]; field_simp
  have h5 : (n : ℝ) ^ n = n ^ k * n ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hn]
  rw [h4, div_pow, div_pow, h5, e]
  field_simp

end OracleCount
