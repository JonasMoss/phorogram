module

public import BorelCounts.Enumerate
import Mathlib.Tactic

/-! Compactness. Near-minimizers converge along a subsequence to a marked minimizer with the
same occupied bin sizes. In particular the limiting counts of the unrestricted problem are
exactly the counts of marked minimizers. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {n N : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ}

/-- Number of observations before `t`. -/
def rank (X : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun i => X i < t).card

theorem rank_le (X : Fin n → ℝ) (t : ℝ) : rank X t ≤ n := by
  simpa [rank] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i => X i < t

theorem leftCDF_eq_rank (X : Fin n → ℝ) (t : ℝ) : leftCDF X t = (rank X t : ℝ) / n := by
  simp [leftCDF, rank, Finset.sum_boole]

theorem leftCDF_near (X : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ y in 𝓝 t, leftCDF X y = leftCDF X t ∨ leftCDF X y = rightCDF X t := by
  rw [← nhdsLE_sup_nhdsGT, eventually_sup]
  exact ⟨(leftCDF_before X t).mono fun _ h => Or.inl h,
    (leftCDF_after X t).mono fun _ h => Or.inr h.1⟩

theorem mass_of_count {j k m : ℝ} (hn : n ≠ 0) :
    ((n : ℝ) * (j / n - k / n) = m) = (j - k = m) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [mul_sub, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this]

theorem seqBins_lossOf {t : ℕ → ℝ} (hm : Monotone t) (X : Fin n → ℝ) :
    lossOf f X (seqBins t N) = ∑ i ∈ Finset.range N,
      fitLoss f (t i) (t (i + 1)) (leftCDF X (t (i + 1)) - leftCDF X (t i)) := by
  rw [lossOf, seqBins_sum hm (fun e => binLossOf f X e.1 e.2)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [binLossOf_eq_fit, sampleMass_eq X (hm (Nat.le_succ i))]
  · intro x; simp [binLossOf]

/-- A list of knots carrying a fixed sequence of counts. -/
theorem list_limit (hf : SquareInt f) (hn : n ≠ 0)
    {T : ℕ → ℕ → ℝ} {t : ℕ → ℝ} {c : ℕ → ℕ} {L : ℝ}
    (hTm : ∀ j, Monotone (T j)) (hT0 : ∀ j, T j 0 = 0) (hT1 : ∀ j i, N ≤ i → T j i = 1)
    (hlim : ∀ i, Tendsto (fun j => T j i) atTop (𝓝 (t i)))
    (hc : ∀ i, ∀ᶠ j in atTop, rank X (T j i) = c i)
    (hL : ∀ᶠ j in atTop, lossOf f X (seqBins (T j) N) ≤ L) :
    ∃ σ : ℝ → Bool, FreePartition (seqBins t N) ∧ σ 0 = false ∧ σ 1 = false ∧
      Tendsto (fun j => lossOf f X (seqBins (T j) N)) atTop (𝓝 (markedLoss f X σ (seqBins t N))) ∧
      ∀ᶠ j in atTop, occupied X (seqBins (T j) N) = markedOccupied X σ (seqBins t N) ∧
        ∀ k : ℕ, 1 ≤ k → sizeCount X (seqBins (T j) N) k = markedSize X σ (seqBins t N) k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hm : Monotone t := fun a b hab => le_of_tendsto_of_tendsto' (hlim a) (hlim b)
    fun j => hTm j hab
  have h0 : t 0 = 0 := tendsto_nhds_unique (hlim 0) (by simp only [hT0]; exact tendsto_const_nhds)
  have h1 (i : ℕ) (hi : N ≤ i) : t i = 1 :=
    tendsto_nhds_unique (hlim i) (by simp only [hT1 _ i hi]; exact tendsto_const_nhds)
  have hcN (i : ℕ) (hi : N ≤ i) : (c i : ℝ) / n = leftCDF X 1 := by
    obtain ⟨j, hj⟩ := (hc i).exists
    rw [leftCDF_eq_rank, ← hj, hT1 j i hi]
  have hc0 : (c 0 : ℝ) / n = leftCDF X 0 := by
    obtain ⟨j, hj⟩ := (hc 0).exists
    rw [leftCDF_eq_rank, ← hj, hT0 j]
  have hcount (i : ℕ) : (c i : ℝ) / n = leftCDF X (t i) ∨ (c i : ℝ) / n = rightCDF X (t i) := by
    obtain ⟨j, hj, h'⟩ := ((hc i).and ((hlim i).eventually (leftCDF_near X (t i)))).exists
    rwa [leftCDF_eq_rank X (T j i), hj] at h'
  have hterm (i : ℕ) (j : ℕ) (hj : rank X (T j i) = c i ∧ rank X (T j (i + 1)) = c (i + 1)) :
      fitLoss f (T j i) (T j (i + 1)) (leftCDF X (T j (i + 1)) - leftCDF X (T j i)) =
        fitLoss f (T j i) (T j (i + 1)) ((c (i + 1) : ℝ) / n - (c i : ℝ) / n) := by
    rw [leftCDF_eq_rank, leftCDF_eq_rank, hj.1, hj.2]
  -- A repeated knot cannot separate observations, since the loss would be unbounded.
  have hrep (i : ℕ) (h : t i = t (i + 1)) : (c i : ℝ) / n = (c (i + 1) : ℝ) / n := by
    rcases le_or_gt N i with hi | hi
    · rw [hcN i hi, hcN (i + 1) (by omega)]
    by_contra hne
    set p : ℝ := (c (i + 1) : ℝ) / n - (c i : ℝ) / n
    have hp : 0 < p ^ 2 := by
      have : p ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      positivity
    set S := ∫ x in (0 : ℝ)..1, f x ^ 2
    have hev : ∀ᶠ j in atTop, p ^ 2 ≤ 2 * (T j (i + 1) - T j i) * (L + S) := by
      filter_upwards [hc i, hc (i + 1), hL] with j h₁ h₂ h₃
      have hlt : T j i < T j (i + 1) := by
        refine lt_of_le_of_ne (hTm j (Nat.le_succ i)) fun he => hne ?_
        rw [← h₁, ← h₂, he]
      have h₄ := fitLoss_ge hf hlt p
      have h₅ : fitLoss f (T j i) (T j (i + 1)) p ≤ L := by
        rw [← hterm i j ⟨h₁, h₂⟩]
        refine le_trans ?_ h₃
        rw [seqBins_lossOf (hTm j)]
        exact Finset.single_le_sum (f := fun i => fitLoss f (T j i) (T j (i + 1))
          (leftCDF X (T j (i + 1)) - leftCDF X (T j i)))
          (fun k _ => fitLoss_nonneg (hTm j (Nat.le_succ k)) _) (Finset.mem_range.mpr hi)
      have h₆ : (∫ x in (T j i)..(T j (i + 1)), f x ^ 2) ≤ S := by
        refine intervalIntegral.integral_mono_interval (hT0 j ▸ hTm j (Nat.zero_le i)) hlt.le
          (hT1 j (max N (i + 1)) (le_max_left _ _) ▸ hTm j (le_max_right _ _))
          (Eventually.of_forall fun _ => sq_nonneg _) (hf.two 0 1)
      have hw : 0 < 2 * (T j (i + 1) - T j i) := by linarith
      have h₇ : p ^ 2 / (2 * (T j (i + 1) - T j i)) ≤ L + S := by linarith
      rw [div_le_iff₀ hw] at h₇
      linarith
    have hz : Tendsto (fun j => 2 * (T j (i + 1) - T j i) * (L + S)) atTop (𝓝 0) := by
      have := (((hlim (i + 1)).sub (hlim i)).const_mul 2).mul_const (L + S)
      simpa [h] using this
    exact hp.not_ge (ge_of_tendsto hz hev)
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := exists_marks (X := X) (a := 0) (b := N) hm hrep hcount
    (h0 ▸ hc0) (h1 N le_rfl ▸ hcN N le_rfl)
  rw [h0] at hσ0
  rw [h1 N le_rfl] at hσ1
  have hmass (i : ℕ) : markedMass X σ (t i, t (i + 1)) = (c (i + 1) : ℝ) / n - (c i : ℝ) / n := by
    rw [markedMass, hσ, hσ]
  have hself (x : ℝ) : markedMass X σ (x, x) = 0 := by simp [markedMass]
  refine ⟨σ, seqBins_partition hm h0 (h1 N le_rfl), hσ0, hσ1, ?_, ?_⟩
  · have hs : markedLoss f X σ (seqBins t N) = ∑ i ∈ Finset.range N,
        fitLoss f (t i) (t (i + 1)) ((c (i + 1) : ℝ) / n - (c i : ℝ) / n) := by
      rw [markedLoss, seqBins_sum hm (fun e => fitLoss f e.1 e.2 (markedMass X σ e))
        (fun x => by simp [fitLoss])]
      exact Finset.sum_congr rfl fun i _ => by rw [hmass]
    rw [hs]
    simp_rw [seqBins_lossOf (hTm _)]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine Tendsto.congr' (f₁ := fun j => fitLoss f (T j i) (T j (i + 1))
      ((c (i + 1) : ℝ) / n - (c i : ℝ) / n)) ?_ ?_
    · filter_upwards [hc i, hc (i + 1)] with j h₁ h₂
      exact (hterm i j ⟨h₁, h₂⟩).symm
    · by_cases h : t i = t (i + 1)
      · rw [← hrep i h, sub_self]
        simp only [fitLoss, zero_div, sub_zero]
        exact tendsto_integral hf.two (hlim i) (hlim (i + 1))
      · exact tendsto_fitLoss hf h (hlim i) (hlim (i + 1)) _
  · have hall : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (N + 1), rank X (T j i) = c i :=
      (eventually_all_finset _).mpr fun i _ => hc i
    filter_upwards [hall] with j hj
    have hmass' (i : ℕ) (hi : i ∈ Finset.range N) : sampleMass X (T j i) (T j (i + 1)) =
        markedMass X σ (t i, t (i + 1)) := by
      have hi' := Finset.mem_range.mp hi
      rw [hmass, sampleMass_eq X (hTm j (Nat.le_succ i)), leftCDF_eq_rank, leftCDF_eq_rank,
        hj i (Finset.mem_range.mpr (by omega)), hj (i + 1) (Finset.mem_range.mpr (by omega))]
    have hself' (x : ℝ) : sampleMass X x x = 0 := by rw [sampleMass_eq X le_rfl, sub_self]
    constructor
    · rw [occupied, markedOccupied, Finset.card_filter, Finset.card_filter,
        seqBins_sum (hTm j) (fun e => if 0 < sampleMass X e.1 e.2 then 1 else 0)
          (fun x => by simp [hself']),
        seqBins_sum hm (fun e => if 0 < markedMass X σ e then 1 else 0) (fun x => by simp [hself])]
      exact Finset.sum_congr rfl fun i hi => by simp only [hmass' i hi]
    · intro k hk
      have hk' : (0 : ℝ) ≠ k := by
        have : (0 : ℝ) < k := by exact_mod_cast hk
        exact this.ne
      rw [sizeCount, markedSize, Finset.card_filter, Finset.card_filter,
        seqBins_sum (hTm j) (fun e => if (n : ℝ) * sampleMass X e.1 e.2 = k then 1 else 0)
          (fun x => by simp [hself', hk']),
        seqBins_sum hm (fun e => if (n : ℝ) * markedMass X σ e = k then 1 else 0)
          (fun x => by simp [hself, hk'])]
      exact Finset.sum_congr rfl fun i hi => by simp only [hmass' i hi]

/-- Partitions of loss within `τ` of every other partition. -/
def BorelCounts.Near (f : ℝ → ℝ) (X : Fin n → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  FreePartition B ∧ ∀ C, FreePartition C → lossOf f X B ≤ lossOf f X C + τ

open BorelCounts (Near)

/-- The two partitions have the same occupied bin sizes, with multiplicity. -/
def SameSizes (X : Fin n → ℝ) (B : Bins) (σ : ℝ → Bool) (C : Bins) : Prop :=
  occupied X B = markedOccupied X σ C ∧ ∀ k : ℕ, 1 ≤ k → sizeCount X B k = markedSize X σ C k

/-- **Compactness.** Any sequence of partitions approaching the infimum agrees infinitely
often, in all occupied bin sizes, with one marked minimizer. -/
theorem marked_limit (hf : SquareInt f) (hn : n ≠ 0)
    {B : ℕ → Bins} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) (hB : ∀ j, Near f X (τ j) (B j)) :
    ∃ σ C, MarkedMin f X σ C ∧ ∃ᶠ j in atTop, SameSizes X (B j) σ C := by
  choose C hC hcard hloss hocc hsize using fun j => (hB j).1.drop_empty hf X
  choose T hTm hT0 hT1 hTB using fun j => (hC j).exists_seq (hcard j)
  have hmem (j i : ℕ) : T j i ∈ Icc (0 : ℝ) 1 :=
    ⟨hT0 j ▸ hTm j (Nat.zero_le i), hT1 j (max (2 * n + 1) i) (le_max_left _ _) ▸
      hTm j (le_max_right _ _)⟩
  let s : ℕ → ℕ → Icc (0 : ℝ) 1 × Fin (n + 1) := fun j i =>
    (⟨T j i, hmem j i⟩, ⟨rank X (T j i), Nat.lt_succ_of_le (rank_le X _)⟩)
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq s
  rw [tendsto_pi_nhds] at ha
  let U : Bins := {(0, 1)}
  have hU : FreePartition U := (unit_partition (G := 1) (by decide)).free
  have hτ' := hτ.comp hφ.tendsto_atTop
  obtain ⟨σ, h₁, h₂, h₃, h₄, h₅⟩ := list_limit (N := 2 * n + 1) (T := fun j => T (φ j))
    (t := fun i => (a i).1.1) (c := fun i => (a i).2.1) (L := lossOf f X U + 1) hf hn
    (fun j => hTm _) (fun j => hT0 _) (fun j => hT1 _)
    (fun i => (continuous_subtypeVal.tendsto _).comp ((continuous_fst.tendsto _).comp (ha i)))
    (fun i => by
      have h : Tendsto (fun j => (s (φ j) i).2) atTop (𝓝 (a i).2) :=
        (continuous_snd.tendsto _).comp (ha i)
      rw [nhds_discrete, tendsto_pure] at h
      exact h.mono fun j hj => congrArg Fin.val hj)
    (by
      filter_upwards [hτ'.eventually_lt_const one_pos] with j hj
      rw [← hTB, hloss]
      have := (hB (φ j)).2 U hU
      simp only [Function.comp_apply] at hj
      linarith)
  refine ⟨σ, _, ⟨h₁, h₂, h₃, fun D hD => ?_⟩, hφ.tendsto_atTop.frequently
    (h₅.mono fun j hj => ?_).frequently⟩
  · have : Tendsto (fun j => lossOf f X D + τ (φ j)) atTop (𝓝 (lossOf f X D + 0)) :=
      tendsto_const_nhds.add hτ'
    rw [add_zero] at this
    refine le_of_tendsto_of_tendsto' h₄ this fun j => ?_
    rw [← hTB, hloss]
    exact (hB (φ j)).2 D hD
  · rw [← hTB] at hj
    exact ⟨(hocc _).symm.trans hj.1, fun k hk => (hsize _ k hk).symm.trans (hj.2 k hk)⟩

theorem exists_near_loss (hf : SquareInt f) (X : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B, Near f X τ B := by
  obtain ⟨B, hB, h⟩ := exists_near f X hτ
  refine ⟨B, hB, fun C hC => ?_⟩
  rw [← hB.histLoss_eq_sum hf, ← hC.histLoss_eq_sum hf]
  exact h C hC

/-- The infimum is attained in the closure. -/
theorem exists_markedMin (hf : SquareInt f) (hn : n ≠ 0) :
    ∃ σ C, MarkedMin f X σ C := by
  choose B hB using fun j : ℕ => exists_near_loss hf X (Nat.one_div_pos_of_nat (n := j) (α := ℝ))
  obtain ⟨σ, C, h, _⟩ := marked_limit hf hn tendsto_one_div_add_atTop_nhds_zero_nat hB
  exact ⟨σ, C, h⟩

/-- **Transfer to near-minimizers.** On each sample there is a positive tolerance below which
every ordinary partition has the occupied bin sizes of some marked minimizer. -/
theorem near_sizes (hf : SquareInt f) (hn : n ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ B, Near f X τ B → ∃ σ C, MarkedMin f X σ C ∧ SameSizes X B σ C := by
  by_contra! h
  choose B hB hbad using fun j : ℕ => h _ (Nat.one_div_pos_of_nat (n := j) (α := ℝ))
  obtain ⟨σ, C, hC, hfr⟩ := marked_limit hf hn tendsto_one_div_add_atTop_nhds_zero_nat hB
  obtain ⟨j, hj⟩ := hfr.exists
  exact hbad j σ C hC hj

/-- Conversely each marked minimizer is approached by ordinary partitions with its sizes. -/
theorem MarkedMin.approx (hf : SquareInt f) {σ : ℝ → Bool} {C : Bins} (h : MarkedMin f X σ C)
    {τ : ℝ} (hτ : 0 < τ) : ∃ B, Near f X τ B ∧ SameSizes X B σ C := by
  obtain ⟨h₁, h₂⟩ := marked_approx hf X h.valid h.zero h.one
  obtain ⟨ε, ⟨hp, hinj, hm⟩, hl⟩ :=
    (h₁.and (h₂.eventually_lt_const (lt_add_of_pos_right _ hτ))).exists
  refine ⟨_, ⟨hp, fun D hD => ?_⟩, ?_, fun k _ => ?_⟩
  · linarith [h.best D hD]
  · rw [occupied, markedOccupied, Finset.card_filter, Finset.card_filter, nudgeBins,
      Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun e he => by simp only [hm e he]
  · rw [sizeCount, markedSize, Finset.card_filter, Finset.card_filter, nudgeBins,
      Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun e he => by simp only [hm e he]

/-- **The limiting counts are the counts of marked minimizers.** -/
theorem oracleCounts_eq (hf : SquareInt f) (hn : n ≠ 0) :
    oracleCounts f X = {m | ∃ σ C, MarkedMin f X σ C ∧ markedOccupied X σ C = m} := by
  ext m
  constructor
  · intro hm
    obtain ⟨τ, hτ, h⟩ := near_sizes hf hn
    obtain ⟨B, hB, hl, rfl⟩ := hm τ hτ
    obtain ⟨σ, C, hC, hs⟩ := h B ⟨hB, fun D hD => by
      rw [← hB.histLoss_eq_sum hf, ← hD.histLoss_eq_sum hf]; exact hl D hD⟩
    exact ⟨σ, C, hC, hs.1.symm⟩
  · rintro ⟨σ, C, hC, rfl⟩ τ hτ
    obtain ⟨B, hB, hs⟩ := hC.approx hf hτ
    refine ⟨B, hB.1, fun D hD => ?_, hs.1⟩
    rw [hB.1.histLoss_eq_sum hf, hD.histLoss_eq_sum hf]
    exact hB.2 D hD

/-- For the linear density this is the finite set `limitCounts` used for the count bounds. -/
theorem mem_limitCounts_iff (X : Fin n → ℝ) (m : ℕ) :
    m ∈ limitCounts X ↔ m ∈ oracleCounts density X := by
  rw [mem_limitCounts]
  have hl {B : Bins} (hB : FreePartition B) : histLoss density X B = totalLoss X B :=
    hB.histLoss_eq_sum density_squareInt X
  constructor
  · intro h τ hτ
    obtain ⟨B, hB, hlt, hm⟩ := mem_nearCounts.mp (h τ hτ)
    refine ⟨B, hB, fun C hC => ?_, hm⟩
    rw [hl hB, hl hC]
    linarith [freeLoss_le X hC]
  · intro h τ hτ
    obtain ⟨B, hB, hle, hm⟩ := h (τ / 2) (by linarith)
    refine mem_nearCounts.mpr ⟨B, hB, ?_, hm⟩
    have := (nearFit_free_iff (X := X) (B := B) (τ := τ / 2)).mp
      ⟨hB, fun C hC => by rw [← hl hB, ← hl hC]; exact hle C hC⟩
    linarith [this.2]

end OracleCount
