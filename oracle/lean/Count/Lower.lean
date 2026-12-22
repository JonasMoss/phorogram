module

public import Count.BufferTubes
public import Count.Majorant

/-! Reduction of the simultaneous lower bound to the frequency of good blocks.
The event is common to all resolutions and all ties. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

open Filter

/-- The index only records the start of the central window. -/
def ManyBlocks {n : ℕ} (X : Fin n → ℝ) (T H L d γ η β α : ℝ) : Prop :=
  ∃ s : Finset ℝ, α*T ≤ (s.card:ℝ) ∧
    (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d)) ∧
    ∀ p ∈ s, GoodBlock X T H L d γ η β p

def LargeCounts {n : ℕ} (X : Fin n → ℝ) (D c : ℝ) : Prop :=
  (∀ G : ℕ, D*(n:ℝ)^2 ≤ G → ∀ B, GridMinimizer X G B →
    c * (n:ℝ)^(2/3:ℝ) ≤ occupied X B) ∧
  (∀ B, NearFit X (fun _ => True) B (c/(n:ℝ)^3) →
    c * (n:ℝ)^(2/3:ℝ) ≤ occupied X B)

variable {H L d γ η β ρ α : ℝ}

theorem large_counts_of_blocks (a : BufferParams η H L d ρ γ) (hβ : 0 < β) (hα : 0 < α) :
    ∃ D c N : ℝ, 0 < D ∧ 0 < c ∧ ∀ (n : ℕ) (X : Fin n → ℝ),
      N ≤ (n:ℝ)^(1/3:ℝ) → (∀ i, X i ∈ Ioo (0:ℝ) 1) → Function.Injective (sampleTimes n X).2 →
      ManyBlocks X ((n:ℝ)^(1/3:ℝ)) H L d γ η β α → LargeCounts X D c := by
  obtain ⟨D,b,κ,N,hD,hb,_,hw⟩ := lower_scale a.hd a.fine hβ
  let c := min b (α*β*√d)
  have hc : 0 < c := by have := a.hd; unfold c; positivity
  refine ⟨D,c,N,hD,hc,?_⟩
  rintro n X hN hx hi ⟨s,hcard,hd,hgood⟩
  let T := (n:ℝ)^(1/3:ℝ)
  obtain ⟨ht,hn,he⟩ := cube_scale n
  have bound {G : ℕ} {B : Bins} {allowed : ℝ → Prop} {ε : ℝ}
      (hg : D*(n:ℝ)^2 ≤ G) (hall : ∀ x, OnGrid G x → allowed x)
      (hε : ε ≤ b/(n:ℝ)^3) (h : NearFit X allowed B ε) :
      c * (n:ℝ)^(2/3:ℝ) ≤ occupied X B := by
    have w := hw n G T ε hN hn hg hε
    rw [← he]
    calc
      c*T^2 ≤ (α*β*√d)*T^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = α*T * (β*T*√d) := by ring
      _ ≤ (s.card:ℝ) * (β*T*√d) := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (mul_nonneg hβ.le ht) (sqrt_nonneg _))
      _ ≤ _ := h.blocks_le_occupied hall a w hx hi s id hd hgood
  constructor
  · exact fun G hg B h => bound hg (fun _ => id) (by positivity) h
  · exact fun B h => bound (Nat.le_ceil (D*(n:ℝ)^2)) (fun _ _ => trivial)
      (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) h

/-- A measurable high-probability subevent suffices. The property itself
can quantify over an uncountable class of fits. -/
def WithHighProbability (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    (iidLaw linearLaw n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, P n X

theorem WithHighProbability.transfer {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (hp : WithHighProbability P)
    (h : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ioo (0:ℝ) 1) →
      Function.Injective (sampleTimes n X).2 → P n X → Q n X) : WithHighProbability Q := by
  intro δ hδ
  filter_upwards [hp δ hδ,h] with n he hn
  obtain ⟨E,hm,hp,hE⟩ := he
  have ha : ∀ᵐ X ∂iidLaw linearLaw n,
      (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective (sampleTimes n X).2 :=
    (linearLaw_pi_interior n).and (sampleTimes_injective n)
  obtain ⟨Z,hZ,hZm,hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  refine ⟨(Eᶜ ∪ Z)ᶜ,(hm.compl.union hZm).compl,?_,?_⟩
  · rw [compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    simpa [measureReal_def,hZ0] using hp
  · intro X hx
    have hxE : X ∈ E := by by_contra hnot; exact hx (.inl hnot)
    have hxZ := not_not.mp (fun hnot => hx (.inr (hZ (show X ∈ _ from hnot))))
    exact hn X hxZ.1 hxZ.2 (hE X hxE)

private theorem cube_tendsto : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

/-- The outstanding hypothesis is frequency for *buffered* crossings. -/
theorem lower_of_frequency (a : BufferParams η H L d ρ γ) (hβ : 0 < β) (hα : 0 < α)
    (hf : WithHighProbability (fun n X => ManyBlocks X ((n:ℝ)^(1/3:ℝ)) H L d γ η β α)) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ WithHighProbability (fun _ X => LargeCounts X D c) := by
  obtain ⟨D,c,N,hD,hc,h⟩ := large_counts_of_blocks a hβ hα
  refine ⟨D,c,hD,hc,hf.transfer ?_⟩
  filter_upwards [cube_tendsto.eventually_ge_atTop N] with n hn
  exact fun X => h n X hn

/-- The probability input can be stated entirely in terms of right-continuous
increments, using a linear return tube and flat tubes on both sides. -/
def ManyTubeBlocks {n : ℕ} (X : Fin n → ℝ) (T A L d γ η β α : ℝ) : Prop :=
  ∃ s : Finset ℝ, α*T ≤ (s.card:ℝ) ∧
    (s : Set ℝ).PairwiseDisjoint (fun p => Ioc p (p+d)) ∧
    ∀ p ∈ s, BufferTubes (blockCenter X T) T A L p d γ ∧
      GoodCrossings η β (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) (sampleTimes n X))

theorem lower_of_tube_frequency {A : ℝ} (hA : 0 ≤ A) (a : BufferParams η (A+131) L d ρ γ)
    (hβ : 0 < β) (hα : 0 < α)
    (hf : WithHighProbability (fun n X => ManyTubeBlocks X ((n:ℝ)^(1/3:ℝ)) A L d γ η β α)) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ WithHighProbability (fun _ X => LargeCounts X D c) := by
  apply lower_of_frequency a hβ hα
  apply hf.transfer
  have hγ := a.tube
  filter_upwards [cube_tendsto.eventually_ge_atTop (1/(γ/2))] with n hn
  rintro X hx hi ⟨s,hs,hdis,hblock⟩
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hj : 1 / (n:ℝ)^(1/3:ℝ) ≤ γ/2 :=
    (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hn)
  exact ⟨s,hs,hdis,fun p hp => (hblock p hp).1.good a ht (cube_scale n).2.1 hj hA hi hx
    (hblock p hp).2⟩

end OracleCount
