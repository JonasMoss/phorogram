module

public import TameBins.SureObs
public import TameBins.SureBlocksMain
import Mathlib.Tactic

/-!
# Families of blocks

`Fam`: a set `U` is the union of disjoint blocks that have the exchange property off a rare event, for all
samples in `A`. The number of blocks, the sums of the sizes and the probabilities are bounded by numbers
that add up for unions (`Fam.union`, `Fam.biUnion`). `Fam.centre` is `chain` for a family.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {M : ℕ → ℝ} {A : Set (Fin n → ℝ)} {U U' : Set ℝ}
  {c c' q q' p p' β β' a b s s' : ℝ}

/-- One block, for the samples in `A`. -/
structure Block (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (M : ℕ → ℝ) (A : Set (Fin n → ℝ)) (i : ℝ × ℝ)
    (s s' : ℝ) (Z Y : Batch → ℝ) (Bad : Set (Fin n → ℝ)) : Prop where
  link : Link f D n M i.1 i.2 s Z
  loc : Loc f n M i.1 i.2 s' Y
  swap : ∀ᵐ X ∂samples f n, X ∈ A → X ∉ Bad →
    ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 1) → Swap f D g X i.1 i.2 (6 * Y (draw n X))

/-- **A family of blocks** with the union `U`: at most `c` blocks, the squares of the sizes have the sums
`q`, the sizes of the errors have the sum `p`, and the exceptional event has the probability `β`. -/
def Fam (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (M : ℕ → ℝ) (A : Set (Fin n → ℝ)) (U : Set ℝ)
    (c q p β : ℝ) : Prop :=
  ∃ (I : Finset (ℝ × ℝ)) (s s' : ℝ × ℝ → ℝ) (Z Y : ℝ × ℝ → Batch → ℝ) (Bad : ℝ × ℝ → Set (Fin n → ℝ)),
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico i.1 i.2) (Ico j.1 j.2)) ∧ (U = ⋃ i ∈ I, Ico i.1 i.2) ∧
    (∀ i ∈ I, Block f D n M A i (s i) (s' i) (Z i) (Y i) (Bad i)) ∧ I.card ≤ c ∧
    ∑ i ∈ I, s i ^ 2 ≤ q ∧ ∑ i ∈ I, s' i ^ 2 ≤ q ∧ ∑ i ∈ I, s' i ≤ p ∧
    ∑ i ∈ I, (samples f n).real (Bad i) ≤ β

theorem Fam.empty : Fam f D n M A ∅ 0 0 0 0 :=
  ⟨∅, 0, 0, 0, 0, fun _ => ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem Fam.mono (h : Fam f D n M A U c q p β) (h1 : c ≤ c') (h2 : q ≤ q') (h3 : p ≤ p')
    (h4 : β ≤ β') : Fam f D n M A U c' q' p' β' := by
  obtain ⟨I, s, s', Z, Y, B, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h
  exact ⟨I, s, s', Z, Y, B, k1, k2, k3, k4.trans h1, k5.trans h2, k6.trans h2, k7.trans h3,
    k8.trans h4⟩

/-- One block is a family. -/
theorem Block.fam {i : ℝ × ℝ} {Z Y : Batch → ℝ} {Bad : Set (Fin n → ℝ)}
    (h : Block f D n M A i s s' Z Y Bad) (hs : s' ≤ s) :
    Fam f D n M A (Ico i.1 i.2) 1 (s ^ 2) s' ((samples f n).real Bad) := by
  have h0 := h.loc.pos
  refine ⟨{i}, fun _ => s, fun _ => s', fun _ => Z, fun _ => Y, fun _ => Bad, ?_, by simp, by simpa,
    by simp, by simp, ?_, by simp, by simp⟩
  · simp only [Finset.mem_singleton]
    rintro i rfl j rfl h
    exact absurd rfl h
  · simp only [Finset.sum_singleton]
    exact pow_le_pow_left₀ h0.le hs 2

theorem Fam.union (h : Fam f D n M A U c q p β) (h' : Fam f D n M A U' c' q' p' β')
    (hU : Disjoint U U') : Fam f D n M A (U ∪ U') (c + c') (q + q') (p + p') (β + β') := by
  classical
  obtain ⟨I, s, t, Z, Y, B, k1, rfl, k3, k4, k5, k6, k7, k8⟩ := h
  obtain ⟨I', s', t', Z', Y', B', l1, rfl, l3, l4, l5, l6, l7, l8⟩ := h'
  have cross {i j : ℝ × ℝ} (hi : i ∈ I) (hj : j ∈ I') : Disjoint (Ico i.1 i.2) (Ico j.1 j.2) :=
    hU.mono (subset_biUnion_of_mem (u := fun i : ℝ × ℝ => Ico i.1 i.2) hi)
      (subset_biUnion_of_mem (u := fun i : ℝ × ℝ => Ico i.1 i.2) hj)
  have hd : Disjoint I I' := Finset.disjoint_left.2 fun i hi hi' => by
    have h1 := (k3 i hi).link.lt
    exact disjoint_left.1 (cross hi hi') (show i.1 ∈ Ico i.1 i.2 from ⟨le_rfl, h1⟩) ⟨le_rfl, h1⟩
  have hn {i : ℝ × ℝ} (hi : i ∈ I') : i ∉ I := fun h => Finset.disjoint_left.1 hd h hi
  have sum (u v : ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ) (h1 : ∀ i ∈ I, w i = u i) (h2 : ∀ i ∈ I', w i = v i) :
      ∑ i ∈ I ∪ I', w i = ∑ i ∈ I, u i + ∑ i ∈ I', v i := by
    rw [Finset.sum_union hd, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  refine ⟨I ∪ I', fun i => if i ∈ I then s i else s' i, fun i => if i ∈ I then t i else t' i,
    fun i => if i ∈ I then Z i else Z' i, fun i => if i ∈ I then Y i else Y' i,
    fun i => if i ∈ I then B i else B' i, fun i hi j hj hij => ?_, ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 hi with hi | hi <;> rcases Finset.mem_union.1 hj with hj | hj
    exacts [k1 i hi j hj hij, cross hi hj, (cross hj hi).symm, l1 i hi j hj hij]
  · ext x
    simp only [mem_union, mem_iUnion, exists_prop, Finset.mem_union, or_and_right, exists_or]
  · by_cases h : i ∈ I
    · simp only [h, ite_true]; exact k3 i h
    · simp only [h, ite_false]
      exact l3 i ((Finset.mem_union.1 hi).resolve_left h)
  · rw [Finset.card_union_of_disjoint hd]; push_cast; linarith
  · rw [sum (s · ^ 2) (s' · ^ 2) _ (fun i hi => by simp only [hi, ite_true]) fun i hi => by
      simp only [hn hi, ite_false]]; linarith
  · rw [sum (t · ^ 2) (t' · ^ 2) _ (fun i hi => by simp only [hi, ite_true]) fun i hi => by
      simp only [hn hi, ite_false]]; linarith
  · rw [sum t t' _ (fun i hi => by simp only [hi, ite_true]) fun i hi => by
      simp only [hn hi, ite_false]]; linarith
  · rw [sum (fun i => (samples f n).real (B i)) (fun i => (samples f n).real (B' i)) _ (fun i hi => by simp only [hi, ite_true]) fun i hi => by
      simp only [hn hi, ite_false]]; linarith

theorem Fam.biUnion {ι : Type*} (J : Finset ι) {U : ι → Set ℝ} {c q p β : ι → ℝ}
    (h : ∀ j ∈ J, Fam f D n M A (U j) (c j) (q j) (p j) (β j))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (U i) (U j)) :
    Fam f D n M A (⋃ j ∈ J, U j) (∑ j ∈ J, c j) (∑ j ∈ J, q j) (∑ j ∈ J, p j) (∑ j ∈ J, β j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using Fam.empty
  | insert j J hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj,
      Finset.sum_insert hj]
    refine (h j (Finset.mem_insert_self j J)).union (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      fun i hi k hk => hd i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk)) ?_
    refine disjoint_iUnion₂_right.2 fun i hi => hd j (Finset.mem_insert_self j J) i
      (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)

/-- **The sums over a family have a centre.** -/
theorem Fam.centre (hf : Density f) (hD : IsDomain f D) {g : ℕ → ℝ} (hg : ∀ k, |g k| ≤ 1)
    {M : ℕ → ℝ} (hM : ∀ k, 0 ≤ M k) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℝ) (A : Set (Fin n → ℝ)) (U : Set ℝ) (c q p β : ℝ), 0 < T →
      Fam f D n M A U c q p β → c ≤ n → c ≤ θ / 17 * T → q ≤ (n : ℝ) ^ (-ρ) * T ^ 2 →
      (1 + M 2) * p ≤ θ / 17 * T → ∃ c₀, (samples f n).real {X | ¬Central f D g U c₀ (θ * T) X} ≤
        (samples f n).real Aᶜ + β + (n : ℝ) ^ (-2 : ℝ) := by
  filter_upwards [chain hf hD hg hM hρ hθ] with n H T A U c q p β hT
    ⟨I, s, s', Z, Y, B, k1, k2, k3, k4, k5, k6, k7, k8⟩ h1 h2 h3 h4
  have := hf.prob_samples n
  have hM2 := hM 2
  obtain ⟨c₀, h⟩ := H T hT (ℝ × ℝ) I (fun i => i.1) (fun i => i.2) s s' Z Y (Aᶜ ∪ ⋃ i ∈ I, B i) k1
    (fun i hi => (k3 i hi).link) (fun i hi => (k3 i hi).loc) (by exact_mod_cast k4.trans h1)
    (k4.trans h2) (k5.trans h3) (k6.trans h3)
    ((mul_le_mul_of_nonneg_left k7 (by linarith)).trans h4) (by
      have : ∀ᵐ X ∂samples f n, ∀ i ∈ I, X ∈ A → X ∉ B i →
          Swap f D g X i.1 i.2 (6 * Y i (draw n X)) := by
        rw [Finset.eventually_all]
        exact fun i hi => (k3 i hi).swap.mono fun X h h1 h2 => h h1 h2 g hg
      filter_upwards [this] with X h hX i hi
      simp only [mem_union, mem_iUnion, not_or, not_exists, mem_compl_iff, not_not] at hX
      exact h i hi hX.1 (hX.2 i hi))
  refine ⟨c₀, ?_⟩
  rw [← k2] at h
  have h5 := measureReal_union_le (μ := samples f n) Aᶜ (⋃ i ∈ I, B i)
  have h6 := measureReal_biUnion_finset_le (μ := samples f n) I B
  linarith

end TameBins.Sure
