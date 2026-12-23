module

public import PhiFinite.PinExcess
public import SharpCount.Block

/-! # The blocks of Step 2

Section 8 of `oracle/notes/phi-law-finite.md`. A block has B = bH cells. It has N candidates for a
pin near each end, in zones of Z = zH cells. A block is good if both zones have a flat candidate
and no bin that meets the block is long. `good_pinned`: the pins of the good blocks can be used.
`rest_card`: the number of the intervals of H cells that are not in the core of a good block. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

/-- All N candidates from b on fail. -/
def NoPin (δ γ : ℝ) (Λ N b : ℕ) : Set (ℕ → ℝ) :=
  {g | ∀ k, k < N → g ∈ (FlatAt δ γ Λ (cand b Λ k))ᶜ}

/-- No bin that meets the block i is longer than half of Λ. -/
def NoLong (δ : ℝ) (Λ B : ℕ) (π : Finset ℕ) (i : ℕ) : Prop :=
  ∀ x, i*B ≤ x → x < (i+1)*B → wid δ (lo π x) (hi π x) < Λ*δ/2

section
variable {δ γ : ℝ} {G Λ N B Z m : ℕ} {π : Finset ℕ} {g : ℕ → ℝ}

theorem pick_flat' {b : ℕ} (h : g ∉ NoPin δ γ Λ N b) : g ∈ FlatAt δ γ Λ (pick δ γ Λ N b g) := by
  refine pick_flat ?_
  by_contra hc
  exact h fun k hk h1 => hc ⟨k, hk, h1⟩

theorem pick_even {b : ℕ} (hb : Even b) (hΛ : Even Λ) (g : ℕ → ℝ) :
    Even (pick δ γ Λ N b g) := by
  unfold pick cand
  exact hb.add (hΛ.mul_left _)

/-- Near a point of such a block the bins are short. -/
theorem noLong_near (hδ : 0 < δ) (hπ : Part π m) (hG0 : 0 < G) (hG : 2*G ≤ Λ) {i c : ℕ}
    (h : NoLong δ Λ B π i) (h1 : i*B + Λ ≤ c) (h2 : c + Λ ≤ (i+1)*B) (h3 : c + Λ ≤ m) :
    c ≤ lo π (c-G) + Λ ∧ hi π (c+G-1) ≤ c + Λ := by
  have key {x : ℕ} (hx : i*B ≤ x) (hx' : x < (i+1)*B) (hm : x < m) :
      2*(hi π x) < 2*(lo π x) + Λ := by
    have h4 := h x hx hx'
    unfold wid at h4
    have h5 : ((hi π x : ℝ) - lo π x) < Λ/2 := by
      by_contra h6
      have := mul_le_mul_of_nonneg_right (not_lt.1 h6) hδ.le
      linarith
    have h6 : (2*(hi π x) : ℝ) < 2*(lo π x) + Λ := by linarith
    exact_mod_cast h6
  have a1 := key (x := c-G) (by omega) (by omega) (by omega)
  have a2 := key (x := c+G-1) (by omega) (by omega) (by omega)
  have b1 := lt_hi hπ.2.1 (show c-G < m by omega)
  have b2 := lo_le π (c+G-1)
  omega

/-- The left pin of the block i. -/
def pinL (δ γ : ℝ) (Λ N B : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℕ := pick δ γ Λ N (i*B) g

/-- The right pin of the block i. -/
def pinR (δ γ : ℝ) (Λ N B Z : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℕ := pick δ γ Λ N (i*B + (B-Z)) g

theorem pinL_mem (hN : 0 < N) (hZ : 2*N*Λ = Z) (i : ℕ) :
    i*B + Λ ≤ pinL δ γ Λ N B g i ∧ pinL δ γ Λ N B g i + Λ ≤ i*B + Z :=
  ⟨pick_ge g, hZ ▸ pick_le hN g⟩

theorem pinR_mem (hN : 0 < N) (hZ : 2*N*Λ = Z) (hB : 2*Z ≤ B) (i : ℕ) :
    i*B + (B-Z) + Λ ≤ pinR δ γ Λ N B Z g i ∧ pinR δ γ Λ N B Z g i + Λ ≤ (i+1)*B := by
  refine ⟨pick_ge g, ?_⟩
  have := pick_le (δ := δ) (γ := γ) (Λ := Λ) (b := i*B + (B-Z)) hN g
  rw [hZ] at this
  rw [Nat.add_mul, one_mul]
  unfold pinR
  omega

/-- **The pins of the good blocks.** -/
theorem good_pinned (hδ : 0 < δ) (hπ : Part π m) (hG0 : 0 < G) (hG : 2*G ≤ Λ) (hN : 0 < N)
    (hΛ : Even Λ) (hZ : 2*N*Λ = Z) (hBe : Even B) (hB : 2*Z ≤ B) (I : Finset ℕ)
    (hI : ∀ i ∈ I, (i+1)*B ≤ m ∧ g ∉ NoPin δ γ Λ N (i*B) ∧ g ∉ NoPin δ γ Λ N (i*B + (B-Z)) ∧
      NoLong δ Λ B π i) :
    Pinned δ γ G Λ (path δ g) π m
      (I.image (pinL δ γ Λ N B g) ∪ I.image (pinR δ γ Λ N B Z g)) := by
  have hZe : Even Z := hZ ▸ hΛ.mul_left _
  have hBZ : Even (B - Z) := hBe.tsub hZe
  have hs : ∀ i j : ℕ, i < j → (i+1)*B ≤ j*B := fun i j h => Nat.mul_le_mul_right B h
  have hs1 : ∀ i, (i+1)*B = i*B + B := fun i => by rw [Nat.add_mul, one_mul]
  -- each pin alone
  have mem : ∀ c ∈ I.image (pinL δ γ Λ N B g) ∪ I.image (pinR δ γ Λ N B Z g), ∃ i ∈ I,
      (c = pinL δ γ Λ N B g i ∨ c = pinR δ γ Λ N B Z g i) := fun c hc => by
    rcases Finset.mem_union.1 hc with hc | hc <;>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
    · exact ⟨i, hi, .inl rfl⟩
    · exact ⟨i, hi, .inr rfl⟩
  intro c hc
  obtain ⟨i, hi, hci⟩ := mem c hc
  obtain ⟨h1, h2, h3, h4⟩ := hI i hi
  have l := pinL_mem (δ := δ) (γ := γ) (g := g) (B := B) hN hZ i
  have r := pinR_mem (δ := δ) (γ := γ) (g := g) hN hZ hB i
  have e := hs1 i
  have hc1 : i*B + Λ ≤ c ∧ c + Λ ≤ (i+1)*B := by rcases hci with rfl | rfl <;> omega
  have hfl : Even c ∧ g ∈ FlatAt δ γ Λ c := by
    rcases hci with rfl | rfl
    · exact ⟨pick_even (hBe.mul_left i) hΛ g, pick_flat' h2⟩
    · exact ⟨pick_even ((hBe.mul_left i).add hBZ) hΛ g, pick_flat' h3⟩
  obtain ⟨n1, n2⟩ := noLong_near hδ hπ hG0 hG h4 hc1.1 hc1.2 (hc1.2.trans h1)
  refine ⟨hfl.1, by omega, by omega, fun x hx hx' => hfl.2 x ⟨hx, hx'⟩, n1, n2,
    fun c' hc' hlt => ?_⟩
  obtain ⟨j, hj, hcj⟩ := mem c' hc'
  have l' := pinL_mem (δ := δ) (γ := γ) (g := g) (B := B) hN hZ j
  have r' := pinR_mem (δ := δ) (γ := γ) (g := g) hN hZ hB j
  have e' := hs1 j
  rcases lt_trichotomy i j with h | h | h
  · have := hs i j h
    rcases hci with rfl | rfl <;> rcases hcj with rfl | rfl <;> omega
  · subst h
    rcases hci with rfl | rfl <;> rcases hcj with rfl | rfl <;> omega
  · have := hs j i h
    rcases hci with rfl | rfl <;> rcases hcj with rfl | rfl <;> omega

end

/-! ### The other intervals -/

/-- The intervals in the core of the block i. -/
def blockCore (b z i : ℕ) : Finset ℕ := Finset.Ico (i*b + z) (i*b + (b-z))

/-- The intervals that are in no core of a block of I. -/
def restSet (b z K : ℕ) (I : Finset ℕ) : Finset ℕ := Finset.range K \ I.biUnion (blockCore b z)

theorem rest_card {b z K : ℕ} (hb : 0 < b) (hz : 2*z ≤ b) (I : Finset ℕ) :
    (restSet b z K I).card ≤ b + 2*z*(K/b) + b*(Finset.range (K/b) \ I).card := by
  set J := K/b
  have hsub : restSet b z K I ⊆ Finset.Ico (J*b) (J*b+b) ∪
      ((Finset.range J).biUnion (fun i => Finset.Ico (i*b) (i*b+z) ∪
        Finset.Ico (i*b+(b-z)) (i*b+b)) ∪
      (Finset.range J \ I).biUnion fun i => Finset.Ico (i*b) (i*b+b)) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk
    rw [Finset.mem_range] at h1
    have h3 : k/b*b ≤ k := Nat.div_mul_le_self k b
    have h4 : k < k/b*b + b := Nat.lt_div_mul_add hb
    have h5 : k/b ≤ J := Nat.div_le_div_right h1.le
    rcases h5.eq_or_lt with h6 | h6
    · rw [h6] at h3 h4
      exact Finset.mem_union_left _ (Finset.mem_Ico.2 ⟨h3, h4⟩)
    · refine Finset.mem_union_right _ ?_
      by_cases h7 : k/b ∈ I
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨k/b, Finset.mem_range.2 h6, ?_⟩)
        have h8 : k ∉ blockCore b z (k/b) := fun h => h2 (Finset.mem_biUnion.2 ⟨_, h7, h⟩)
        rw [blockCore, Finset.mem_Ico] at h8
        rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
        omega
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨k/b, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 h6, h7⟩, Finset.mem_Ico.2 ⟨h3, h4⟩⟩)
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have c1 : (Finset.Ico (J*b) (J*b+b)).card = b := by rw [Nat.card_Ico]; omega
  have c2 : ((Finset.range J).biUnion (fun i => Finset.Ico (i*b) (i*b+z) ∪
      Finset.Ico (i*b+(b-z)) (i*b+b))).card ≤ (Finset.range J).card * (2*z) := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]
    omega
  have c3 : ((Finset.range J \ I).biUnion fun i => Finset.Ico (i*b) (i*b+b)).card ≤
      (Finset.range J \ I).card * b := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
    rw [Nat.card_Ico]
    omega
  have c4 := Finset.card_union_le ((Finset.range J).biUnion (fun i => Finset.Ico (i*b) (i*b+z) ∪
      Finset.Ico (i*b+(b-z)) (i*b+b)))
      ((Finset.range J \ I).biUnion fun i => Finset.Ico (i*b) (i*b+b))
  rw [Finset.card_range] at c2
  rw [c1]
  have e1 : J*(2*z) = 2*z*J := mul_comm _ _
  have e2 : (Finset.range J \ I).card * b = b * (Finset.range J \ I).card := mul_comm _ _
  omega

/-- A sum over all intervals: the cores of the blocks of I and the rest. -/
theorem sum_split {b z K : ℕ} (hz : 2*z ≤ b) (I : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ Finset.range K, f k ≤
      ∑ i ∈ I, ∑ k ∈ blockCore b z i, f k + ∑ k ∈ restSet b z K I, f k := by
  have hd : (I : Set ℕ).PairwiseDisjoint (blockCore b z) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun k h1 h2 => ?_
    rw [blockCore, Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · have := Nat.mul_le_mul_right b (show i+1 ≤ j from h)
      rw [Nat.add_mul, one_mul] at this
      omega
    · have := Nat.mul_le_mul_right b (show j+1 ≤ i from h)
      rw [Nat.add_mul, one_mul] at this
      omega
  rw [← Finset.sum_biUnion hd, restSet, ← Finset.sum_union Finset.disjoint_sdiff]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hf k
  rw [Finset.union_sdiff_self_eq_union]
  exact Finset.mem_union_right _ hk

end OracleCount.PhiFinite
