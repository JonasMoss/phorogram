module

public import PhiFinite.RunTools

/-! # The knots with a short bin, by cases

Part D of stage 5 in `oracle/notes/phi-law-finite.md`: the cases (i) to (vi) in the proof of
Corollary 10, for one path. -/

open MeasureTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {c : ℕ → ℕ → ℝ} {δ ρ ρ₀ ρ₁ d τ Y : ℝ} {g : ℕ → ℝ} {P : Finset ℕ}

/-! ### Sums over knots -/

theorem kinkSum_or {Q Q₁ Q₂ : ℕ → ℕ → ℕ → Prop}
    (h : ∀ i p j, Next P i p → Next P p j → Q i p j → Q₁ i p j ∨ Q₂ i p j) :
    kinkSum δ g P Q ≤ kinkSum δ g P Q₁ + kinkSum δ g P Q₂ := by
  classical
  unfold kinkSum
  rw [← Finset.sum_union_inter]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
    fun x _ _ => by positivity) (Finset.sum_nonneg fun x _ => by positivity)
  rw [Finset.mem_filter] at hx
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  obtain ⟨h1, h2, h3, h4⟩ := hx
  rcases h _ _ _ h2 h3 h4 with h5 | h5
  · exact .inl ⟨h1, h2, h3, h5⟩
  · exact .inr ⟨h1, h2, h3, h5⟩

/-- A sum with small terms. A contains the knots. -/
theorem kinkSum_card {Q : ℕ → ℕ → ℕ → Prop} {A : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i p j, Next P i p → Next P p j → Q i p j → p ∈ A ∧
      |MeshExcess.slope g p j - MeshExcess.slope g i p| / √δ ≤ B) :
    kinkSum δ g P Q ≤ A.card * B := by
  classical
  unfold kinkSum
  set F := (P ×ˢ P ×ˢ P).filter fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧
    Q x.1 x.2.1 x.2.2
  have h1 : F.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun x => x.2.1) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨-, h2, h3, h4⟩ := Finset.mem_filter.1 hx
      exact (h _ _ _ h2 h3 h4).1
    · obtain ⟨-, h2, h3, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, h2', h3', -⟩ := Finset.mem_filter.1 hy
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      dsimp only at hxy h2 h3 h2' h3'
      subst hxy
      rw [h2.left_eq h2', h3.right_eq h3']
  calc _ ≤ F.card • B := Finset.sum_le_card_nsmul _ _ _ fun x hx => by
        obtain ⟨-, h2, h3, h4⟩ := Finset.mem_filter.1 hx
        exact (h _ _ _ h2 h3 h4).2
    _ = F.card * B := nsmul_eq_mul _ _
    _ ≤ _ := by gcongr

/-- Points with a long bin on the right have a large distance. -/
theorem spaced_right (hδ : 0 < δ) {p p' j : ℕ} (hp' : p' ∈ P) (h : Next P p j)
    (hL : ρ ≤ δ * ((j:ℝ) - p)) (hpp : p < p') : ρ ≤ δ * ((p':ℝ) - p) := by
  have h1 : j ≤ p' := (h.2.2.2 p' hp').resolve_left (by omega)
  have h2 : (j:ℝ) ≤ p' := by exact_mod_cast h1
  exact hL.trans (by gcongr)

/-- Points with a long bin on the left have a large distance. -/
theorem spaced_left (hδ : 0 < δ) {p p' i : ℕ} (hp : p ∈ P) (h : Next P i p')
    (hL : ρ ≤ δ * ((p':ℝ) - i)) (hpp : p < p') : ρ ≤ δ * ((p':ℝ) - p) := by
  have h1 : p ≤ i := (h.2.2.2 p hp).resolve_right (by omega)
  have h2 : (p:ℝ) ≤ i := by exact_mod_cast h1
  exact hL.trans (by gcongr)

/-! ### The cases -/

/-- The knot p has a bin shorter than ρ₀ on the left, a bin of length at least ρ₁ on the right, both
slopes and the sum of the lengths are at most Y, and the kink is at least τ. -/
def LeftCase (δ ρ₀ ρ₁ τ Y : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (i p j : ℕ) : Prop :=
  Next P i p ∧ Next P p j ∧ δ * ((p:ℝ) - i) < ρ₀ ∧ ρ₁ ≤ δ * ((j:ℝ) - p) ∧ δ * ((j:ℝ) - i) ≤ Y ∧
    |MeshExcess.slope g i p| ≤ Y * √δ ∧ |MeshExcess.slope g p j| ≤ Y * √δ ∧
    τ * √δ ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p|

/-- The mirror image: the short bin is on the right. -/
def RightCase (δ ρ₀ ρ₁ τ Y : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (i p j : ℕ) : Prop :=
  Next P i p ∧ Next P p j ∧ δ * ((j:ℝ) - p) < ρ₀ ∧ ρ₁ ≤ δ * ((p:ℝ) - i) ∧ δ * ((j:ℝ) - i) ≤ Y ∧
    |MeshExcess.slope g i p| ≤ Y * √δ ∧ |MeshExcess.slope g p j| ≤ Y * √δ ∧
    τ * √δ ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p|

open scoped Classical in
def leftKnots (δ ρ₀ ρ₁ τ Y : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) : Finset ℕ :=
  P.filter fun p => ∃ i j, LeftCase δ ρ₀ ρ₁ τ Y g P i p j

open scoped Classical in
def rightKnots (δ ρ₀ ρ₁ τ Y : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) : Finset ℕ :=
  P.filter fun p => ∃ i j, RightCase δ ρ₀ ρ₁ τ Y g P i p j

theorem mem_leftKnots {p : ℕ} (h : p ∈ leftKnots δ ρ₀ ρ₁ τ Y g P) :
    ∃ i j, LeftCase δ ρ₀ ρ₁ τ Y g P i p j := by
  classical exact (Finset.mem_filter.1 h).2

theorem mem_rightKnots {p : ℕ} (h : p ∈ rightKnots δ ρ₀ ρ₁ τ Y g P) :
    ∃ i j, RightCase δ ρ₀ ρ₁ τ Y g P i p j := by
  classical exact (Finset.mem_filter.1 h).2

/-- **The cases (i) to (iii).** What is left are the knots of `leftKnots` and `rightKnots`. -/
theorem kink_split (hδ : 0 < δ) (hρ₁ : 0 < ρ₁) (hρ₁1 : ρ₁ ≤ 1) (hτ : 0 < τ) (hY : 0 < Y) {M : ℕ}
    (hM : 1 ≤ δ * M) (hP : ∀ p ∈ P, p ≤ M) (hρ₀ : ρ₀ ≤ ρ₁) :
    shortKink δ ρ₀ g P ≤ kinkSum δ g P (fun i p j => Y < δ * ((j:ℝ) - i) ∨
        Y * √δ < |MeshExcess.slope g i p| ∨ Y * √δ < |MeshExcess.slope g p j|) +
      kinkSum δ g P (fun i p j => δ * ((p:ℝ) - i) < ρ₁ ∧ δ * ((j:ℝ) - p) < ρ₁) +
      4 * τ / ρ₁ * (δ * M) + 2 * Y * ((leftKnots δ ρ₀ ρ₁ τ Y g P).card +
        (rightKnots δ ρ₀ ρ₁ τ Y g P).card) := by
  classical
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  -- the points with a long bin on one side
  have hA (A : Finset ℕ) (h1 : ∀ p ∈ A, p ∈ P)
      (h2 : ∀ p ∈ A, ∀ q ∈ A, p < q → ρ₁ ≤ δ * ((q:ℝ) - p)) : A.card * τ ≤ 2*τ/ρ₁*(δ*M) := by
    have h3 := spaced_card (A := A) (δ := δ) (x := 0) (L := δ*M) hρ₁ (by positivity)
      (fun p hp => by
        have : (p:ℝ) ≤ M := by exact_mod_cast hP p (h1 p hp)
        exact ⟨by positivity, by rw [zero_add]; gcongr⟩) h2
    have h4 : 1 ≤ δ*M/ρ₁ := by rw [le_div_iff₀ hρ₁]; linarith
    calc A.card * τ ≤ (δ*M/ρ₁ + δ*M/ρ₁) * τ := by gcongr; linarith
      _ = _ := by ring
  let R := P.filter fun p => ∃ j, Next P p j ∧ ρ₁ ≤ δ * ((j:ℝ) - p)
  let L := P.filter fun p => ∃ i, Next P i p ∧ ρ₁ ≤ δ * ((p:ℝ) - i)
  have hR := hA R (fun p hp => (Finset.mem_filter.1 hp).1) fun p hp q hq hpq => by
    obtain ⟨-, j, h1, h2⟩ := Finset.mem_filter.1 hp
    exact spaced_right hδ (Finset.mem_filter.1 hq).1 h1 h2 hpq
  have hL := hA L (fun p hp => (Finset.mem_filter.1 hp).1) fun p hp q hq hpq => by
    obtain ⟨-, i, h1, h2⟩ := Finset.mem_filter.1 hq
    exact spaced_left hδ (Finset.mem_filter.1 hp).1 h1 h2 hpq
  -- the five parts
  let Q₁ : ℕ → ℕ → ℕ → Prop := fun i p j => Y < δ * ((j:ℝ) - i) ∨
        Y * √δ < |MeshExcess.slope g i p| ∨ Y * √δ < |MeshExcess.slope g p j|
  let Q₂ : ℕ → ℕ → ℕ → Prop := fun i p j => δ * ((p:ℝ) - i) < ρ₁ ∧ δ * ((j:ℝ) - p) < ρ₁
  let Q₃ : ℕ → ℕ → ℕ → Prop := fun i p j => ρ₁ ≤ δ * ((j:ℝ) - p) ∧
    |MeshExcess.slope g p j - MeshExcess.slope g i p| < τ * √δ
  let Q₄ : ℕ → ℕ → ℕ → Prop := fun i p j => ρ₁ ≤ δ * ((p:ℝ) - i) ∧
    |MeshExcess.slope g p j - MeshExcess.slope g i p| < τ * √δ
  let Q₅ : ℕ → ℕ → ℕ → Prop := LeftCase δ ρ₀ ρ₁ τ Y g P
  let Q₆ : ℕ → ℕ → ℕ → Prop := RightCase δ ρ₀ ρ₁ τ Y g P
  have h3 : kinkSum δ g P Q₃ ≤ R.card * τ := kinkSum_card hτ.le fun i p j h1 h2 h => by
    refine ⟨Finset.mem_filter.2 ⟨h1.2.1, j, h2, h.1⟩, ?_⟩
    rw [div_le_iff₀ hr]; exact h.2.le
  have h4 : kinkSum δ g P Q₄ ≤ L.card * τ := kinkSum_card hτ.le fun i p j h1 h2 h => by
    refine ⟨Finset.mem_filter.2 ⟨h1.2.1, i, h1, h.1⟩, ?_⟩
    rw [div_le_iff₀ hr]; exact h.2.le
  have hsm (x y : ℝ) (h1 : |x| ≤ Y*√δ) (h2 : |y| ≤ Y*√δ) : |y - x| / √δ ≤ 2*Y := by
    rw [div_le_iff₀ hr]
    calc |y - x| ≤ |y| + |x| := abs_sub _ _
      _ ≤ _ := by linarith
  have h5 : kinkSum δ g P Q₅ ≤ (leftKnots δ ρ₀ ρ₁ τ Y g P).card * (2*Y) :=
    kinkSum_card (by positivity) fun i p j h1 _ h =>
      ⟨Finset.mem_filter.2 ⟨h1.2.1, i, j, h⟩, hsm _ _ h.2.2.2.2.2.1 h.2.2.2.2.2.2.1⟩
  have h6 : kinkSum δ g P Q₆ ≤ (rightKnots δ ρ₀ ρ₁ τ Y g P).card * (2*Y) :=
    kinkSum_card (by positivity) fun i p j h1 _ h =>
      ⟨Finset.mem_filter.2 ⟨h1.2.1, i, j, h⟩, hsm _ _ h.2.2.2.2.2.1 h.2.2.2.2.2.2.1⟩
  have k1 : shortKink δ ρ₀ g P ≤ kinkSum δ g P Q₁ + kinkSum δ g P fun i p j =>
      Q₂ i p j ∨ Q₃ i p j ∨ Q₄ i p j ∨ Q₅ i p j ∨ Q₆ i p j := by
    refine kinkSum_or fun i p j hi hj h => or_iff_not_imp_left.2 fun hs => ?_
    simp only [Q₁, not_or, not_lt] at hs
    obtain ⟨s1, s2, s3⟩ := hs
    rcases lt_or_ge (δ * ((p:ℝ) - i)) ρ₁ with a1 | a1
    · rcases lt_or_ge (δ * ((j:ℝ) - p)) ρ₁ with a2 | a2
      · exact .inl ⟨a1, a2⟩
      rcases lt_or_ge |MeshExcess.slope g p j - MeshExcess.slope g i p| (τ*√δ) with a3 | a3
      · exact .inr (.inl ⟨a2, a3⟩)
      · exact .inr (.inr (.inr (.inl ⟨hi, hj, h.resolve_right (by linarith), a2, s1, s2, s3, a3⟩)))
    · rcases lt_or_ge |MeshExcess.slope g p j - MeshExcess.slope g i p| (τ*√δ) with a3 | a3
      · exact .inr (.inr (.inl ⟨a1, a3⟩))
      · exact .inr (.inr (.inr (.inr ⟨hi, hj, h.resolve_left (by linarith), a1, s1, s2, s3, a3⟩)))
  have k2 : kinkSum δ g P (fun i p j => Q₂ i p j ∨ Q₃ i p j ∨ Q₄ i p j ∨ Q₅ i p j ∨ Q₆ i p j) ≤ _ :=
    kinkSum_or fun _ _ _ _ _ h => h
  have k3 : kinkSum δ g P (fun i p j => Q₃ i p j ∨ Q₄ i p j ∨ Q₅ i p j ∨ Q₆ i p j) ≤ _ :=
    kinkSum_or fun _ _ _ _ _ h => h
  have k4 : kinkSum δ g P (fun i p j => Q₄ i p j ∨ Q₅ i p j ∨ Q₆ i p j) ≤ _ :=
    kinkSum_or fun _ _ _ _ _ h => h
  have k5 : kinkSum δ g P (fun i p j => Q₅ i p j ∨ Q₆ i p j) ≤ _ :=
    kinkSum_or fun _ _ _ _ _ h => h
  have k6 : 4*τ/ρ₁*(δ*M) = 2*τ/ρ₁*(δ*M) + 2*τ/ρ₁*(δ*M) := by ring
  change _ ≤ kinkSum δ g P Q₁ + kinkSum δ g P Q₂ + _ + _
  rw [k6]
  linarith

/-! ### The run behind the short bin -/

open scoped Classical in
/-- **The cases (iv) to (vi), left.** The points of A have a short bin on the left and a long one on
the right. The run on the left of such a point begins at 0 and is short (at most one point), or it
is an isolated cluster of size at most d, or it is longer than d. -/
theorem left_split {M : ℕ} {A : Finset ℕ} (hA : ∀ p ∈ A, ∃ i j, Next (pts c M) i p ∧
      Next (pts c M) p j ∧ δ * ((p:ℝ) - i) < ρ ∧ ρ ≤ δ * ((j:ℝ) - p)) :
    ∃ B D : Finset ℕ, B ⊆ A ∧ D ⊆ A ∧ A.card ≤ B.card + pairCount δ ρ d (pts c M) + D.card ∧
      B.card ≤ 1 ∧ (∀ p ∈ B, δ * p ≤ d) ∧ ∀ p ∈ D, ∃ a ∈ pts c M, d ≤ δ * ((p:ℝ) - a) ∧
        ∀ x y, Next (pts c M) x y → a ≤ x → y ≤ p → δ * ((y:ℝ) - x) < ρ := by
  set P := pts c M with hP
  let Run (a p : ℕ) : Prop := ∀ x y, Next P x y → a ≤ x → y ≤ p → δ * ((y:ℝ) - x) < ρ
  let B : Finset ℕ := A.filter fun p : ℕ => Run 0 p ∧ δ * (p:ℝ) ≤ d
  let C : Finset ℕ := A.filter fun p : ℕ => ∃ a, a < p ∧ Isolated δ ρ d P a p
  let D : Finset ℕ := A.filter fun p : ℕ => ∃ a ∈ P, d ≤ δ * ((p:ℝ) - a) ∧ Run a p
  refine ⟨B, D, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_,
    fun p hp => (Finset.mem_filter.1 hp).2.2, fun p hp => (Finset.mem_filter.1 hp).2⟩
  · have hC : C.card ≤ pairCount δ ρ d P := by
      have h0 : ∀ p ∈ C, ∃ a, a < p ∧ Isolated δ ρ d P a p := fun p hp => (Finset.mem_filter.1 hp).2
      choose! f hf using h0
      refine Finset.card_le_card_of_injOn (fun p => (f p, p)) (fun p hp => ?_)
        fun p _ q _ h => (Prod.mk.inj h).2
      obtain ⟨h1, h2⟩ := hf p hp
      obtain ⟨i, j, h3, h4, -⟩ := h2.2.2.2
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h3.2.1, h4.1⟩, h1, h2⟩
    have h1 : A ⊆ B ∪ C ∪ D := fun p hp => by
      obtain ⟨i, j, h1, h2, h3, h4⟩ := hA p hp
      obtain ⟨a, ha, hap, h5, h6⟩ := run_left δ ρ c h1.2.1
      rw [Finset.mem_union, Finset.mem_union]
      by_cases h7 : d ≤ δ * ((p:ℝ) - a)
      · exact .inr (Finset.mem_filter.2 ⟨hp, a, ha, h7, h5⟩)
      rw [not_le] at h7
      refine .inl ?_
      rcases h6 with rfl | ⟨i', h6, h8⟩
      · exact .inl (Finset.mem_filter.2 ⟨hp, h5, by simpa using h7.le⟩)
      · refine .inr (Finset.mem_filter.2 ⟨hp, a, hap.lt_of_ne ?_, hap, h7.le, h5, i', j, h6, h2,
          h8, h4⟩)
        rintro rfl
        rw [h6.left_eq h1] at h8
        exact absurd h8 (not_le.2 h3)
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_union_le (B ∪ C) D
    have h4 := Finset.card_union_le B C
    omega
  · refine Finset.card_le_one.2 fun p hp q hq => ?_
    have key {p q : ℕ} (hp : p ∈ B) (hq : q ∈ B) : q ≤ p := by
      obtain ⟨hp1, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq1, hq2, -⟩ := Finset.mem_filter.1 hq
      obtain ⟨i, j, h1, h2, h3, h4⟩ := hA p hp1
      obtain ⟨i', j', h1', -⟩ := hA q hq1
      by_contra! h
      have h5 : j ≤ q := (h2.2.2.2 q h1'.2.1).resolve_left (by omega)
      exact absurd (hq2 p j h2 (Nat.zero_le _) h5) (not_lt.2 h4)
    exact le_antisymm (key hq hp) (key hp hq)

open scoped Classical in
/-- The cases (iv) to (vi), right. -/
theorem right_split {M : ℕ} {A : Finset ℕ} (hA : ∀ p ∈ A, ∃ i j, Next (pts c M) i p ∧
      Next (pts c M) p j ∧ δ * ((j:ℝ) - p) < ρ ∧ ρ ≤ δ * ((p:ℝ) - i)) :
    ∃ B D : Finset ℕ, B ⊆ A ∧ D ⊆ A ∧ A.card ≤ B.card + pairCount δ ρ d (pts c M) + D.card ∧
      B.card ≤ 1 ∧ (∀ p ∈ B, δ * ((M:ℝ) - p) ≤ d) ∧ ∀ p ∈ D, ∃ a ∈ pts c M,
        d ≤ δ * ((a:ℝ) - p) ∧
        ∀ x y, Next (pts c M) x y → p ≤ x → y ≤ a → δ * ((y:ℝ) - x) < ρ := by
  have hle (k : ℕ) (hk : k ∈ pts c M) : k ≤ M := pts_le hk
  set P := pts c M with hP
  let Run (p a : ℕ) : Prop := ∀ x y, Next P x y → p ≤ x → y ≤ a → δ * ((y:ℝ) - x) < ρ
  let B : Finset ℕ := A.filter fun p : ℕ => Run p M ∧ δ * ((M:ℝ) - p) ≤ d
  let C : Finset ℕ := A.filter fun p : ℕ => ∃ a, p < a ∧ Isolated δ ρ d P p a
  let D : Finset ℕ := A.filter fun p : ℕ => ∃ a ∈ P, d ≤ δ * ((a:ℝ) - p) ∧ Run p a
  refine ⟨B, D, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_,
    fun p hp => (Finset.mem_filter.1 hp).2.2, fun p hp => (Finset.mem_filter.1 hp).2⟩
  · have hC : C.card ≤ pairCount δ ρ d P := by
      have h0 : ∀ p ∈ C, ∃ a, p < a ∧ Isolated δ ρ d P p a := fun p hp => (Finset.mem_filter.1 hp).2
      choose! f hf using h0
      refine Finset.card_le_card_of_injOn (fun p => (p, f p)) (fun p hp => ?_)
        fun p _ q _ h => (Prod.mk.inj h).1
      obtain ⟨h1, h2⟩ := hf p hp
      obtain ⟨i, j, h3, h4, -⟩ := h2.2.2.2
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h3.2.1, h4.1⟩, h1, h2⟩
    have h1 : A ⊆ B ∪ C ∪ D := fun p hp => by
      obtain ⟨i, j, h1, h2, h3, h4⟩ := hA p hp
      obtain ⟨a, ha, hap, h5, h6⟩ := run_right δ ρ c h1.2.1
      rw [Finset.mem_union, Finset.mem_union]
      by_cases h7 : d ≤ δ * ((a:ℝ) - p)
      · exact .inr (Finset.mem_filter.2 ⟨hp, a, ha, h7, h5⟩)
      rw [not_le] at h7
      refine .inl ?_
      rcases h6 with rfl | ⟨j', h6, h8⟩
      · exact .inl (Finset.mem_filter.2 ⟨hp, h5, h7.le⟩)
      · refine .inr (Finset.mem_filter.2 ⟨hp, a, hap.lt_of_ne ?_, hap, h7.le, h5, i, j', h1, h6,
          h4, h8⟩)
        rintro rfl
        rw [h6.right_eq h2] at h8
        exact absurd h8 (not_le.2 h3)
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_union_le (B ∪ C) D
    have h4 := Finset.card_union_le B C
    omega
  · refine Finset.card_le_one.2 fun p hp q hq => ?_
    have key {p q : ℕ} (hp : p ∈ B) (hq : q ∈ B) : q ≤ p := by
      obtain ⟨hp1, hp2, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨hq1, -⟩ := Finset.mem_filter.1 hq
      obtain ⟨i, j, h1, -⟩ := hA p hp1
      obtain ⟨i', j', h1', -, -, h4⟩ := hA q hq1
      by_contra! h
      have h5 : p ≤ i' := (h1'.2.2.2 p h1.2.1).resolve_right (by omega)
      exact absurd (hp2 i' q h1' h5 (hle q h1'.2.1)) (not_lt.2 h4)
    exact le_antisymm (key hq hp) (key hp hq)

end OracleCount.PhiFinite
