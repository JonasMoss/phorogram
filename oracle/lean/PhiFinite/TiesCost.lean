module

public import PhiFinite.FirmPath
public import PhiFinite.PinExcess
public import PhiFinite.MatchBound
import Mathlib.Tactic

/-! # The cost F_* as a sum over cells

Stage 9, part D, 9.8 in `oracle/notes/phi-law-finite.md`. The cost of a chain with penalty and tax
is a sum over the cells of the mesh (`chain_tot`). So the pins of section 8 can be used for it:
penalty and tax of the new bins are small (`pin_full`, `pin_blocks`). -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

variable {δ e γ : ℝ} {g : ℕ → ℝ} {π π' : Finset ℕ} {G Λ i j m p q x M : ℕ}

/-- Penalty and tax of a bin, spread over its cells. -/
def penF (δ e : ℝ) (g : ℕ → ℝ) (i j _x : ℕ) : ℝ :=
  (e / ((j:ℝ) - i) + √e * (δ * √δ) * ((j:ℝ) - i) * (flagF g i + flagF g j)) / ((j:ℝ) - i)

/-- The cost of a cell with penalty and tax. -/
def fullF (δ e : ℝ) (g : ℕ → ℝ) (i j x : ℕ) : ℝ := cst δ (path δ g) i j x + penF δ e g i j x

theorem penF_nonneg (hδ : 0 < δ) (he : 0 < e) (g : ℕ → ℝ) (h : i < j) (x : ℕ) :
    0 ≤ penF δ e g i j x := by
  have h1 := len_pos h
  have h3 := flagF_nonneg g i
  have h4 := flagF_nonneg g j
  unfold penF; positivity

/-- A bin of length at least γ/2. -/
theorem penF_le (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hγ : 0 < γ) (g : ℕ → ℝ) (h : i < j)
    (hL : γ/2 ≤ δ * ((j:ℝ) - i)) (x : ℕ) :
    penF δ e g i j x ≤ 4*δ^2/γ^2 + 2*(δ*√δ) := by
  have h1 := len_pos h
  have h3 := flagF_le_one g i
  have h4 := flagF_le_one g j
  have h3' := flagF_nonneg g i
  have h4' := flagF_nonneg g j
  have h5 : √e ≤ 1 := Real.sqrt_le_one.2 he1
  have h6 : penF δ e g i j x = e / ((j:ℝ) - i)^2 + √e * (δ * √δ) * (flagF g i + flagF g j) := by
    unfold penF; field_simp
  rw [h6]
  refine add_le_add ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : γ^2 ≤ (2*(δ * ((j:ℝ) - i)))^2 := by gcongr; linarith
    calc e*γ^2 ≤ 1*(2*(δ * ((j:ℝ) - i)))^2 := by gcongr
      _ = _ := by ring
  · calc √e * (δ * √δ) * (flagF g i + flagF g j) ≤ 1 * (δ * √δ) * 2 := by
          gcongr; linarith
      _ = _ := by ring

theorem stepOf_pen (h : i < j) : stepOf (penF δ e g) i j =
    e / ((j:ℝ) - i) + √e * (δ * √δ) * ((j:ℝ) - i) * (flagF g i + flagF g j) := by
  have h1 := len_pos h
  have h2 : ((j - i : ℕ):ℝ) = (j:ℝ) - i := Nat.cast_sub h.le
  simp only [stepOf, penF, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, h2]
  field_simp

theorem stepOf_full (hδ : 0 < δ) (h : i < j) : stepOf (fullF δ e g) i j = finCost δ e 0 g i j := by
  have h1 : stepOf (fullF δ e g) i j = stepOf (cst δ (path δ g)) i j + stepOf (penF δ e g) i j :=
    Finset.sum_add_distrib
  rw [h1, stepOf_pen h, ← modelCost_eq hδ g h, ← base_model hδ g h.le, finCost]
  simp only [Pi.zero_apply]
  ring

theorem tot_full (δ e : ℝ) (g : ℕ → ℝ) (π : Finset ℕ) (p q : ℕ) :
    tot (fullF δ e g) π p q = tot (cst δ (path δ g)) π p q + tot (penF δ e g) π p q :=
  Finset.sum_add_distrib

theorem tot_pen_nonneg (hδ : 0 < δ) (he : 0 < e) (hq : q ∈ π) : 0 ≤ tot (penF δ e g) π p q := by
  refine Finset.sum_nonneg fun x hx => penF_nonneg hδ he g ?_ x
  exact (lo_le π x).trans_lt (lt_hi hq (Finset.mem_Ico.1 hx).2)

theorem cst_le_full (hδ : 0 < δ) (he : 0 < e) (hq : q ∈ π) :
    tot (cst δ (path δ g)) π p q ≤ tot (fullF δ e g) π p q := by
  rw [tot_full]
  linarith [tot_pen_nonneg (p := p) (g := g) hδ he hq]

/-- The sum over the bins is a sum over the cells. -/
theorem nextSum_tot (F : ℕ → ℕ → ℕ → ℝ) : ∀ Q : Finset ℕ, 0 ∈ Q → ∀ M ∈ Q, (∀ k ∈ Q, k ≤ M) →
    nextSum (stepOf F) Q = tot F Q 0 M := by
  classical
  intro Q
  induction Q using Finset.induction_on_max with
  | empty => intro h; simp at h
  | insert n Q hn ih =>
    intro h0 M hM hQ
    have en : M = n := by
      have h1 := hQ n (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.1 hM with h2 | h2
      · exact h2
      · have := hn M h2; omega
    subst en
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · have : M = 0 := by
        have h1 := Finset.mem_insert.1 h0
        simp only [Finset.notMem_empty, or_false] at h1
        exact h1.symm
      subst this
      rw [show insert 0 (∅ : Finset ℕ) = {0} from rfl, nextSum_single, tot_self]
    · obtain ⟨m, hm, hmax⟩ := Q.exists_max_image id hne
      have hmM := hn m hm
      have h0' : 0 ∈ Q := (Finset.mem_insert.1 h0).resolve_left (by omega)
      have h1 : tot F Q 0 m = tot F (insert M Q) 0 m := by
        refine tot_congr h0' hm (fun k _ hk => ?_) (Nat.zero_le m)
        rw [Finset.mem_insert]
        exact ⟨.inr, fun h => h.resolve_left (by omega)⟩
      have h2 : tot F (insert M Q) m M = stepOf F m M := by
        refine tot_bin (Finset.mem_insert_of_mem hm) (Finset.mem_insert_self _ _) fun k hk h => ?_
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact le_rfl
        · have : k ≤ m := hmax k hk
          omega
      rw [nextSum_insert _ hm hmax hmM, ih h0' m hm hmax,
        tot_add F (insert M Q) (Nat.zero_le m) hmM.le, h1, h2]

theorem chain_tot (hδ : 0 < δ) (h : Part π M) :
    chainCost δ e g π = tot (fullF δ e g) π 0 M := by
  rw [chainCost_eq, ← nextSum_tot _ π h.1 M h.2.1 h.2.2]
  exact nextSum_congr fun i j h => (stepOf_full hδ h.2.2.1).symm

/-! ### The pins -/

/-- A cell away from the pins keeps its bin. -/
theorem far_bin (hπ : Part π m) {C : Finset ℕ} (hG0 : 0 < G) (hC : ∀ c ∈ C, c + G ≤ m)
    (h : ∀ k, (∀ c ∈ C, k ≤ lo π (c-G) ∨ hi π (c+G-1) ≤ k) → (k ∈ π' ↔ k ∈ π)) (hx : x < m)
    (hout : ∀ c ∈ C, x < lo π (c-G) ∨ hi π (c+G-1) ≤ x) :
    lo π' x = lo π x ∧ hi π' x = hi π x := by
  have l1 := lo_mem hπ.1 (Nat.zero_le x)
  have l2 := lo_le π x
  have r1 := hi_mem hπ.2.1 hx
  have r2 := lt_hi hπ.2.1 hx
  have zl (c : ℕ) : lo π (c-G) ∈ π := lo_mem hπ.1 (Nat.zero_le _)
  have zr {c : ℕ} (hc : c ∈ C) : hi π (c+G-1) ∈ π :=
    hi_mem hπ.2.1 (by have := hC c hc; omega)
  have hl : lo π x ∈ π' := (h _ fun c hc => (hout c hc).imp (fun h => by omega)
    fun h => le_lo (zr hc) h).2 l1
  have hr : hi π x ∈ π' := (h _ fun c hc => (hout c hc).imp (fun h => hi_le (zl c) h)
    fun h => by omega).2 r1
  have hn : ∀ k ∈ π', lo π x < k → hi π x ≤ k := fun k hk h1 => by
    by_contra h2
    refine no_knot ((h k fun c hc => ?_).1 hk) h1 (not_le.1 h2)
    rcases hout c hc with h3 | h3
    · have := hi_le (zl c) h3; omega
    · have := le_lo (zr hc) h3; omega
  exact ⟨lo_eq hl l2 r2 hn, hi_eq hr l2 r2 hn⟩

/-- All pins at once, for the cost with penalty and tax. -/
theorem pin_full (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (he : 0 < e) (he1 : e ≤ 1) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1/64) (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hGΛ : G ≤ Λ)
    (hκ : 2*Λ*(4*δ^2/γ^2 + 2*(δ*√δ)) ≤ γ/2) (hπ : Part π m) {C : Finset ℕ}
    (hC : Pinned δ γ G Λ (path δ g) π m C) :
    ∃ π' : Finset ℕ, Part π' m ∧ C ⊆ π' ∧ (∀ k ∈ π', k ∈ π ∨ Even k) ∧
      (∀ k, (∀ c ∈ C, k ≤ lo π (c-G) ∨ hi π (c+G-1) ≤ k) → (k ∈ π' ↔ k ∈ π)) ∧
      tot (fullF δ e g) π' 0 m ≤ tot (fullF δ e g) π 0 m + 13/2*γ*C.card := by
  classical
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hG; linarith
  obtain ⟨π', p1, p2, p3, p4, p5, p6⟩ := pin_all hδ hδ1 hγ hγ1 hG hG1 hGΛ hπ hC
  refine ⟨π', p1, p2, p3, p4, ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 4*δ^2/γ^2 + 2*(δ*√δ) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  let Z := C.biUnion fun c => Finset.Ico (lo π (c-G)) (hi π (c+G-1))
  have hZ : Z.card ≤ C.card * (2*Λ) := Finset.card_biUnion_le_card_mul _ _ _ fun c hc => by
    obtain ⟨-, -, -, -, b5, b6, -⟩ := hC c hc
    rw [Nat.card_Ico]; omega
  have hZ' : (Z.card : ℝ) ≤ C.card * (2*Λ) := by exact_mod_cast hZ
  have one : ∀ x ∈ Finset.Ico 0 m, penF δ e g (lo π' x) (hi π' x) x ≤
      penF δ e g (lo π x) (hi π x) x + if x ∈ Z then β else 0 := fun x hx => by
    have hxm := (Finset.mem_Ico.1 hx).2
    have hlt := (lo_le π x).trans_lt (lt_hi hπ.2.1 hxm)
    have hlt' := (lo_le π' x).trans_lt (lt_hi p1.2.1 hxm)
    have h0 := penF_nonneg hδ he g hlt x
    by_cases hz : x ∈ Z
    · rw [ite_eq_left hz]
      have hN : Next π' (lo π' x) (hi π' x) := ⟨lo_mem p1.1 (Nat.zero_le x), hi_mem p1.2.1 hxm,
        hlt', fun k hk => by
          by_contra h
          push Not at h
          exact no_knot hk h.1 h.2⟩
      rcases p5 _ _ hN with ⟨h1, h2, -, h4⟩ | h1
      · have h5 : ∀ k ∈ π, lo π' x < k → hi π' x ≤ k := fun k hk h =>
          (h4 k hk).resolve_left (not_le.2 h)
        rw [lo_eq h1 (lo_le π' x) (lt_hi p1.2.1 hxm) h5, hi_eq h2 (lo_le π' x)
          (lt_hi p1.2.1 hxm) h5]
        linarith
      · have := penF_le hδ he he1 hγ g hlt' h1 x
        linarith
    · rw [ite_eq_right hz, add_zero]
      obtain ⟨h1, h2⟩ := far_bin hπ hG0
        (fun c hc => by obtain ⟨-, -, b3, -⟩ := hC c hc; omega) p4 hxm fun c hc => by
          by_contra h
          push Not at h
          exact hz (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_Ico.2 h⟩)
      rw [h1, h2]
  have h1 : tot (penF δ e g) π' 0 m ≤ tot (penF δ e g) π 0 m + Z.card * β := by
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)) hβ0
    exact (Finset.mem_filter.1 hx).2
  have h2 : Z.card * β ≤ C.card * (γ/2) := by
    calc Z.card * β ≤ C.card * (2*Λ) * β := by gcongr
      _ = C.card * (2*Λ*β) := by ring
      _ ≤ _ := by rw [hβ]; gcongr
  rw [tot_full, tot_full]
  linarith

/-- **The pins of blocks.** The slopes in the blocks stay, and the new points are even. -/
theorem pin_blocks (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (he : 0 < e) (he1 : e ≤ 1) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1/64) (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hGΛ : G ≤ Λ)
    (hκ : 2*Λ*(4*δ^2/γ^2 + 2*(δ*√δ)) ≤ γ/2) (hπ : Part π m)
    (I : Finset ℕ) (P Q : ℕ → ℕ) (hPQ : ∀ i ∈ I, P i + 2*Λ ≤ Q i)
    (hQP : ∀ i ∈ I, ∀ j ∈ I, i < j → Q i + 2*Λ ≤ P j)
    (hC : Pinned δ γ G Λ (path δ g) π m (I.image P ∪ I.image Q)) :
    ∃ π₁ : Finset ℕ, Part π₁ m ∧ (∀ k ∈ π₁, k ∈ π ∨ Even k) ∧ (∀ i ∈ I, P i ∈ π₁ ∧ Q i ∈ π₁) ∧
      (∀ i ∈ I, ∀ y H, P i + Λ ≤ y → y + H + Λ ≤ Q i →
        cellSlope δ (path δ g) π y H = cellSlope δ (path δ g) π₁ y H) ∧
      tot (fullF δ e g) π₁ 0 m ≤ tot (fullF δ e g) π 0 m + 13*γ*I.card := by
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hG; linarith
  obtain ⟨π₁, p1, p2, p3, p4, p6⟩ := pin_full hδ hδ1 he he1 hγ hγ1 hG hG1 hGΛ hκ hπ hC
  have mP : ∀ i ∈ I, P i ∈ I.image P ∪ I.image Q := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem P hi)
  have mQ : ∀ i ∈ I, Q i ∈ I.image P ∪ I.image Q := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem Q hi)
  refine ⟨π₁, p1, p3, fun i hi => ⟨p2 (mP i hi), p2 (mQ i hi)⟩, fun i hi y H h1 h2 => ?_, ?_⟩
  · obtain ⟨-, a2, a3, -, a5, a6, -⟩ := hC _ (mP i hi)
    obtain ⟨-, b2, b3, -, b5, b6, -⟩ := hC _ (mQ i hi)
    refine cellSlope_congr (u := SharpCount.Mesh.hi π (P i + G - 1)) (v := lo π (Q i - G))
      (hi_mem hπ.2.1 (show P i + G - 1 < m by omega)) (lo_mem hπ.1 (Nat.zero_le _))
      (fun k k1 k2 => ?_) (by omega) (by omega)
    refine (p4 k fun c hc => ?_).symm
    obtain ⟨-, c2, c3, -⟩ := hC c hc
    have key : c ≤ P i ∨ Q i ≤ c := by
      have := hPQ i hi
      rcases Finset.mem_union.1 hc with hc | hc <;>
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc <;> have := hPQ j hj <;>
        rcases lt_trichotomy i j with h | h | h
      · have := hQP i hi j hj h; omega
      · subst h; omega
      · have := hQP j hj i hi h; omega
      · have := hQP i hi j hj h; omega
      · subst h; omega
      · have := hQP j hj i hi h; omega
    rcases key with h | h
    · exact .inr ((hi_mono hπ.2.1 (by omega) (by omega)).trans k1)
    · exact .inl (k2.trans (lo_mono hπ.1 (by omega)))
  · have hc : ((I.image P ∪ I.image Q).card : ℝ) ≤ 2*I.card := by
      have h1 := Finset.card_union_le (I.image P) (I.image Q)
      have h2 : (I.image P).card ≤ I.card := Finset.card_image_le
      have h3 : (I.image Q).card ≤ I.card := Finset.card_image_le
      exact_mod_cast (show _ ≤ 2*I.card by omega)
    have h3 : 13/2*γ*((I.image P ∪ I.image Q).card : ℝ) ≤ 13/2*γ*(2*I.card) := by gcongr
    linarith

/-! ### Blocks of one chain -/

/-- `excess_sum` for the cost with penalty and tax, relative to the least cost without them. -/
theorem excess_full {F F' : ℕ → ℕ → ℕ → ℝ} (hπ : Part π m)
    (hF : ∀ p ∈ π, ∀ q ∈ π, p ≤ q → best F p q ≤ tot F' π p q) (I : Finset ℕ) (P Q : ℕ → ℕ)
    (h1 : ∀ i ∈ I, P i ∈ π ∧ Q i ∈ π ∧ P i ≤ Q i) (h2 : ∀ i ∈ I, ∀ j ∈ I, i < j → Q i ≤ P j) :
    ∑ i ∈ I, (tot F' π (P i) (Q i) - best F (P i) (Q i)) ≤ tot F' π 0 m - best F 0 m := by
  suffices h : ∀ r ∈ π, (∀ i ∈ I, Q i ≤ r) →
      ∑ i ∈ I, (tot F' π (P i) (Q i) - best F (P i) (Q i)) ≤ tot F' π 0 r - best F 0 r from
    h m hπ.2.1 fun i hi => hπ.2.2 _ (h1 i hi).2.1
  induction I using Finset.induction_on_max with
  | empty =>
    intro r hr _
    have := hF 0 hπ.1 r hr (Nat.zero_le r)
    simpa using this
  | insert a I hlt ih =>
    intro r hr hQ
    have ha := Finset.mem_insert_self a I
    obtain ⟨a1, a2, a3⟩ := h1 a ha
    have a4 := hQ a ha
    have b := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => h2 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (P a) a1 fun i hi => h2 i (Finset.mem_insert_of_mem hi) a ha (hlt i hi)
    rw [Finset.sum_insert fun h => (hlt a h).false]
    have c1 := tot_add F' π (Nat.zero_le (P a)) (a3.trans a4)
    have c2 := tot_add F' π a3 a4
    have d1 := best_add F (Nat.zero_le (P a)) (a3.trans a4)
    have d2 := best_add F a3 a4
    have e := hF _ a2 r hr a4
    linarith

/-- Replace a chain between two common knots by another chain. -/
theorem swap_cost (F : ℕ → ℕ → ℕ → ℝ) (h : Part π m) (h' : Part π' m) (hp : p ∈ π) (hq : q ∈ π)
    (hp' : p ∈ π') (hq' : q ∈ π') (hpq : p ≤ q) : ∃ ρ : Finset ℕ, Part ρ m ∧
      (∀ k ∈ ρ, k ∈ π ∨ k ∈ π') ∧
      tot F ρ 0 m = tot F π 0 m - tot F π p q + tot F π' p q := by
  classical
  have hqm := h.2.2 q hq
  let ρ := π.filter (fun k => k ≤ p ∨ q ≤ k) ∪ π'.filter fun k => p ≤ k ∧ k ≤ q
  have mem (k : ℕ) : k ∈ ρ ↔ (k ∈ π ∧ (k ≤ p ∨ q ≤ k)) ∨ (k ∈ π' ∧ p ≤ k ∧ k ≤ q) := by
    simp only [ρ, Finset.mem_union, Finset.mem_filter]
  have out (k : ℕ) (hk : k ≤ p ∨ q ≤ k) : k ∈ ρ ↔ k ∈ π := by
    rw [mem]
    constructor
    · rintro (h1 | ⟨h1, h2, h3⟩)
      · exact h1.1
      · rcases hk with h4 | h4
        · rwa [show k = p by omega]
        · rwa [show k = q by omega]
    · exact fun h1 => .inl ⟨h1, hk⟩
  have ins (k : ℕ) (h1 : p ≤ k) (h2 : k ≤ q) : k ∈ ρ ↔ k ∈ π' := by
    rw [mem]
    constructor
    · rintro (⟨h3, h4⟩ | h3)
      · rcases h4 with h4 | h4
        · rwa [show k = p by omega]
        · rwa [show k = q by omega]
      · exact h3.1
    · exact fun h3 => .inr ⟨h3, h1, h2⟩
  have r0 := (out 0 (.inl (Nat.zero_le p))).2 h.1
  have rp := (out p (.inl le_rfl)).2 hp
  have rq := (out q (.inr le_rfl)).2 hq
  have rm := (out m (.inr hqm)).2 h.2.1
  refine ⟨ρ, ⟨r0, rm, fun k hk => ?_⟩, fun k hk => ?_, ?_⟩
  · rcases (mem k).1 hk with h1 | h1
    · exact h.2.2 k h1.1
    · exact h'.2.2 k h1.1
  · exact ((mem k).1 hk).imp (·.1) (·.1)
  · have e1 := tot_congr (G := F) r0 rp (fun k _ hk => out k (.inl hk)) (Nat.zero_le p)
    have e2 := tot_congr (G := F) rp rq ins hpq
    have e3 := tot_congr (G := F) rq rm (fun k hk _ => out k (.inr hk)) hqm
    have a1 := tot_add F ρ (Nat.zero_le p) (hpq.trans hqm)
    have a2 := tot_add F ρ hpq hqm
    have b1 := tot_add F π (Nat.zero_le p) (hpq.trans hqm)
    have b2 := tot_add F π hpq hqm
    linarith

/-! ### Long bins -/

/-- If every long bin near the cell x has a point that saves much, then no nearly optimal chain has
a long bin there. This holds for all these chains at once. -/
theorem long_none {S : Set ℕ} {r n : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/64) (he : 0 < e) (he1 : e ≤ 1)
    (hr : 4 ≤ r) (hS : ∀ k ∈ S, Odd k)
    (H : ∀ i j : ℕ, i < j → j ≤ M → r ≤ δ * ((j:ℝ) - i) → δ * i ≤ n + 1 → n ≤ δ * j →
      ∃ q, Even q ∧ i < q ∧ q < j ∧ 1 + δ * ((j:ℝ) - i) < saving δ (path δ g) i q j)
    (hπ : Part π M) (hπS : ∀ k ∈ π, k ∉ S) (hc : chainCost δ e g π ≤ cost δ e S M g + 1)
    (hx : x < M) (h1 : n ≤ δ*x) (h2 : δ*x ≤ n+1) : wid δ (lo π x) (hi π x) < r := by
  classical
  by_contra hw
  rw [not_lt] at hw
  have i1 := lo_mem hπ.1 (Nat.zero_le x)
  have i2 := lo_le π x
  have j1 := hi_mem hπ.2.1 hx
  have j2 := lt_hi hπ.2.1 hx
  have hno : ∀ k ∈ π, lo π x < k → hi π x ≤ k := fun k hk h3 => by
    by_contra h4
    exact no_knot hk h3 (not_le.1 h4)
  generalize lo π x = i at *
  generalize hi π x = j at *
  have hij : i < j := by omega
  have hjM := hπ.2.2 j j1
  have hw' : wid δ i j = δ * ((j:ℝ) - i) := mul_comm _ _
  rw [hw'] at hw
  obtain ⟨q, q1, q2, q3, q4⟩ := H i j hij hjM hw
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 i2) hδ.le).trans h2)
    (h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 j2.le) hδ.le))
  -- insert q
  have hR : Part (insert q π) M := ⟨Finset.mem_insert_of_mem hπ.1, Finset.mem_insert_of_mem hπ.2.1,
    fun k hk => by
      rcases Finset.mem_insert.1 hk with rfl | hk
      · omega
      · exact hπ.2.2 k hk⟩
  have hRS : ∀ k ∈ insert q π, k ∉ S := fun k hk => by
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact fun h => Nat.not_even_iff_odd.2 (hS k h) q1
    · exact hπS k hk
  have hV := cost_le_chain (δ := δ) (e := e) g hR hRS
  rw [chain_tot hδ hR] at hV
  rw [chain_tot hδ hπ] at hc
  have old (k : ℕ) (hk : k ≤ i ∨ j ≤ k) : k ∈ π ↔ k ∈ insert q π := by
    rw [Finset.mem_insert]
    exact ⟨.inr, fun h => h.resolve_left (by omega)⟩
  set F := fullF δ e g
  have mi : i ∈ insert q π := Finset.mem_insert_of_mem i1
  have mj : j ∈ insert q π := Finset.mem_insert_of_mem j1
  have mq := Finset.mem_insert_self q π
  have t1 := tot_congr (G := F) hπ.1 i1 (fun k _ hk => old k (.inl hk)) (Nat.zero_le i)
  have t2 := tot_congr (G := F) j1 hπ.2.1 (fun k hk _ => old k (.inr hk)) hjM
  have t3 : tot F π i j = stepOf F i j := tot_bin i1 j1 hno
  have t4 : tot F (insert q π) i q = stepOf F i q := tot_bin mi mq fun k hk h3 => by
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact le_rfl
    · have := hno k hk h3; omega
  have t5 : tot F (insert q π) q j = stepOf F q j := tot_bin mq mj fun k hk h3 => by
    rcases Finset.mem_insert.1 hk with rfl | hk
    · omega
    · exact hno k hk (by omega)
  have a1 := tot_add F π (Nat.zero_le i) (hij.le.trans hjM)
  have a2 := tot_add F π hij.le hjM
  have b1 := tot_add F (insert q π) (Nat.zero_le i) (hij.le.trans hjM)
  have b2 := tot_add F (insert q π) hij.le hjM
  have b3 := tot_add F (insert q π) q2.le q3.le
  -- the single bins
  have split (a b : ℕ) : stepOf F a b = stepOf (cst δ (path δ g)) a b + stepOf (penF δ e g) a b :=
    Finset.sum_add_distrib
  have hs : √δ ≤ 1/8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have he2 : √e ≤ 1 := Real.sqrt_le_one.2 he1
  have pen {a b : ℕ} (h : a < b) : stepOf (penF δ e g) a b ≤ 1 + 1/4*(δ*((b:ℝ) - a)) := by
    have h3 := len_pos h
    have h4 : (1:ℝ) ≤ (b:ℝ) - a := by
      have : ((a+1 : ℕ) : ℝ) ≤ b := Nat.cast_le.2 h
      push_cast at this; linarith
    rw [stepOf_pen h]
    refine add_le_add ((div_le_one h3).2 (he1.trans h4)) ?_
    have h5 := flagF_le_one g a
    have h6 := flagF_le_one g b
    have h5' := flagF_nonneg g a
    have h6' := flagF_nonneg g b
    calc √e * (δ * √δ) * ((b:ℝ) - a) * (flagF g a + flagF g b) ≤
          1 * (δ * (1/8)) * ((b:ℝ) - a) * 2 := by gcongr; linarith
      _ = _ := by ring
  have pen0 : 0 ≤ stepOf (penF δ e g) i j := Finset.sum_nonneg fun x _ => penF_nonneg hδ he g hij x
  have sav : saving δ (path δ g) i q j = stepOf (cst δ (path δ g)) i j -
      stepOf (cst δ (path δ g)) i q - stepOf (cst δ (path δ g)) q j := by
    rw [stepOf_cst hδ hij, stepOf_cst hδ q2, stepOf_cst hδ q3]
    simp only [saving, wid, mul_comm δ]
    ring
  have p1 := pen q2
  have p2 := pen q3
  have s1 := split i j
  have s2 := split i q
  have s3 := split q j
  rw [sav] at q4
  linarith

end OracleCount.PhiFinite
