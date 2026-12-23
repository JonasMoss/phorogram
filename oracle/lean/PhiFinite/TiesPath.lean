module

public import PhiFinite.TiesCost
public import PhiFinite.SlopesPath
import Mathlib.Tactic

/-! # The number of ties on one path

Stage 9, part D, 9.8 in `oracle/notes/phi-law-finite.md`. A short cut: in place of the best coarse
chain take the optimal chain P(S) itself. Put pins into P(S) in all good blocks, and into a nearly
optimal chain Q in one block. Between the two pins Q costs at most 14γ more than P(S), or else the
part of P(S) could be put into Q (`tied_block`). So the excess of Q there is that of P(S) up to
14γ, and the excesses of P(S) over all blocks have a small mean. `ties_bound` is the sum over the
blocks. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

variable {δ e γ t σ' : ℝ} {g : ℕ → ℝ} {π₁ : Finset ℕ} {S : Set ℕ} {G Λ N H b z M P₀ Q₀ : ℕ}

/-- One block with the pins P₀ and Q₀. π₁ is the optimal chain with its pins, and Q is a nearly
optimal chain. -/
theorem tied_block (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (he : 0 < e) (he1 : e ≤ 1) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1/64) (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hGΛ : G ≤ Λ)
    (hκ : 2*Λ*(4*δ^2/γ^2 + 2*(δ*√δ)) ≤ γ/2) (hS : ∀ k ∈ S, Odd k) (ht : 0 ≤ t)
    (hπ₁ : Part π₁ M) (hπS : ∀ k ∈ π₁, k ∉ S) (hP : P₀ ∈ π₁) (hQ : Q₀ ∈ π₁)
    {Q : Finset ℕ} (hQM : Part Q M) (hQS : ∀ k ∈ Q, k ∉ S)
    (hc : chainCost δ e g Q ≤ cost δ e S M g + γ) (hPQ : P₀ + 2*Λ ≤ Q₀)
    (hC : Pinned δ γ G Λ (path δ g) Q M ({P₀} ∪ {Q₀})) {y : ℕ} (h1 : P₀ + Λ ≤ y)
    (h2 : y + H + Λ ≤ Q₀) :
    2*t * |cellSlope δ (path δ g) Q y H - cellSlope δ (path δ g) π₁ y H| ≤
      second δ (path δ g) t y H P₀ Q₀ +
        2*(tot (fullF δ e g) π₁ P₀ Q₀ - best (cst δ (path δ g)) P₀ Q₀) + 14*γ := by
  set W := path δ g with hW
  set F := fullF δ e g with hF
  obtain ⟨Q₁, q1, q2, q3, q4, q5⟩ := pin_blocks (e := e) hδ hδ1 he he1 hγ hγ1 hG hG1 hGΛ hκ hQM
    {0} (fun _ => P₀) (fun _ => Q₀) (fun _ _ => hPQ)
    (fun i hi j hj h => by rw [Finset.mem_singleton] at hi hj; omega)
    (by simpa only [Finset.image_singleton] using hC)
  obtain ⟨m1, m2⟩ := q3 0 (Finset.mem_singleton_self 0)
  rw [Finset.card_singleton, Nat.cast_one, mul_one, ← chain_tot hδ hQM] at q5
  have hle : P₀ ≤ Q₀ := by omega
  -- the part of the optimal chain in place of that of Q
  obtain ⟨ρ, r1, r2, r3⟩ := swap_cost F q1 hπ₁ m1 m2 hP hQ hle
  have hρS : ∀ k ∈ ρ, k ∉ S := fun k hk => by
    rcases r2 k hk with h | h
    · rcases q2 k h with h | h
      · exact hQS k h
      · exact fun h' => Nat.not_even_iff_odd.2 (hS k h') h
    · exact hπS k h
  have hV := cost_le_chain (δ := δ) (e := e) g r1 hρS
  rw [chain_tot hδ r1, r3] at hV
  have c1 := cst_le_full (e := e) (g := g) (p := P₀) hδ he hQ
  have c2 := cst_le_full (e := e) (g := g) (p := P₀) hδ he m2
  rw [q4 0 (Finset.mem_singleton_self 0) y H h1 h2]
  have a := slope_compare (W := W) hδ m1 m2 hP hQ (show P₀ ≤ y by omega)
    (show y + H ≤ Q₀ by omega) (z := tot F π₁ P₀ Q₀ - best (cst δ W) P₀ Q₀ + 14*γ)
    (z' := tot F π₁ P₀ Q₀ - best (cst δ W) P₀ Q₀) (by linarith) (by linarith)
  have a1 := a t
  have a2 := a (-t)
  rw [second_neg] at a2
  have _ := ht
  rcases abs_cases (cellSlope δ W Q₁ y H - cellSlope δ W π₁ y H) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h] <;> linarith

open scoped Classical in
/-- **The number of ties on one path.** A is the set of the blocks near which some nearly optimal
chain can have a long bin. -/
theorem ties_bound (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (he : 0 < e) (he1 : e ≤ 1) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1/64) (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hGΛ : 2*G ≤ Λ)
    (hκ : 2*Λ*(4*δ^2/γ^2 + 2*(δ*√δ)) ≤ γ/2) (hN : 0 < N) (hΛ : Even Λ) (hH : 0 < H)
    (hb : 0 < b) (hbe : Even b) (hz : 2*z ≤ b) (hZ : 2*N*Λ = z*H) (hS : ∀ k ∈ S, Odd k)
    (hM : Even M) (hM0 : 0 < M) (ht : 0 < t) (hσ : 0 < σ') (g : ℕ → ℝ) (A : ℕ → Set (ℕ → ℝ))
    (hA : ∀ i < M/H/b, g ∉ A i → ∀ Q : Finset ℕ, Part Q M → (∀ k ∈ Q, k ∉ S) →
      chainCost δ e g Q ≤ cost δ e S M g + 1 → NoLong δ Λ (b*H) Q i) :
    ∑ k ∈ Finset.range (M/H), {g | Tied δ e S M H γ σ' g k}.indicator (1 : (ℕ → ℝ) → ℝ) g ≤
      (∑ i ∈ Finset.range (M/H/b), ∑ k ∈ blockCore b z i, second δ (path δ g) t (k*H) H
          (pinL δ γ Λ N (b*H) g i) (pinR δ γ Λ N (b*H) (z*H) g i) +
        b * (2*(cost δ e S M g - best (cst δ (path δ g)) 0 M) + 40*γ*(M/H/b : ℕ))) /
          (2*t*(σ'*(H*δ))) +
      (b + 2*z*(M/H/b : ℕ) + b*(
        ∑ i ∈ Finset.range (M/H/b), (NoPin δ γ Λ N (i*(b*H))).indicator 1 g +
        ∑ i ∈ Finset.range (M/H/b), (NoPin δ γ Λ N (i*(b*H)+(b*H-z*H))).indicator 1 g +
        ∑ i ∈ Finset.range (M/H/b), (A i).indicator 1 g)) := by
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hG; linarith
  have hH' : (0:ℝ) < H := Nat.cast_pos.2 hH
  obtain ⟨s, hs⟩ : ∃ s, s = 2*t*(σ'*(H*δ)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  rw [← hs]
  set W := path δ g with hW
  set J := M/H/b
  set B := b*H with hBdef
  have hZB : 2*(z*H) ≤ B := by rw [← mul_assoc]; exact Nat.mul_le_mul_right H hz
  have hBe : Even B := hbe.mul_right H
  set I := (Finset.range J).filter fun i => g ∉ NoPin δ γ Λ N (i*B) ∧
    g ∉ NoPin δ γ Λ N (i*B+(B-z*H)) ∧ g ∉ A i with hIdef
  have hI : ∀ i ∈ I, i < J ∧ g ∉ NoPin δ γ Λ N (i*B) ∧ g ∉ NoPin δ γ Λ N (i*B+(B-z*H)) ∧
      g ∉ A i := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact ⟨Finset.mem_range.1 h1, h2⟩
  set P := pinL δ γ Λ N B g
  set Q := pinR δ γ Λ N B (z*H) g
  have l (i : ℕ) : i*B + Λ ≤ P i ∧ P i + Λ ≤ i*B + z*H := pinL_mem hN hZ i
  have r (i : ℕ) : i*B + (B-z*H) + Λ ≤ Q i ∧ Q i + Λ ≤ (i+1)*B := pinR_mem hN hZ hZB i
  have hs1 : ∀ i, (i+1)*B = i*B + B := fun i => by rw [Nat.add_mul, one_mul]
  have hY (i k : ℕ) (hk : k ∈ blockCore b z i) : P i + Λ ≤ k*H ∧ k*H + H + Λ ≤ Q i := by
    rw [blockCore, Finset.mem_Ico] at hk
    have h1 := Nat.mul_le_mul_right H hk.1
    have h2 := Nat.mul_le_mul_right H (show k+1 ≤ i*b + (b-z) from hk.2)
    have h3 := l i
    have h4 := r i
    have e1 : (i*b+z)*H = i*B + z*H := by rw [hBdef]; ring
    have e2 : (i*b+(b-z))*H = i*B + (B-z*H) := by
      rw [Nat.add_mul, Nat.sub_mul, mul_assoc]
    rw [e1] at h1
    rw [e2, Nat.add_mul, one_mul] at h2
    omega
  have hPQ (i : ℕ) : P i + 2*Λ ≤ Q i := by have := l i; have := r i; omega
  have pinned {ρ : Finset ℕ} (hρ : Part ρ M) (I' : Finset ℕ) (hI' : I' ⊆ I)
      (hl : ∀ i ∈ I', NoLong δ Λ B ρ i) : Pinned δ γ G Λ W ρ M (I'.image P ∪ I'.image Q) :=
    good_pinned hδ hρ hG0 hGΛ hN hΛ hZ hBe hZB I' fun i hi =>
      ⟨block_end (hI i (hI' hi)).1, (hI i (hI' hi)).2.1, (hI i (hI' hi)).2.2.1, hl i hi⟩
  -- the optimal chain with its pins
  set π := chain δ e S M g
  have hπ : Part π M := chain_part δ e S hM0 g
  have hπS : ∀ k ∈ π, k ∉ S := wall_avoid hδ he hS hM g
  have hπc : chainCost δ e g π = cost δ e S M g := chain_cost hδ he hS hM g
  have hπl : ∀ i ∈ I, NoLong δ Λ B π i := fun i hi =>
    hA i (hI i hi).1 (hI i hi).2.2.2 π hπ hπS (by linarith)
  have hQP : ∀ i ∈ I, ∀ j ∈ I, i < j → Q i + 2*Λ ≤ P j := fun i _ j _ hij => by
    have h1 : (i+1)*B ≤ j*B := Nat.mul_le_mul_right B hij
    have := l j; have := r i; omega
  obtain ⟨π₁, p1, p2, p3, p4, p5⟩ := pin_blocks (e := e) hδ hδ1 he he1 hγ hγ1 hG hG1
    (show G ≤ Λ by omega) hκ hπ I P Q (fun i _ => hPQ i) hQP (pinned hπ I subset_rfl hπl)
  rw [← chain_tot hδ hπ, hπc] at p5
  have p2' : ∀ k ∈ π₁, k ∉ S := fun k hk => by
    rcases p2 k hk with h | h
    · exact hπS k h
    · exact fun h' => Nat.not_even_iff_odd.2 (hS k h') h
  set F := fullF δ e g
  set x : ℕ → ℝ := fun i => tot F π₁ (P i) (Q i) - best (cst δ W) (P i) (Q i) with hx
  have low : ∀ p ∈ π₁, ∀ q ∈ π₁, p ≤ q → best (cst δ W) p q ≤ tot F π₁ p q :=
    fun p hp q hq h => (best_le_tot hp hq h).trans (cst_le_full hδ he hq)
  have x0 : ∀ i ∈ I, 0 ≤ x i := fun i hi =>
    sub_nonneg.2 (low _ (p3 i hi).1 _ (p3 i hi).2 (by have := hPQ i; omega))
  have xs : ∑ i ∈ I, x i ≤ cost δ e S M g - best (cst δ W) 0 M + 13*γ*I.card := by
    have h := excess_full (F := cst δ W) (F' := F) p1 low I P Q
      (fun i hi => ⟨(p3 i hi).1, (p3 i hi).2, by have := hPQ i; omega⟩)
      fun i hi j hj hij => by have := hQP i hi j hj hij; omega
    linarith
  have hIJ : I ⊆ Finset.range J := Finset.filter_subset _ _
  have hIc : (I.card : ℝ) ≤ J := by
    have := Finset.card_le_card hIJ
    rw [Finset.card_range] at this
    exact Nat.cast_le.2 this
  have sec0 (i k : ℕ) (hk : k ∈ blockCore b z i) : 0 ≤ second δ W t (k*H) H (P i) (Q i) :=
    second_nonneg hδ (by have := hY i k hk; omega) (by have := hY i k hk; omega) t
  set D : ℕ → ℝ := fun k => {g | Tied δ e S M H γ σ' g k}.indicator (1 : (ℕ → ℝ) → ℝ) g with hD
  have D0 (k : ℕ) : 0 ≤ D k := indicator_nonneg (fun _ _ => zero_le_one) g
  have D1 (k : ℕ) : D k ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) g
  -- one interval in the core of a good block
  have one (i : ℕ) (hi : i ∈ I) (k : ℕ) (hk : k ∈ blockCore b z i) :
      s * D k ≤ second δ W t (k*H) H (P i) (Q i) + (2 * x i + 14*γ) := by
    by_cases h : Tied δ e S M H γ σ' g k
    · have h1 : D k = 1 := indicator_of_mem (show g ∈ {g | Tied δ e S M H γ σ' g k} from h) _
      obtain ⟨Q', q1, q2, q3, q4⟩ := id h
      obtain ⟨y1, y2⟩ := hY i k hk
      have hC := pinned q1 {i} (Finset.singleton_subset_iff.2 hi) fun j hj => by
        rw [Finset.mem_singleton.1 hj]
        exact hA i (hI i hi).1 (hI i hi).2.2.2 Q' q1 q2 (by linarith)
      rw [Finset.image_singleton, Finset.image_singleton] at hC
      have h2 := tied_block (e := e) (t := t) hδ hδ1 he he1 hγ hγ1 hG hG1 (show G ≤ Λ by omega) hκ
        hS ht.le p1 p2' (p3 i hi).1 (p3 i hi).2 q1 q2 q3 (hPQ i) hC y1 y2
      rw [← p4 i hi (k*H) H y1 y2] at h2
      have h3 := mul_le_mul_of_nonneg_left q4.le (show 0 ≤ 2*t by positivity)
      rw [h1, mul_one, hs]
      linarith
    · have h1 : D k = 0 := indicator_of_notMem (show g ∉ {g | Tied δ e S M H γ σ' g k} from h) _
      have h2 := sec0 i k hk
      have h3 := x0 i hi
      rw [h1, mul_zero]
      positivity
  have good : ∑ i ∈ I, ∑ k ∈ blockCore b z i, D k ≤
      (∑ i ∈ Finset.range J, ∑ k ∈ blockCore b z i, second δ W t (k*H) H (P i) (Q i) +
        b * (2*(cost δ e S M g - best (cst δ W) 0 M) + 40*γ*J))/s := by
    rw [le_div_iff₀ hs0, mul_comm, Finset.mul_sum]
    calc ∑ i ∈ I, s * ∑ k ∈ blockCore b z i, D k
        ≤ ∑ i ∈ I, (∑ k ∈ blockCore b z i, second δ W t (k*H) H (P i) (Q i) +
            b * (2 * x i + 14*γ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum (one i hi)).trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : (blockCore b z i).card ≤ b := by rw [blockCore, Nat.card_Ico]; omega
          have h2 : ((blockCore b z i).card : ℝ) ≤ b := Nat.cast_le.2 h1
          have h3 := x0 i hi
          gcongr
      _ = ∑ i ∈ I, ∑ k ∈ blockCore b z i, second δ W t (k*H) H (P i) (Q i) +
            b * (2 * ∑ i ∈ I, x i + 14*γ*I.card) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hIJ fun i _ _ =>
            Finset.sum_nonneg fun k hk => sec0 i k hk) ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg b)
          have h1 : γ*I.card ≤ γ*J := by gcongr
          linarith
  -- the other intervals
  have b3 : ∑ k ∈ restSet b z (M/H) I, D k ≤ (restSet b z (M/H) I).card := by
    refine (Finset.sum_le_sum fun k _ => D1 k).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have b4 : ((restSet b z (M/H) I).card : ℝ) ≤
      b + 2*z*J + b*(Finset.range J \ I).card := by
    exact_mod_cast rest_card (K := M/H) hb hz I
  have cnt (A : ℕ → Set (ℕ → ℝ)) : (((Finset.range J).filter fun i => g ∈ A i).card : ℝ) =
      ∑ i ∈ Finset.range J, (A i).indicator 1 g := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator_apply]
  have b5 : ((Finset.range J \ I).card : ℝ) ≤
      ∑ i ∈ Finset.range J, (NoPin δ γ Λ N (i*B)).indicator 1 g +
      ∑ i ∈ Finset.range J, (NoPin δ γ Λ N (i*B+(B-z*H))).indicator 1 g +
      ∑ i ∈ Finset.range J, (A i).indicator 1 g := by
    have hsub : Finset.range J \ I ⊆ ((Finset.range J).filter (fun i => g ∈ NoPin δ γ Λ N (i*B)) ∪
        (Finset.range J).filter (fun i => g ∈ NoPin δ γ Λ N (i*B+(B-z*H)))) ∪
        (Finset.range J).filter (fun i => g ∈ A i) := fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
      simp only [Finset.mem_union, Finset.mem_filter, h1, true_and]
      by_contra hc
      push Not at hc
      exact h2 (Finset.mem_filter.2 ⟨h1, hc.1.1, hc.1.2, hc.2⟩)
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_union_le _ _) le_rfl))
    rw [← cnt fun i => NoPin δ γ Λ N (i*B), ← cnt fun i => NoPin δ γ Λ N (i*B+(B-z*H)), ← cnt A]
    exact_mod_cast h1
  have b6 := sum_split (K := M/H) hz I (f := D) D0
  have b7 := mul_le_mul_of_nonneg_left b5 (Nat.cast_nonneg (α := ℝ) b)
  linarith

end OracleCount.PhiFinite
