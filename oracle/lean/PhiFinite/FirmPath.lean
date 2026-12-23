module

public import PhiFinite.LevelDefs
public import PhiFinite.ClusterCount
public import PhiFinite.RunTools
public import PhiFinite.CellsSpread

/-! # Sums along a chain, and the chain through a given knot

Stage 9 of `oracle/notes/phi-law-finite.md`, for 9.6.

* `nextSum`: the sum over the bins of a finite set of points. `chainCost` is one of them.
* `chain_cost`: the optimal chain has the cost V(S). `cost_le_chain`: an allowed chain costs at
  least V(S).
* `viaCost`, `via_chain`: the cheapest chain with three given neighbours.
* `Outer`: the outer knots as in `Menu`, without the sign of the kink. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {c f : ℕ → ℕ → ℝ} {Q : Finset ℕ} {i j k m n p M : ℕ}

/-! ### Sums over the bins -/

/-- The sum over all bins of Q. -/
def nextSum (f : ℕ → ℕ → ℝ) (Q : Finset ℕ) : ℝ :=
  open scoped Classical in ∑ y ∈ (Q ×ˢ Q).filter fun y => Next Q y.1 y.2, f y.1 y.2

theorem chainCost_eq (δ e : ℝ) (g : ℕ → ℝ) (Q : Finset ℕ) :
    chainCost δ e g Q = nextSum (finCost δ e 0 g) Q := rfl

theorem nextSum_congr (h : ∀ i j, Next Q i j → f i j = c i j) : nextSum f Q = nextSum c Q := by
  classical
  unfold nextSum
  exact Finset.sum_congr rfl fun y hy => h _ _ (Finset.mem_filter.1 hy).2

theorem nextSum_add (f c : ℕ → ℕ → ℝ) (Q : Finset ℕ) :
    nextSum (fun i j => f i j + c i j) Q = nextSum f Q + nextSum c Q := by
  classical
  unfold nextSum
  exact Finset.sum_add_distrib

theorem nextSum_single (f : ℕ → ℕ → ℝ) (k : ℕ) : nextSum f {k} = 0 := by
  classical
  unfold nextSum
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨-, h1, h2, h3, -⟩ := Finset.mem_filter.1 hy
  rw [Finset.mem_singleton] at h1 h2
  omega

/-- A new last point. -/
theorem nextSum_insert (f : ℕ → ℕ → ℝ) (hm : m ∈ Q) (hQ : ∀ k ∈ Q, k ≤ m) (h : m < n) :
    nextSum f (insert n Q) = nextSum f Q + f m n := by
  classical
  have e : ((insert n Q ×ˢ insert n Q).filter fun y => Next (insert n Q) y.1 y.2) =
      insert (m, n) ((Q ×ˢ Q).filter fun y => Next Q y.1 y.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h1, h2, h3, h4⟩
      rw [Finset.mem_insert] at h1 h2
      rcases h2 with rfl | h2
      · have hx : x ∈ Q := h1.resolve_left (by omega)
        have := hQ x hx
        rcases h4 m (Finset.mem_insert_of_mem hm) with h5 | h5
        · exact .inl ⟨by omega, rfl⟩
        · omega
      · have := hQ y h2
        have hx : x ∈ Q := h1.resolve_left (by omega)
        exact .inr ⟨⟨hx, h2⟩, hx, h2, h3, fun k hk => h4 k (Finset.mem_insert_of_mem hk)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨-, h1, h2, h3, h4⟩)
      · refine ⟨⟨.inr hm, .inl rfl⟩, Finset.mem_insert_of_mem hm, Finset.mem_insert_self _ _, h,
          fun k hk => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact .inr le_rfl
        · exact .inl (hQ k hk)
      · refine ⟨⟨.inr h1, .inr h2⟩, Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3,
          fun k hk => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact .inr ((hQ y h2).trans h.le)
        · exact h4 k hk
  unfold nextSum
  rw [e, Finset.sum_insert, add_comm]
  intro h1
  have := hQ n (Finset.mem_product.1 (Finset.mem_filter.1 h1).1).2
  omega

/-- The optimal chain has the least cost. -/
theorem nextSum_pts (c : ℕ → ℕ → ℝ) (m : ℕ) : nextSum c (pts c m) = opt c m := by
  induction m using chain_ind c with
  | h0 => rw [pts_zero, nextSum_single, opt_zero]
  | hs m hm ih =>
    rw [pts_pos c hm, nextSum_insert c (pts_self c _) (fun k hk => pts_le hk) (prev_lt c hm), ih,
      ← opt_prev c hm]

/-- Every chain costs at least the least cost. -/
theorem opt_le_nextSum (f : ℕ → ℕ → ℝ) : ∀ Q : Finset ℕ, 0 ∈ Q → ∀ M ∈ Q, (∀ k ∈ Q, k ≤ M) →
    opt f M ≤ nextSum f Q := by
  classical
  intro Q
  induction Q using Finset.induction_on_max with
  | empty => intro h; simp at h
  | insert n Q hn ih =>
    intro h0 M hM hQ
    have e : M = n := by
      have h1 := hQ n (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.1 hM with h2 | h2
      · exact h2
      · have := hn M h2; omega
    subst e
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · have : M = 0 := by
        have h1 := Finset.mem_insert.1 h0
        simp only [Finset.notMem_empty, or_false] at h1
        exact h1.symm
      subst this
      rw [show insert 0 (∅ : Finset ℕ) = {0} from rfl, nextSum_single, opt_zero]
    · obtain ⟨m, hm, hmax⟩ := Q.exists_max_image id hne
      have h0' : 0 ∈ Q := (Finset.mem_insert.1 h0).resolve_left (by have := hn m hm; omega)
      rw [nextSum_insert f hm hmax (hn m hm)]
      exact (opt_le f (hn m hm)).trans (by linarith [ih h0' m hm hmax])

/-- The site costs of a chain. -/
theorem nextSum_site {b : ℕ → ℝ} (hb : b 0 = 0) : ∀ Q : Finset ℕ, 0 ∈ Q →
    nextSum (fun _ j => b j) Q = ∑ k ∈ Q, b k := by
  classical
  intro Q
  induction Q using Finset.induction_on_max with
  | empty => intro h; simp at h
  | insert n Q hn ih =>
    intro h0
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · have : n = 0 := by
        have h1 := Finset.mem_insert.1 h0
        simp only [Finset.notMem_empty, or_false] at h1
        exact h1.symm
      subst this
      rw [show insert 0 (∅ : Finset ℕ) = {0} from rfl, nextSum_single, Finset.sum_singleton, hb]
    · obtain ⟨m, hm, hmax⟩ := Q.exists_max_image id hne
      have h0' : 0 ∈ Q := (Finset.mem_insert.1 h0).resolve_left (by have := hn m hm; omega)
      rw [nextSum_insert _ hm hmax (hn m hm), ih h0',
        Finset.sum_insert (fun h => lt_irrefl _ (hn n h)), add_comm]

/-- A chain is continued by the optimal chain behind its last point. -/
theorem nextSum_glue (f : ℕ → ℕ → ℝ) (hj : j ∈ Q) (hQ : ∀ k ∈ Q, k ≤ j) (n : ℕ) :
    nextSum f (Q ∪ (pts (fun k l => f (j+k) (j+l)) n).image (j + ·)) =
      nextSum f Q + opt (fun k l => f (j+k) (j+l)) n := by
  classical
  set c := fun k l => f (j+k) (j+l) with hc
  induction n using chain_ind c with
  | h0 =>
    rw [pts_zero, opt_zero, add_zero, Finset.image_singleton, add_zero, Finset.union_eq_left.2]
    exact Finset.singleton_subset_iff.2 hj
  | hs n hn ih =>
    have h1 := prev_lt c hn
    rw [pts_pos c hn, Finset.image_insert, Finset.union_insert,
      nextSum_insert f (m := j + prev c n) ?_ ?_ (by omega), ih, opt_prev c hn, add_assoc]
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (pts_self c _))
    · intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · have := hQ k hk; omega
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
        have := pts_le hl
        omega

/-! ### Allowed chains -/

theorem finCost_split (δ e : ℝ) (b g : ℕ → ℝ) :
    finCost δ e b g = fun i j => finCost δ e 0 g i j + b j := by
  funext i j; exact finCost_site δ e b g i j

theorem nextSum_wall {b : ℕ → ℝ} (hb : Site b) (δ e : ℝ) (g : ℕ → ℝ) (h0 : 0 ∈ Q) :
    nextSum (finCost δ e b g) Q = chainCost δ e g Q + ∑ k ∈ Q, b k := by
  rw [finCost_split, nextSum_add, nextSum_site (hb.2 0 (by simp)) Q h0]; rfl

theorem wall_zero (δ e : ℝ) {S : Set ℕ} (M : ℕ) (g : ℕ → ℝ) (h : k ∉ S) : wall δ e S M g k = 0 := by
  unfold wall; exact ite_eq_right h

/-- An allowed chain costs at least V(S). -/
theorem cost_le_chain {S : Set ℕ} (g : ℕ → ℝ) (hQ : Part Q M) (hS : ∀ k ∈ Q, k ∉ S) :
    cost δ e S M g ≤ chainCost δ e g Q := by
  refine (opt_le_nextSum _ Q hQ.1 M hQ.2.1 hQ.2.2).trans (le_of_eq (nextSum_congr fun i j h => ?_))
  rw [finCost_site, wall_zero δ e M g (hS j h.2.1), add_zero]

/-- The optimal chain has the cost V(S). -/
theorem chain_cost (hδ : 0 < δ) (he : 0 < e) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k) (hM : Even M)
    (g : ℕ → ℝ) : chainCost δ e g (chain δ e S M g) = cost δ e S M g := by
  rw [cost, ← nextSum_pts, chainCost_eq]
  refine nextSum_congr fun i j h => ?_
  rw [finCost_site δ e (wall δ e S M g), wall_zero δ e M g (wall_avoid hδ he hS hM g j h.2.1),
    add_zero]

/-- The outer knots as in `Menu`, without the sign of the kink. -/
def Outer (δ ρ Y : ℝ) (a N M : ℕ) (g : ℕ → ℝ) (i j : ℕ) : Prop :=
  i < a ∧ a + N ≤ j ∧ j ≤ M ∧ ρ/2 ≤ δ * ((a:ℝ) - i) ∧ δ * ((a:ℝ) - i) ≤ 2*Y ∧
    ρ/2 ≤ δ * ((j:ℝ) - a) ∧ δ * ((j:ℝ) - a) ≤ 2*Y ∧ |MeshExcess.slope g i a| ≤ 2*Y * √δ ∧
    |MeshExcess.slope g a j| ≤ 2*Y * √δ

/-- The cheapest chain with the neighbours i, p, j. -/
def viaCost (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  let c := finCost δ e (wall δ e S M g) g
  opt c i + c i p + c p j + opt (fun k l => c (j+k) (j+l)) (M-j)

/-- The chain of `viaCost`. -/
theorem via_chain (hδ : 0 < δ) (he : 0 < e) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k) (g : ℕ → ℝ)
    (hip : i < p) (hpj : p < j) (hj : j ≤ M) : ∃ Q : Finset ℕ, Part Q M ∧ Next Q i p ∧
      Next Q p j ∧ viaCost δ e S M g i p j = chainCost δ e g Q + ∑ k ∈ Q, wall δ e S M g k := by
  classical
  set c := finCost δ e (wall δ e S M g) g with hc
  have hi : i ∈ pts c i := pts_self c i
  have h1 : ∀ k ∈ pts c i, k ≤ i := fun k hk => pts_le hk
  have h2 : ∀ k ∈ insert p (pts c i), k ≤ p := fun k hk => by
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact le_rfl
    · have := h1 k hk; omega
  have h3 : ∀ k ∈ insert j (insert p (pts c i)), k ≤ j := fun k hk => by
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact le_rfl
    · have := h2 k hk; omega
  obtain ⟨T, hT⟩ : ∃ T, T = (pts (fun k l => c (j+k) (j+l)) (M-j)).image (j + ·) := ⟨_, rfl⟩
  have h4 : ∀ k ∈ T, j ≤ k ∧ k ≤ M := fun k hk => by
    rw [hT] at hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
    have := pts_le hl
    omega
  have hpos : ∀ k ∈ insert j (insert p (pts c i)) ∪ T, k ≤ i ∨ k = p ∨ j ≤ k := fun k hk => by
    simp only [Finset.mem_union, Finset.mem_insert] at hk
    rcases hk with (rfl | rfl | hk) | hk
    · exact .inr (.inr le_rfl)
    · exact .inr (.inl rfl)
    · exact .inl (h1 k hk)
    · exact .inr (.inr (h4 k hk).1)
  have mi : i ∈ insert j (insert p (pts c i)) ∪ T := by simp [hi]
  have mp : p ∈ insert j (insert p (pts c i)) ∪ T := by simp
  have mj : j ∈ insert j (insert p (pts c i)) ∪ T := by simp
  have m0 : 0 ∈ insert j (insert p (pts c i)) ∪ T := by simp [zero_mem_pts c i]
  refine ⟨insert j (insert p (pts c i)) ∪ T, ⟨m0, ?_, fun k hk => ?_⟩,
    ⟨mi, mp, hip, fun k hk => by have := hpos k hk; omega⟩,
    ⟨mp, mj, hpj, fun k hk => by have := hpos k hk; omega⟩, ?_⟩
  · refine Finset.mem_union_right _ (hT ▸ Finset.mem_image.2 ⟨M-j, pts_self _ _, ?_⟩)
    omega
  · rcases Finset.mem_union.1 hk with hk | hk
    · have := h3 k hk; omega
    · exact (h4 k hk).2
  · rw [← nextSum_wall (wall_site hδ he hS M g) δ e g m0, ← hc, hT,
      nextSum_glue c (Finset.mem_insert_self _ _) h3, nextSum_insert c (Finset.mem_insert_self _ _)
      h2 hpj, nextSum_insert c hi h1 hip, nextSum_pts]
    rfl

end OracleCount.PhiFinite
