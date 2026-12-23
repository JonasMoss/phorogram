module

public import PhiFinite.Knot

/-! # Clusters and the chain

Stage 4 of `oracle/notes/phi-law-finite.md`, section 10.

* `next_prev`: neighbours in `pts c m` are linked by `prev`.
* `cut_paste`: the least cost under another cost, if the chain is changed between two of its points.
* `mid_sq`: the part of the chain between two of its points costs at least the square of one bin.
* `cluster_unique`: an interval shorter than ρ has at most one isolated cluster.
* `flatCount_mono`, `flatCount_measurable`. -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {c c' : ℕ → ℕ → ℝ} {i j k m p q : ℕ}

/-! ### Points of the chain -/

theorem pts_le (hk : k ∈ pts c m) : k ≤ m := by
  induction m using chain_ind c with
  | h0 => rw [pts_zero, Finset.mem_singleton] at hk; exact hk.le
  | hs m hm ih =>
    rw [pts_pos c hm, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact le_rfl
    · exact (ih hk).trans (prev_lt c hm).le

theorem pts_self (c : ℕ → ℕ → ℝ) (m : ℕ) : m ∈ pts c m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pts_zero]; simp
  · rw [pts_pos c hm]; exact Finset.mem_insert_self _ _

/-- The chain of a point of the chain is its initial part. -/
theorem pts_sub (hj : j ∈ pts c m) (hi : i ∈ pts c m) (hij : i ≤ j) : i ∈ pts c j := by
  induction m using chain_ind c with
  | h0 =>
    rw [pts_zero, Finset.mem_singleton] at hi hj
    subst hi hj; exact pts_self c 0
  | hs m hm ih =>
    have hm1 := prev_lt c hm
    by_cases hjm : j = m
    · rw [hjm]; exact hi
    · rw [pts_pos c hm, Finset.mem_insert] at hi hj
      have hj' := hj.resolve_left hjm
      have : i ≠ m := by have := pts_le hj'; omega
      exact ih hj' (hi.resolve_left this)

theorem pts_trans (hj : j ∈ pts c m) (hi : i ∈ pts c j) : i ∈ pts c m := by
  induction m using chain_ind c with
  | h0 =>
    rw [pts_zero, Finset.mem_singleton] at hj
    subst hj; exact hi
  | hs m hm ih =>
    by_cases hjm : j = m
    · rw [← hjm]; exact hi
    · rw [pts_pos c hm, Finset.mem_insert] at hj ⊢
      exact .inr (ih (hj.resolve_left hjm))

theorem prev_mem (hj : j ∈ pts c m) (h0 : 0 < j) : prev c j ∈ pts c m := by
  refine pts_trans hj ?_
  rw [pts_pos c h0]; exact Finset.mem_insert_of_mem (pts_self c _)

/-- Neighbours are linked by `prev`. -/
theorem next_prev (h : Next (pts c m) i j) : i = prev c j := by
  obtain ⟨hi, hj, hij, hn⟩ := h
  have h0 : 0 < j := by omega
  have h1 := prev_lt c h0
  have h2 : prev c j ≤ i := (hn _ (prev_mem hj h0)).resolve_right (by omega)
  have h3 := pts_sub hj hi hij.le
  rw [pts_pos c h0, Finset.mem_insert] at h3
  exact le_antisymm (pts_le (h3.resolve_left hij.ne)) h2

theorem next_opt (h : Next (pts c m) i j) : opt c j = opt c i + c i j := by
  have := opt_prev c (m := j) (by have := h.2.2.1; omega)
  rwa [← next_prev h] at this

/-! ### Cut and paste -/

theorem opt_congr {m : ℕ} (h : ∀ i j, i < j → j ≤ m → c i j = c' i j) : opt c m = opt c' m :=
  le_antisymm (opt_mono fun i j h1 h2 => (h i j h1 h2).le)
    (opt_mono fun i j h1 h2 => (h i j h1 h2).ge)

/-- The chain of c gives a bound for the cost c' behind a point j of the chain. -/
theorem tail_le (hj : j ∈ pts c m) (h : ∀ a b, j ≤ a → a < b → b ≤ m → c' a b ≤ c a b) :
    opt c' m ≤ opt c' j + (opt c m - opt c j) := by
  revert h
  induction m using chain_ind c with
  | h0 =>
    intro _
    rw [pts_zero, Finset.mem_singleton] at hj
    subst hj; simp
  | hs m hm ih =>
    intro h
    have hm1 := prev_lt c hm
    by_cases hjm : j = m
    · subst hjm; simp
    · rw [pts_pos c hm, Finset.mem_insert] at hj
      have hj' := hj.resolve_left hjm
      have h1 := ih hj' fun a b h1 h2 h3 => h a b h1 h2 (h3.trans hm1.le)
      have h2 := opt_le c' hm1
      have h3 := h _ m (pts_le hj') hm1 le_rfl
      have h4 := opt_prev c hm
      linarith

/-- **Cut and paste.** -/
theorem cut_paste (hj : j ∈ pts c m) {X : ℝ}
    (hl : ∀ a b, a < b → b ≤ i → c' a b ≤ c a b)
    (hr : ∀ a b, j ≤ a → a < b → b ≤ m → c' a b ≤ c a b) (hX : opt c' j ≤ opt c' i + X) :
    opt c' m ≤ opt c m + X - (opt c j - opt c i) := by
  have h1 := tail_le hj hr
  have h2 : opt c' i ≤ opt c i := opt_mono hl
  linarith

/-- Convexity of the square. -/
theorem sq_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    (A+B)^2/(a+b) ≤ A^2/a + B^2/b := by
  have h : A^2/a + B^2/b - (A+B)^2/(a+b) = (b*A - a*B)^2/(a*b*(a+b)) := by field_simp; ring
  have : 0 ≤ (b*A - a*B)^2/(a*b*(a+b)) := by positivity
  linarith

/-- Between two of its points the chain costs at least the square of one bin. -/
theorem mid_sq {x : ℕ → ℝ} (hc : ∀ a b, a < b → b ≤ m → (x b - x a)^2 / ((b:ℝ) - a) ≤ c a b)
    (hj : j ∈ pts c m) (hi : i ∈ pts c m) (hij : i < j) :
    (x j - x i)^2 / ((j:ℝ) - i) ≤ opt c j - opt c i := by
  have hjm := pts_le hj
  have hij' := pts_sub hj hi hij.le
  have hc' : ∀ a b, a < b → b ≤ j → (x b - x a)^2 / ((b:ℝ) - a) ≤ c a b :=
    fun a b h1 h2 => hc a b h1 (h2.trans hjm)
  clear hc hj hi hjm
  induction j using chain_ind c with
  | h0 => omega
  | hs j hj ih =>
    have h1 := prev_lt c hj
    have h2 := opt_prev c hj
    have h3 := hc' _ j h1 le_rfl
    rw [pts_pos c hj, Finset.mem_insert] at hij'
    have h4 := hij'.resolve_left hij.ne
    rcases (pts_le h4).eq_or_lt with h5 | h5
    · rw [h5]; linarith
    · have h6 := ih h5 h4 fun a b h1' h2' => hc' a b h1' (h2'.trans h1.le)
      have ha : (0:ℝ) < (prev c j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h5)
      have hb : (0:ℝ) < (j:ℝ) - prev c j := sub_pos.2 (Nat.cast_lt.2 h1)
      have h7 : (x j - x i)^2 / ((j:ℝ) - i) ≤
          (x (prev c j) - x i)^2 / ((prev c j:ℝ) - i) +
            (x j - x (prev c j))^2 / ((j:ℝ) - prev c j) := by
        have := sq_split ha hb (x (prev c j) - x i) (x j - x (prev c j))
        rwa [show x (prev c j) - x i + (x j - x (prev c j)) = x j - x i by ring,
          show (prev c j:ℝ) - i + ((j:ℝ) - prev c j) = (j:ℝ) - i by ring] at this
      linarith

/-! ### Clusters -/

variable {δ ρ d d' σ σ' : ℝ} {g : ℕ → ℝ} {P : Finset ℕ}

theorem cluster_len {n i j : ℕ} (hδ : 0 < δ) (hn : δ * n < ρ) (h : ρ ≤ δ * ((j:ℝ) - i)) :
    i + n < j := by
  have h1 : δ * n < δ * ((j:ℝ) - i) := hn.trans_le h
  have h2 := lt_of_mul_lt_mul_left h1 hδ.le
  have : ((i + n : ℕ):ℝ) < j := by push_cast; linarith
  exact_mod_cast this

/-- Two isolated clusters in an interval shorter than ρ are the same. -/
theorem cluster_unique (hδ : 0 < δ) {x n p q p' q' : ℕ} (hn : δ * n < ρ)
    (h : FlatCluster δ ρ d σ g P p q) (h' : FlatCluster δ ρ d σ g P p' q')
    (hp : x ≤ p) (hq : q ≤ x + n) (hp' : x ≤ p') (hq' : q' ≤ x + n) : p = p' ∧ q = q' := by
  obtain ⟨h1, -, -, i, j, h2, h3, h4, h5, -⟩ := h
  obtain ⟨h1', -, -, i', j', h2', h3', h4', h5', -⟩ := h'
  have a1 := cluster_len hδ hn h4
  have a2 := cluster_len hδ hn h5
  have a3 := cluster_len hδ hn h4'
  have a4 := cluster_len hδ hn h5'
  have b1 := h2.2.2.2 p' h2'.2.1
  have b2 := h2'.2.2.2 p h2.2.1
  have b3 := h3.2.2.2 q' h3'.1
  have b4 := h3'.2.2.2 q h3.1
  omega

theorem flatCount_mono (hd : d ≤ d') (hσ : σ ≤ σ') (g : ℕ → ℝ) (P : Finset ℕ) :
    flatCount δ ρ d σ g P ≤ flatCount δ ρ d' σ' g P := by
  classical
  unfold flatCount
  refine Finset.card_le_card fun x hx => ?_
  rw [Finset.mem_filter] at hx ⊢
  obtain ⟨h0, h1, h2, h3, i, j, h4, h5, h6, h7, h8⟩ := hx
  exact ⟨h0, h1, h2.trans hd, h3, i, j, h4, h5, h6, h7, h8.trans (by gcongr)⟩

/-! ### Measurability -/

theorem slope_measurable (i j : ℕ) : Measurable fun g : ℕ → ℝ => MeshExcess.slope g i j := by
  unfold MeshExcess.slope
  exact ((psum_measurable j).sub (psum_measurable i)).div_const _

theorem cluster_measurable (δ ρ d σ : ℝ) (P : Finset ℕ) (p q : ℕ) :
    MeasurableSet {g : ℕ → ℝ | FlatCluster δ ρ d σ g P p q} := by
  have e : {g : ℕ → ℝ | FlatCluster δ ρ d σ g P p q} = ⋃ i, ⋃ j, ⋃ _ : (p ≤ q ∧
      δ * ((q:ℝ) - p) ≤ d ∧ (∀ a b, Next P a b → p ≤ a → b ≤ q → δ * ((b:ℝ) - a) < ρ)) ∧
      Next P i p ∧ Next P q j ∧ ρ ≤ δ * ((p:ℝ) - i) ∧ ρ ≤ δ * ((j:ℝ) - q),
      {g | |MeshExcess.slope g q j - MeshExcess.slope g i p| ≤ σ * √δ} := by
    ext g
    simp only [FlatCluster, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h1, h2, h3, i, j, h4, h5, h6, h7, h8⟩
      exact ⟨i, j, ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩, h8⟩
    · rintro ⟨i, j, ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩, h8⟩
      exact ⟨h1, h2, h3, i, j, h4, h5, h6, h7, h8⟩
  rw [e]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_le ((slope_measurable _ _).sub (slope_measurable _ _)).norm measurable_const

theorem flagF_measurable (k : ℕ) : Measurable fun g : ℕ → ℝ => flagF g k := by
  classical
  unfold flagF
  refine Measurable.ite ?_ measurable_const measurable_const
  have h (l : ℕ) : MeasurableSet {g : ℕ → ℝ | 8 < |g l|} :=
    measurableSet_lt measurable_const (measurable_pi_apply l).norm
  exact ((MeasurableSet.const _).inter (h _)).union
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (h _)))

theorem finCost_measurable (δ e : ℝ) {b : (ℕ → ℝ) → ℕ → ℝ} (hb : ∀ k, Measurable fun g => b g k)
    (i j : ℕ) : Measurable fun g => finCost δ e (b g) g i j := by
  unfold finCost
  exact (((baseCost_measurable _ i j).add_const _).add
    (((flagF_measurable i).add (flagF_measurable j)).const_mul _)).add (hb j)

theorem wall_measurable (δ e : ℝ) (S : Set ℕ) (M k : ℕ) : Measurable fun g => wall δ e S M g k := by
  unfold wall
  split_ifs
  · exact measurable_const.add (finCost_measurable δ e (b := fun _ => 0) (fun _ => measurable_const)
      0 M)
  · exact measurable_const

theorem pts_measurable {c : (ℕ → ℝ) → ℕ → ℕ → ℝ} (hc : ∀ i j, Measurable fun g => c g i j)
    (m : ℕ) : ∀ P : Finset ℕ, MeasurableSet {g | pts (c g) m = P} := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro P
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [pts_zero]; exact MeasurableSet.const _
    · have e : {g | pts (c g) m = P} = ⋃ i ∈ Finset.range m, ⋃ Q ∈ (Finset.range m).powerset,
          {g | prev (c g) m = i} ∩ ({g | pts (c g) i = Q} ∩ {_g | insert m Q = P}) := by
        ext g
        simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_range, exists_prop,
          Finset.mem_powerset]
        constructor
        · intro h
          have h1 := prev_lt (c g) hm
          refine ⟨_, h1, pts (c g) (prev (c g) m), fun k hk => ?_, rfl, rfl, ?_⟩
          · have := pts_le hk
            rw [Finset.mem_range]; omega
          · rw [← h, pts_pos _ hm]
        · rintro ⟨i, -, Q, -, h1, h2, h3⟩
          rw [pts_pos _ hm, h1, h2, h3]
      rw [e]
      refine Finset.measurableSet_biUnion _ fun i hi => Finset.measurableSet_biUnion _ fun Q _ => ?_
      exact (prev_measurable hc m (measurableSet_singleton i)).inter
        ((ih i (Finset.mem_range.1 hi) Q).inter (MeasurableSet.const _))

/-- Quantities that depend on the path and on the chain. -/
theorem of_pts_measurable {α : Type*} [MeasurableSpace α] {c : (ℕ → ℝ) → ℕ → ℕ → ℝ}
    (hc : ∀ i j, Measurable fun g => c g i j) (m : ℕ) {F : (ℕ → ℝ) → Finset ℕ → α}
    (hF : ∀ P, Measurable fun g => F g P) : Measurable fun g => F g (pts (c g) m) := by
  intro A hA
  have e : (fun g => F g (pts (c g) m)) ⁻¹' A = ⋃ P ∈ (Finset.range (m+1)).powerset,
      {g | pts (c g) m = P} ∩ (fun g => F g P) ⁻¹' A := by
    ext g
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_powerset, exists_prop,
      mem_preimage]
    constructor
    · intro h
      refine ⟨_, fun k hk => ?_, rfl, h⟩
      have := pts_le hk
      rw [Finset.mem_range]; omega
    · rintro ⟨P, -, h1, h2⟩
      rw [h1]; exact h2
  rw [e]
  exact Finset.measurableSet_biUnion _ fun P _ => (pts_measurable hc m P).inter (hF P hA)

theorem count_measurable (δ ρ d σ : ℝ) (P : Finset ℕ) :
    Measurable fun g => flatCount δ ρ d σ g P := by
  classical
  unfold flatCount
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun x _ =>
    Measurable.ite (cluster_measurable _ _ _ _ _ _ _) measurable_const measurable_const

theorem flatCount_measurable (δ e ρ d σ : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => flatCount δ ρ d σ g (pts (finCost δ e (wall δ e S M g) g) M) :=
  of_pts_measurable (finCost_measurable δ e (wall_measurable δ e S M)) M (count_measurable δ ρ d σ)

end OracleCount.PhiFinite
