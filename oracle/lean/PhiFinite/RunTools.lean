module

public import PhiFinite.KinkDefs

/-! # Runs of short bins

Part D of stage 5 in `oracle/notes/phi-law-finite.md`: neighbours, runs, spaced points, and the
measurability of the sums over the chain. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {c : ℕ → ℕ → ℝ} {δ e ρ d σ Y : ℝ} {b : ℕ → ℝ} {g : ℕ → ℝ} {P : Finset ℕ}

/-! ### Neighbours -/

theorem Next.left_eq {i i' p : ℕ} (h : Next P i p) (h' : Next P i' p) : i = i' := by
  have h1 := h.2.2.2 i' h'.1
  have h2 := h'.2.2.2 i h.1
  have h3 := h.2.2.1
  have h4 := h'.2.2.1
  omega

theorem Next.right_eq {p j j' : ℕ} (h : Next P p j) (h' : Next P p j') : j = j' := by
  have h1 := h.2.2.2 j' h'.2.1
  have h2 := h'.2.2.2 j h.2.1
  have h3 := h.2.2.1
  have h4 := h'.2.2.1
  omega

/-- The left neighbour of a point of P that is not the first one. -/
theorem exists_left {p k : ℕ} (hp : p ∈ P) (hk : k ∈ P) (h : k < p) : ∃ i, k ≤ i ∧ Next P i p := by
  have hne : (P.filter (· < p)).Nonempty := ⟨k, Finset.mem_filter.2 ⟨hk, h⟩⟩
  have h1 := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  refine ⟨_, Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hk, h⟩), h1.1, hp, h1.2, fun l hl => ?_⟩
  by_cases hlp : l < p
  · exact .inl (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hl, hlp⟩))
  · exact .inr (not_lt.1 hlp)

/-- The right neighbour of a point of P that is not the last one. -/
theorem exists_right {p k : ℕ} (hp : p ∈ P) (hk : k ∈ P) (h : p < k) : ∃ j, j ≤ k ∧ Next P p j := by
  have hne : (P.filter (p < ·)).Nonempty := ⟨k, Finset.mem_filter.2 ⟨hk, h⟩⟩
  have h1 := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  refine ⟨_, Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hk, h⟩), hp, h1.1, h1.2, fun l hl => ?_⟩
  by_cases hlp : p < l
  · exact .inr (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hl, hlp⟩))
  · exact .inl (not_lt.1 hlp)

/-! ### Runs -/

theorem zero_mem_pts (c : ℕ → ℕ → ℝ) (m : ℕ) : 0 ∈ pts c m := by
  induction m using chain_ind c with
  | h0 => rw [pts_zero]; simp
  | hs m hm ih => rw [pts_pos c hm]; exact Finset.mem_insert_of_mem ih

/-- The run on the left of a point p: it begins at 0 or behind a bin of length at least ρ. -/
theorem run_left (δ ρ : ℝ) (c : ℕ → ℕ → ℝ) {M p : ℕ} (hp : p ∈ pts c M) :
    ∃ a ∈ pts c M, a ≤ p ∧
      (∀ x y, Next (pts c M) x y → a ≤ x → y ≤ p → δ * ((y:ℝ) - x) < ρ) ∧
      (a = 0 ∨ ∃ i, Next (pts c M) i a ∧ ρ ≤ δ * ((a:ℝ) - i)) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  rcases Nat.eq_zero_or_pos p with rfl | h0
  · refine ⟨0, hp, le_rfl, fun x y h h1 h2 => ?_, .inl rfl⟩
    have := h.2.2.1; omega
  obtain ⟨i, -, hi⟩ := exists_left hp (zero_mem_pts c M) h0
  by_cases hL : ρ ≤ δ * ((p:ℝ) - i)
  · refine ⟨p, hp, le_rfl, fun x y h h1 h2 => ?_, .inr ⟨i, hi, hL⟩⟩
    have := h.2.2.1; omega
  obtain ⟨a, ha, hai, h1, h2⟩ := ih i hi.2.2.1 hi.1
  refine ⟨a, ha, hai.trans hi.2.2.1.le, fun x y h h3 h4 => ?_, h2⟩
  rcases h4.eq_or_lt with rfl | h4
  · rw [h.left_eq hi]; exact not_le.1 hL
  · exact h1 x y h h3 ((hi.2.2.2 y h.2.1).resolve_right (by omega))

/-- The run on the right of a point p. -/
theorem run_right (δ ρ : ℝ) (c : ℕ → ℕ → ℝ) {M p : ℕ} (hp : p ∈ pts c M) :
    ∃ a ∈ pts c M, p ≤ a ∧
      (∀ x y, Next (pts c M) x y → p ≤ x → y ≤ a → δ * ((y:ℝ) - x) < ρ) ∧
      (a = M ∨ ∃ j, Next (pts c M) a j ∧ ρ ≤ δ * ((j:ℝ) - a)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = M - p := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  have hpM := pts_le hp
  rcases hpM.eq_or_lt with rfl | h0
  · refine ⟨p, hp, le_rfl, fun x y h h1 h2 => ?_, .inl rfl⟩
    have := h.2.2.1; omega
  obtain ⟨j, hjM, hj⟩ := exists_right hp (pts_self c M) h0
  by_cases hL : ρ ≤ δ * ((j:ℝ) - p)
  · refine ⟨p, hp, le_rfl, fun x y h h1 h2 => ?_, .inr ⟨j, hj, hL⟩⟩
    have := h.2.2.1; omega
  have hpj := hj.2.2.1
  obtain ⟨a, ha, hai, h1, h2⟩ := ih (M - j) (by omega) hj.2.1 rfl
  refine ⟨a, ha, hpj.le.trans hai, fun x y h h3 h4 => ?_, h2⟩
  rcases h3.eq_or_lt with rfl | h3
  · rw [h.right_eq hj]; exact not_le.1 hL
  · exact h1 x y h ((hj.2.2.2 x h.1).resolve_left (by omega)) h4

/-! ### Spaced points -/

/-- Points at distance at least ρ in an interval of length L. -/
theorem spaced_card {A : Finset ℕ} {x L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (h : ∀ p ∈ A, x ≤ δ * p ∧ δ * p ≤ x + L)
    (hs : ∀ p ∈ A, ∀ q ∈ A, p < q → ρ ≤ δ * ((q:ℝ) - p)) : (A.card:ℝ) ≤ L / ρ + 1 := by
  have h1 : A.card ≤ (Finset.range (⌊L/ρ⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⌊(δ*p - x)/ρ⌋₊) (fun p hp => ?_) ?_
    · have := h p hp
      rw [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (by gcongr; linarith)
    · have key : ∀ p ∈ A, ∀ q ∈ A, p < q → ⌊(δ*p - x)/ρ⌋₊ < ⌊(δ*q - x)/ρ⌋₊ := by
        intro p hp q hq hpq
        have h2 := hs p hp q hq hpq
        have h3 := h p hp
        have h4 : (δ*p - x)/ρ + 1 ≤ (δ*q - x)/ρ := by
          rw [div_add_one hρ.ne']; gcongr; linarith
        have h5 : 0 ≤ (δ*p - x)/ρ := div_nonneg (by linarith) hρ.le
        calc _ < ⌊(δ*p - x)/ρ⌋₊ + 1 := Nat.lt_succ_self _
          _ = ⌊(δ*p - x)/ρ + 1⌋₊ := (Nat.floor_add_one h5).symm
          _ ≤ _ := Nat.floor_le_floor h4
      intro p hp q hq hpq
      rcases lt_trichotomy p q with h2 | h2 | h2
      · exact absurd hpq (key p hp q hq h2).ne
      · exact h2
      · exact absurd hpq (key q hq p hp h2).ne'
  rw [Finset.card_range] at h1
  calc (A.card:ℝ) ≤ ((⌊L/ρ⌋₊ + 1 : ℕ):ℝ) := by exact_mod_cast h1
    _ ≤ _ := by push_cast; gcongr; exact Nat.floor_le (by positivity)

/-! ### The sums -/

theorem kink_term_nonneg (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) :
    0 ≤ |MeshExcess.slope g p j - MeshExcess.slope g i p| / √δ := by positivity

theorem kinkSum_mono {Q Q' : ℕ → ℕ → ℕ → Prop} (h : ∀ i p j, Q i p j → Q' i p j) :
    kinkSum δ g P Q ≤ kinkSum δ g P Q' := by
  classical
  unfold kinkSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => by positivity
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, h _ _ _ hx.2.2.2⟩

/-- The sum is monotone in ρ. So Corollary 10 holds for all smaller ρ₀ with the same δ₀. -/
theorem shortKink_mono {δ ρ ρ' : ℝ} (h : ρ ≤ ρ') (g : ℕ → ℝ) (P : Finset ℕ) :
    shortKink δ ρ g P ≤ shortKink δ ρ' g P :=
  kinkSum_mono fun _ _ _ => Or.imp (·.trans_le h) (·.trans_le h)

theorem shortKink_measurable (δ e ρ : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => shortKink δ ρ g (pts (finCost δ e (wall δ e S M g) g) M) := by
  refine of_pts_measurable (F := fun g P => shortKink δ ρ g P)
    (finCost_measurable δ e (wall_measurable δ e S M)) M fun P => ?_
  unfold shortKink kinkSum
  exact Finset.measurable_fun_sum _ fun x _ =>
    (((slope_measurable _ _).sub (slope_measurable _ _)).norm).div_const _

theorem shortLen_measurable (δ e ρ : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => shortLen δ ρ (pts (finCost δ e (wall δ e S M g) g) M) :=
  of_pts_measurable (F := fun _ P => shortLen δ ρ P)
    (finCost_measurable δ e (wall_measurable δ e S M)) M fun _ => measurable_const

theorem pairCount_mono {d d' : ℝ} (h : d ≤ d') (δ ρ : ℝ) (P : Finset ℕ) :
    pairCount δ ρ d P ≤ pairCount δ ρ d' P := by
  classical
  unfold pairCount
  refine Finset.card_le_card fun x hx => ?_
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1.trans h, hx.2.2.2.2⟩

theorem pairCount_measurable (δ e ρ d : ℝ) (S : Set ℕ) (M : ℕ) :
    Measurable fun g => pairCount δ ρ d (pts (finCost δ e (wall δ e S M g) g) M) :=
  of_pts_measurable (F := fun _ P => pairCount δ ρ d P)
    (finCost_measurable δ e (wall_measurable δ e S M)) M fun _ => measurable_const

end OracleCount.PhiFinite
