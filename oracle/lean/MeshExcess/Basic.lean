module

public import SharpRisk.Model

/-! # The optimal chain of a cost, and sums along it

Everything here holds for an arbitrary cost c : ℕ → ℕ → ℝ. The lower bound may use all of it.

* `prev c m`: the least last knot before m that is optimal for `opt c m`. Going back with `prev`
  from m to 0 gives the optimal chain.
* `binSum c f m`: the sum of f i j over the bins (i,j) of the optimal chain from 0 to m.
* `knotSum c h m`: the sum of h i k j over its interior knots k with neighbours i and j.
* `binSum_self`, `opt_le_binSum`: the chain has cost `opt c m`, and gives a bound for other costs.
* `knot_opt`: dropping an interior knot does not lower the cost.
* `binSum_le_knotSum`, `knotSum_pair_le`: sums over bins against sums over knots.
* `sum_by_parts`: summation by parts along the chain.
* `knot_cases`: a sum over one given knot, and the change of the cost of a chain near this knot.
* `binSum_measurable`, `knotSum_measurable`: the sums are measurable if the costs are.

The proof that uses this is in `oracle/notes/wip/mesh-upper.md`, section 2. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {c : ℕ → ℕ → ℝ}

/-! ### The chain -/

open scoped Classical in
/-- The knot before m in the optimal chain. -/
def prev (c : ℕ → ℕ → ℝ) (m : ℕ) : ℕ :=
  if h : 0 < m then Nat.find (opt_eq c h) else 0

theorem prev_lt (c : ℕ → ℕ → ℝ) {m : ℕ} (h : 0 < m) : prev c m < m := by
  classical
  rw [prev, dite_eq_left h]
  exact (Nat.find_spec (opt_eq c h)).1

theorem opt_prev (c : ℕ → ℕ → ℝ) {m : ℕ} (h : 0 < m) :
    opt c m = opt c (prev c m) + c (prev c m) m := by
  classical
  rw [prev, dite_eq_left h]
  exact (Nat.find_spec (opt_eq c h)).2

/-- Induction along the chain. -/
theorem chain_ind (c : ℕ → ℕ → ℝ) {P : ℕ → Prop} (h0 : P 0)
    (hs : ∀ m, 0 < m → P (prev c m) → P m) (m : ℕ) : P m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact h0
    · exact hs m hm (ih _ (prev_lt c hm))

/-- Sum over the bins of the chain. -/
def binSum (c f : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  if _h : 0 < m then binSum c f (prev c m) + f (prev c m) m else 0
termination_by m
decreasing_by exact prev_lt c ‹_›

/-- Sum over the interior knots of the chain. -/
def knotSum (c : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  if _h : 0 < m then knotSum c h (prev c m) +
    (if 0 < prev c m then h (prev c (prev c m)) (prev c m) m else 0) else 0
termination_by m
decreasing_by exact prev_lt c ‹_›

theorem binSum_zero (c f : ℕ → ℕ → ℝ) : binSum c f 0 = 0 := by
  rw [binSum, dite_eq_right (lt_irrefl 0)]

theorem binSum_pos (c f : ℕ → ℕ → ℝ) {m : ℕ} (h : 0 < m) :
    binSum c f m = binSum c f (prev c m) + f (prev c m) m := by
  rw [binSum, dite_eq_left h]

theorem knotSum_zero (c : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℕ → ℝ) : knotSum c h 0 = 0 := by
  rw [knotSum, dite_eq_right (lt_irrefl 0)]

theorem knotSum_pos (c : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    knotSum c h m = knotSum c h (prev c m) +
      if 0 < prev c m then h (prev c (prev c m)) (prev c m) m else 0 := by
  rw [knotSum, dite_eq_left hm]

/-! ### Optimality -/

theorem binSum_self (c : ℕ → ℕ → ℝ) (m : ℕ) : binSum c c m = opt c m := by
  induction m using chain_ind c with
  | h0 => rw [binSum_zero, opt_zero]
  | hs m hm ih =>
  rw [binSum_pos c c hm, ih, ← opt_prev c hm]

/-- The chain of c gives an upper bound for every other cost. -/
theorem opt_le_binSum (c c' : ℕ → ℕ → ℝ) (m : ℕ) : opt c' m ≤ binSum c c' m := by
  induction m using chain_ind c with
  | h0 => rw [binSum_zero, opt_zero]
  | hs m hm ih =>
  rw [binSum_pos c c' hm]
  exact (opt_le c' (prev_lt c hm)).trans (by linarith)

/-- Dropping an interior knot does not lower the cost. -/
theorem knot_opt (c : ℕ → ℕ → ℝ) {m : ℕ} (hm : 0 < m) (hp : 0 < prev c m) :
    c (prev c (prev c m)) (prev c m) + c (prev c m) m ≤ c (prev c (prev c m)) m := by
  have h1 := opt_prev c hm
  have h2 := opt_prev c hp
  have h3 := opt_le c ((prev_lt c hp).trans (prev_lt c hm))
  linarith

/-! ### Linearity and monotonicity -/

theorem binSum_add (c f f' : ℕ → ℕ → ℝ) (m : ℕ) :
    binSum c (fun i j => f i j + f' i j) m = binSum c f m + binSum c f' m := by
  induction m using chain_ind c with
  | h0 => simp only [binSum_zero, add_zero]
  | hs m hm ih =>
  rw [binSum_pos _ _ hm, binSum_pos _ f hm, binSum_pos _ f' hm, ih]; ring

theorem binSum_mul (c f : ℕ → ℕ → ℝ) (r : ℝ) (m : ℕ) :
    binSum c (fun i j => r * f i j) m = r * binSum c f m := by
  induction m using chain_ind c with
  | h0 => simp only [binSum_zero, mul_zero]
  | hs m hm ih =>
  rw [binSum_pos _ _ hm, binSum_pos _ f hm, ih]; ring

theorem knotSum_add (c : ℕ → ℕ → ℝ) (h h' : ℕ → ℕ → ℕ → ℝ) (m : ℕ) :
    knotSum c (fun i k j => h i k j + h' i k j) m = knotSum c h m + knotSum c h' m := by
  induction m using chain_ind c with
  | h0 => simp only [knotSum_zero, add_zero]
  | hs m hm ih =>
  rw [knotSum_pos _ _ hm, knotSum_pos _ h hm, knotSum_pos _ h' hm, ih]
  split_ifs <;> ring

theorem knotSum_mul (c : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℕ → ℝ) (r : ℝ) (m : ℕ) :
    knotSum c (fun i k j => r * h i k j) m = r * knotSum c h m := by
  induction m using chain_ind c with
  | h0 => simp only [knotSum_zero, mul_zero]
  | hs m hm ih =>
  rw [knotSum_pos _ _ hm, knotSum_pos _ h hm, ih]
  split_ifs <;> ring

theorem knotSum_sum {ι : Type*} (s : Finset ι) (c : ℕ → ℕ → ℝ) (h : ι → ℕ → ℕ → ℕ → ℝ) (m : ℕ) :
    knotSum c (fun i k j => ∑ t ∈ s, h t i k j) m = ∑ t ∈ s, knotSum c (h t) m := by
  induction m using chain_ind c with
  | h0 => simp only [knotSum_zero, Finset.sum_const_zero]
  | hs m hm ih =>
  simp only [knotSum_pos c _ hm, Finset.sum_add_distrib]
  rw [ih]
  split_ifs <;> simp

/-- Only bins of the chain matter. -/
theorem binSum_mono' {f f' : ℕ → ℕ → ℝ} {m : ℕ}
    (h : ∀ j, 0 < j → j ≤ m → f (prev c j) j ≤ f' (prev c j) j) :
    binSum c f m ≤ binSum c f' m := by
  revert h
  induction m using chain_ind c with
  | h0 => intro _; simp only [binSum_zero, le_refl]
  | hs m hm ih =>
  intro h
  rw [binSum_pos _ f hm, binSum_pos _ f' hm]
  exact add_le_add (ih fun j h1 h2 => h j h1 (h2.trans (prev_lt c hm).le)) (h m hm le_rfl)

theorem binSum_mono {f f' : ℕ → ℕ → ℝ} {m : ℕ} (h : ∀ i j, i < j → j ≤ m → f i j ≤ f' i j) :
    binSum c f m ≤ binSum c f' m := binSum_mono' fun j h1 h2 => h _ j (prev_lt c h1) h2

theorem binSum_congr {f f' : ℕ → ℕ → ℝ} {m : ℕ} (h : ∀ i j, i < j → j ≤ m → f i j = f' i j) :
    binSum c f m = binSum c f' m :=
  le_antisymm (binSum_mono fun i j h1 h2 => (h i j h1 h2).le)
    (binSum_mono fun i j h1 h2 => (h i j h1 h2).ge)

theorem binSum_nonneg {f : ℕ → ℕ → ℝ} {m : ℕ} (h : ∀ i j, i < j → j ≤ m → 0 ≤ f i j) :
    0 ≤ binSum c f m := by
  have h1 := binSum_mul c f 0 m
  rw [zero_mul] at h1
  rw [← h1]
  exact binSum_mono fun i j h2 h3 => by rw [zero_mul]; exact h i j h2 h3

/-- Only knots of the chain matter. For them the inequality of `knot_opt` holds. -/
theorem knotSum_mono' {h h' : ℕ → ℕ → ℕ → ℝ} {m : ℕ}
    (H : ∀ i k j, i < k → k < j → j ≤ m → c i k + c k j ≤ c i j → h i k j ≤ h' i k j) :
    knotSum c h m ≤ knotSum c h' m := by
  revert H
  induction m using chain_ind c with
  | h0 => intro _; simp only [knotSum_zero, le_refl]
  | hs m hm ih =>
  intro H
  rw [knotSum_pos _ h hm, knotSum_pos _ h' hm]
  refine add_le_add (ih fun i k j h1 h2 h3 => H i k j h1 h2 (h3.trans (prev_lt c hm).le)) ?_
  split_ifs with hp
  · exact H _ _ m (prev_lt c hp) (prev_lt c hm) le_rfl (knot_opt c hm hp)
  · exact le_rfl

theorem knotSum_mono {h h' : ℕ → ℕ → ℕ → ℝ} {m : ℕ}
    (H : ∀ i k j, i < k → k < j → j ≤ m → h i k j ≤ h' i k j) :
    knotSum c h m ≤ knotSum c h' m := knotSum_mono' fun i k j h1 h2 h3 _ => H i k j h1 h2 h3

theorem knotSum_congr {h h' : ℕ → ℕ → ℕ → ℝ} {m : ℕ}
    (H : ∀ i k j, i < k → k < j → j ≤ m → h i k j = h' i k j) :
    knotSum c h m = knotSum c h' m :=
  le_antisymm (knotSum_mono fun i k j h1 h2 h3 => (H i k j h1 h2 h3).le)
    (knotSum_mono fun i k j h1 h2 h3 => (H i k j h1 h2 h3).ge)

theorem knotSum_nonneg {h : ℕ → ℕ → ℕ → ℝ} {m : ℕ}
    (H : ∀ i k j, i < k → k < j → j ≤ m → 0 ≤ h i k j) : 0 ≤ knotSum c h m := by
  have h1 := knotSum_mul c h 0 m
  rw [zero_mul] at h1
  rw [← h1]
  exact knotSum_mono fun i k j h2 h3 h4 => by rw [zero_mul]; exact H i k j h2 h3 h4

/-! ### Bins against knots -/

theorem binSum_telescope (c : ℕ → ℕ → ℝ) (F : ℕ → ℝ) (m : ℕ) :
    binSum c (fun i j => F j - F i) m = F m - F 0 := by
  induction m using chain_ind c with
  | h0 => simp only [binSum_zero, sub_self]
  | hs m hm ih =>
  rw [binSum_pos _ _ hm, ih]; ring

/-- If there is an interior knot, every bin has one at an end. -/
theorem binSum_le_knotSum {f : ℕ → ℕ → ℝ} {m : ℕ} (h0 : 0 < m)
    (hf : ∀ i j, i < j → j ≤ m → 0 ≤ f i j) :
    binSum c f m ≤ knotSum c (fun i k j => f i k + f k j) m +
      if prev c m = 0 then f 0 m else 0 := by
  revert hf h0
  induction m using chain_ind c with
  | h0 => exact fun h => absurd h (lt_irrefl 0)
  | hs m hm ih =>
  intro _ hf
  rw [binSum_pos _ _ hm, knotSum_pos _ _ hm]
  rcases Nat.eq_zero_or_pos (prev c m) with hp | hp
  · rw [hp, binSum_zero, knotSum_zero, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]; linarith
  · have h1 := ih hp fun i j h1 h2 => hf i j h1 (h2.trans (prev_lt c hm).le)
    have h2 := hf _ _ (prev_lt c hp) (prev_lt c hm).le
    rw [ite_eq_left hp, ite_eq_right hp.ne']
    split_ifs at h1 with h3
    · rw [h3] at h2 ⊢; linarith
    · linarith

/-- Every bin has at most two interior knots at its ends. -/
theorem knotSum_pair_le {f : ℕ → ℕ → ℝ} {m : ℕ} (hf : ∀ i j, i < j → j ≤ m → 0 ≤ f i j) :
    knotSum c (fun i k j => f i k + f k j) m ≤ 2 * binSum c f m := by
  have key : 0 < m → knotSum c (fun i k j => f i k + f k j) m + f (prev c m) m ≤
      2 * binSum c f m := by
    revert hf
    induction m using chain_ind c with
    | h0 => exact fun _ h => absurd h (lt_irrefl 0)
    | hs m hm ih =>
    intro hf _
    rw [knotSum_pos _ _ hm, binSum_pos _ _ hm]
    have h1 := hf _ m (prev_lt c hm) le_rfl
    split_ifs with hp
    · have h2 := ih (fun i j h1 h2 => hf i j h1 (h2.trans (prev_lt c hm).le)) hp
      linarith
    · have h0 : prev c m = 0 := by omega
      rw [h0] at h1 ⊢
      rw [knotSum_zero, binSum_zero]; linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [knotSum_zero, binSum_zero, mul_zero]
  · linarith [key hm, hf _ m (prev_lt c hm) le_rfl]

/-- Summation by parts. The numbers x are 0 at both ends of the chain. -/
theorem sum_by_parts (c s : ℕ → ℕ → ℝ) (x : ℕ → ℝ) {m : ℕ} (h0 : x 0 = 0) (hm : x m = 0) :
    binSum c (fun i j => s i j * (x j - x i)) m =
      -knotSum c (fun i k j => (s k j - s i k) * x k) m := by
  have key : binSum c (fun i j => s i j * (x j - x i)) m +
      knotSum c (fun i k j => (s k j - s i k) * x k) m = s (prev c m) m * x m := by
    clear hm
    induction m using chain_ind c with
  | h0 => rw [binSum_zero, knotSum_zero, h0]; ring
  | hs m hm ih =>
    rw [knotSum_pos _ _ hm, binSum_pos _ _ hm]
    split_ifs with hp
    · linear_combination ih
    · have h1 : prev c m = 0 := by omega
      rw [h1, knotSum_zero, binSum_zero, h0]; ring
  rw [hm, mul_zero] at key
  linarith

/-- A sum over the ends of the bins. -/
theorem binSum_ends (c w : ℕ → ℕ → ℝ) (y : ℕ → ℝ) {m : ℕ} (h0 : y 0 = 0) (hm : y m = 0) :
    binSum c (fun i j => w i j * (y i + y j)) m =
      knotSum c (fun i k j => y k * (w i k + w k j)) m := by
  have key : binSum c (fun i j => w i j * (y i + y j)) m =
      knotSum c (fun i k j => y k * (w i k + w k j)) m + w (prev c m) m * y m := by
    clear hm
    induction m using chain_ind c with
  | h0 => rw [binSum_zero, knotSum_zero, h0]; ring
  | hs m hm ih =>
    rw [knotSum_pos _ _ hm, binSum_pos _ _ hm]
    split_ifs with hp
    · linear_combination ih
    · have h1 : prev c m = 0 := by omega
      rw [h1, knotSum_zero, binSum_zero, h0]; ring
  rw [key, hm, mul_zero, add_zero]

/-- The two bins at the interior knots have total length at most 2m. -/
theorem knotSum_length (c : ℕ → ℕ → ℝ) (m : ℕ) :
    knotSum c (fun i _ j => (j:ℝ) - i) m ≤ 2 * m := by
  have h1 := knotSum_pair_le (c := c) (f := fun i j => (j:ℝ) - i) (m := m)
    fun i j h _ => sub_nonneg.2 (Nat.cast_le.2 h.le)
  have h2 := binSum_telescope c (fun j => (j:ℝ)) m
  simp only [Nat.cast_zero, sub_zero] at h2
  rw [h2] at h1
  exact (knotSum_congr fun i k j _ _ _ => by ring).trans_le h1

/-! ### One knot -/

theorem knotSum_zero_of {h : ℕ → ℕ → ℕ → ℝ} {m : ℕ}
    (H : ∀ i k j, i < k → k < j → j ≤ m → h i k j = 0) : knotSum c h m = 0 := by
  have h1 := knotSum_mul c h 0 m
  rw [zero_mul] at h1
  rw [← h1]
  exact knotSum_congr fun i k j h2 h3 h4 => by rw [zero_mul]; exact H i k j h2 h3 h4

/-- Either q is no interior knot, or it has neighbours i and j. In the second case a sum over the
knot q is one term, and two costs that agree outside (i,j) differ along the chain by the two bins
at q. -/
theorem knot_cases (c : ℕ → ℕ → ℝ) (q m : ℕ) :
    (∀ h : ℕ → ℕ → ℕ → ℝ, knotSum c (fun i k j => if k = q then h i k j else 0) m = 0) ∨
    ∃ i j, i < q ∧ q < j ∧ j ≤ m ∧ c i q + c q j ≤ c i j ∧
      (∀ h : ℕ → ℕ → ℕ → ℝ, knotSum c (fun i k j => if k = q then h i k j else 0) m = h i q j) ∧
      ∀ f f' : ℕ → ℕ → ℝ, (∀ a b, a < b → b ≤ m → (b ≤ i ∨ j ≤ a) → f a b = f' a b) →
        binSum c f m - binSum c f' m = (f i q - f' i q) + (f q j - f' q j) := by
  induction m using chain_ind c with
  | h0 => exact Or.inl fun h => knotSum_zero _ _
  | hs m hm ih =>
  have hl := prev_lt c hm
  by_cases hq : prev c m = q
  · rcases Nat.eq_zero_or_pos q with h0 | h0
    · left; intro h
      rw [knotSum_pos _ _ hm, hq, h0, knotSum_zero, ite_eq_right (lt_irrefl 0), add_zero]
    right
    have hp : 0 < prev c m := hq ▸ h0
    have h1 := knot_opt c hm hp
    rw [hq] at h1 hl
    have h2 := prev_lt c h0
    refine ⟨prev c q, m, h2, hl, le_rfl, h1, fun h => ?_, fun f f' hf => ?_⟩
    · rw [knotSum_pos _ _ hm, hq, ite_eq_left h0, ite_eq_left rfl,
        knotSum_zero_of fun i k j _ h4 h5 => ite_eq_right (by omega), zero_add]
    · rw [binSum_pos _ f hm, binSum_pos _ f' hm, hq, binSum_pos _ f h0, binSum_pos _ f' h0,
        binSum_congr (c := c) (f := f) (f' := f') (m := prev c q)
          fun a b h3 h4 => hf a b h3 (by omega) (Or.inl h4)]
      ring
  · rcases ih with ih | ⟨i, j, h1, h2, h3, h4, h5, h6⟩
    · left; intro h
      rw [knotSum_pos _ _ hm, ih h, ite_eq_right hq, ite_self, add_zero]
    · right
      refine ⟨i, j, h1, h2, h3.trans hl.le, h4, fun h => ?_, fun f f' hf => ?_⟩
      · rw [knotSum_pos _ _ hm, h5 h, ite_eq_right hq, ite_self, add_zero]
      · have h7 := h6 f f' fun a b h8 h9 h10 => hf a b h8 (h9.trans hl.le) h10
        rw [binSum_pos _ f hm, binSum_pos _ f' hm, hf _ m hl le_rfl (Or.inr h3)]
        linarith

/-! ### Measurability -/

section Meas
variable {E : Type*} [MeasurableSpace E]

theorem prev_measurable {c : E → ℕ → ℕ → ℝ} (hc : ∀ i j, Measurable fun x => c x i j) (m : ℕ) :
    Measurable fun x => prev (c x) m := by
  classical
  by_cases h : 0 < m
  · simp only [prev, dite_eq_left h]
    refine measurable_find _ fun k => ?_
    by_cases hk : k < m
    · simp only [hk, true_and]
      exact measurableSet_eq_fun (opt_measurable hc m) ((opt_measurable hc k).add (hc k m))
    · simp [hk]
  · simp only [prev, dite_eq_right h]; exact measurable_const

theorem measurable_index {N : E → ℕ} (hN : Measurable N) {m : ℕ} (hm : ∀ x, N x < m)
    {F : E → ℕ → ℝ} (hF : ∀ i < m, Measurable fun x => F x i) : Measurable fun x => F x (N x) := by
  have e : (fun x => F x (N x)) = fun x => ∑ i ∈ Finset.range m, if N x = i then F x i else 0 := by
    funext x
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hm x))]
  rw [e]
  refine Finset.measurable_sum _ fun i hi => ?_
  exact Measurable.ite (hN (measurableSet_singleton i)) (hF i (Finset.mem_range.1 hi))
    measurable_const

theorem binSum_measurable {c f : E → ℕ → ℕ → ℝ} (hc : ∀ i j, Measurable fun x => c x i j)
    (hf : ∀ i j, Measurable fun x => f x i j) (m : ℕ) :
    Measurable fun x => binSum (c x) (f x) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [binSum_zero]; exact measurable_const
    simp only [binSum_pos _ _ hm]
    exact measurable_index (F := fun x i => binSum (c x) (f x) i + f x i m) (prev_measurable hc m)
      (fun x => prev_lt (c x) hm) fun i hi => (ih i hi).add (hf i m)

theorem knotSum_measurable {c : E → ℕ → ℕ → ℝ} {h : E → ℕ → ℕ → ℕ → ℝ}
    (hc : ∀ i j, Measurable fun x => c x i j) (hh : ∀ i k j, Measurable fun x => h x i k j)
    (m : ℕ) : Measurable fun x => knotSum (c x) (h x) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [knotSum_zero]; exact measurable_const
    simp only [knotSum_pos _ _ hm]
    refine measurable_index (F := fun x k => knotSum (c x) (h x) k +
      if 0 < k then h x (prev (c x) k) k m else 0) (prev_measurable hc m)
      (fun x => prev_lt (c x) hm) fun k hk => (ih k hk).add ?_
    split_ifs with h0
    · exact measurable_index (F := fun x i => h x i k m) (prev_measurable hc k)
        (fun x => prev_lt (c x) h0) fun i _ => hh i k m
    · exact measurable_const

end Meas

end OracleCount.MeshExcess
