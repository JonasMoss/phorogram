module

public import SharpCount.Chains

/-! # Costs of partitions of a mesh with small gaps

The mesh p has gaps between 0 and μ. The gaps need not be equal. W is the height of the path at the
mesh points. A bin from i to j costs (p j - p i)³/12 + (W j - W i)²/(p j - p i).

* `Shape`, `Good`: the event A_e of `oracle/notes/wip/mesh-lower.md`. The path has a peak at e,
  with a sharp edge and low flat sides.
* `Has S a b K`: some partition of the cells from a to b has no knot in S and costs at most K.
* `flat_has`: a flat piece of the path has a cheap partition.
* `Least`, `Least.le_has`: a least partition without knots in S is least between any two knots. -/

open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpCount.Mesh

/-- A mesh with gaps in (0,μ]. A finite mesh can be continued. -/
structure IsMesh (p : ℕ → ℝ) (μ : ℝ) : Prop where
  lt : ∀ l, p l < p (l+1)
  gap : ∀ l, p (l+1) - p l ≤ μ

/-- Cost of a bin. -/
def binCost (p W : ℕ → ℝ) (i j : ℕ) : ℝ := (p j - p i)^3/12 + (W j - W i)^2/(p j - p i)

/-- Cost c i j, put on the first cell of the bin. -/
def onCell (c : ℕ → ℕ → ℝ) (i j x : ℕ) : ℝ := if x = i then c i j else 0

theorem step_onCell (c : ℕ → ℕ → ℝ) {i j : ℕ} (h : i < j) : stepOf (onCell c) i j = c i j := by
  rw [stepOf, Finset.sum_eq_single_of_mem i (Finset.left_mem_Ico.2 h)]
  · simp [onCell]
  · intro x _ hx; simp [onCell, hx]

/-- Total cost of the bins of π between a and b. -/
abbrev total (p W : ℕ → ℝ) (π : Finset ℕ) (a b : ℕ) : ℝ := tot (onCell (binCost p W)) π a b

/-- Height y at distance d from the peak. The first step has variance r. -/
def Shape (r d y : ℝ) : Prop :=
  (d ≤ 1/1000 → √r/2 + 40*d ≤ y) ∧ (1/1000 < d → d < 1 - 1/1000 → 5 ≤ y) ∧
  (1 - 1/1000 ≤ d → d ≤ 1 → -(1/5) - 1/10^6 ≤ y) ∧
  (1 ≤ d → |y + 1/5| ≤ 1/10^6 + max (d - 20) 0)

/-- The event A_e: there is a peak at e. -/
def Good (p W : ℕ → ℝ) (M e : ℕ) : Prop :=
  W (e+1) - W e ≤ 2 * √(p (e+1) - p e) ∧
  ∀ l ≤ M, l ≠ e → Shape (p (e+1) - p e) |p l - p e| (W l - W e)

/-- Interior mesh points with equal gaps on both sides, not close to the ends. -/
structure IsCentre (p : ℕ → ℝ) (M e : ℕ) : Prop where
  pos : 0 < e
  lt : e < M
  eq : p (e+1) - p e = p e - p (e-1)
  left : 20 ≤ p e - p 0
  right : 20 ≤ p M - p e

variable {p W : ℕ → ℝ} {μ : ℝ} {π σ : Finset ℕ} {S : Set ℕ} {a b c M : ℕ} {K K' : ℝ}

theorem IsMesh.mono (h : IsMesh p μ) : StrictMono p := strictMono_nat_of_lt_succ h.lt

/-- The mesh point just before a level z. -/
theorem IsMesh.cross (_h : IsMesh p μ) {z : ℝ} {M : ℕ} (h0 : p 0 ≤ z) (h1 : z < p M) :
    ∃ a < M, p a ≤ z ∧ z < p (a+1) := by
  induction M with
  | zero => linarith
  | succ M ih =>
    by_cases h2 : z < p M
    · obtain ⟨a, h3, h4⟩ := ih h2; exact ⟨a, by omega, h4⟩
    · exact ⟨M, by omega, not_lt.1 h2, h1⟩

/-- The mesh point just before a level z, with the strict sign on the other side. -/
theorem IsMesh.cross' (_h : IsMesh p μ) {z : ℝ} {M : ℕ} (h0 : p 0 < z) (h1 : z ≤ p M) :
    ∃ a < M, p a < z ∧ z ≤ p (a+1) := by
  induction M with
  | zero => linarith
  | succ M ih =>
    by_cases h2 : z ≤ p M
    · obtain ⟨a, h3, h4⟩ := ih h2; exact ⟨a, by omega, h4⟩
    · exact ⟨M, by omega, not_le.1 h2, h1⟩

theorem binCost_nonneg (h : IsMesh p μ) {i j : ℕ} (hij : i ≤ j) : 0 ≤ binCost p W i j := by
  have : 0 ≤ p j - p i := sub_nonneg.2 (h.mono.monotone hij)
  unfold binCost; positivity

theorem total_bin (ha : a ∈ π) (hb : b ∈ π) (hab : a < b) (h : ∀ k ∈ π, a < k → b ≤ k) :
    total p W π a b = binCost p W a b := by
  rw [total, tot_bin ha hb h, step_onCell _ hab]

theorem total_add (π : Finset ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    total p W π a c = total p W π a b + total p W π b c := tot_add _ π h1 h2

/-- Cauchy's inequality for two terms. -/
theorem add_sq_div_le {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (x + y)^2/(a + b) ≤ x^2/a + y^2/b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x*b - y*a)]

/-- Squares of a partition, by Cauchy's inequality. -/
theorem total_ge_sq (h : IsMesh p μ) (ha : a ∈ π) (hb : b ∈ π) (hab : a ≤ b) :
    (W b - W a)^2/(p b - p a) ≤ total p W π a b := by
  refine chain_induct (P := fun b => (W b - W a)^2/(p b - p a) ≤ total p W π a b) ha
    (by simp [total, tot_self]) (fun s e hs he h1 h2 h3 ih => ?_) b hb hab
  have hse : 0 < p e - p s := sub_pos.2 (h.mono h2)
  rw [total_add π h1 h2.le, total_bin hs he h2 h3]
  have h4 : (W e - W s)^2/(p e - p s) ≤ binCost p W s e := by
    have : 0 ≤ (p e - p s)^3/12 := by positivity
    unfold binCost; linarith
  rcases h1.eq_or_lt with rfl | h1
  · simpa [total, tot_self] using h4
  · have has : 0 < p s - p a := sub_pos.2 (h.mono h1)
    refine le_trans ?_ (add_le_add ih h4)
    rw [show p e - p a = (p s - p a) + (p e - p s) by ring,
      show W e - W a = (W s - W a) + (W e - W s) by ring]
    exact add_sq_div_le has hse

theorem total_nonneg (h : IsMesh p μ) (ha : a ∈ π) (hb : b ∈ π) (hab : a ≤ b) :
    0 ≤ total p W π a b :=
  le_trans (div_nonneg (sq_nonneg _) (sub_nonneg.2 (h.mono.monotone hab)))
    (total_ge_sq h ha hb hab)

/-! ### Cheap partitions -/

/-- Some partition from a to b has no knot in S and costs at most K. -/
def Has (p W : ℕ → ℝ) (S : Set ℕ) (a b : ℕ) (K : ℝ) : Prop :=
  ∃ σ : Finset ℕ, a ∈ σ ∧ b ∈ σ ∧ (∀ k ∈ σ, a ≤ k ∧ k ≤ b ∧ k ∉ S) ∧ total p W σ a b ≤ K

theorem Has.mono (h : Has p W S a b K) (hK : K ≤ K') : Has p W S a b K' := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h; exact ⟨σ, h1, h2, h3, h4.trans hK⟩

theorem Has.bin (hab : a < b) (ha : a ∉ S) (hb : b ∉ S) (hK : binCost p W a b ≤ K) :
    Has p W S a b K := by
  refine ⟨{a, b}, by simp, by simp, fun k hk => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨le_rfl, hab.le, ha⟩
    · exact ⟨hab.le, le_rfl, hb⟩
  · rwa [total_bin (by simp) (by simp) hab]
    intro k hk h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega

theorem Has.join (hab : a ≤ b) (hbc : b ≤ c) (h : Has p W S a b K) (h' : Has p W S b c K') :
    Has p W S a c (K + K') := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h
  obtain ⟨σ', h1', h2', h3', h4'⟩ := h'
  refine ⟨σ ∪ σ', by simp [h1], by simp [h2'], fun k hk => ?_, ?_⟩
  · rcases Finset.mem_union.1 hk with hk | hk
    · have := h3 k hk; exact ⟨this.1, this.2.1.trans hbc, this.2.2⟩
    · have := h3' k hk; exact ⟨hab.trans this.1, this.2.1, this.2.2⟩
  · rw [total_add _ hab hbc]
    refine add_le_add (le_trans (le_of_eq ?_) h4) (le_trans (le_of_eq ?_) h4')
    · refine (tot_congr h1 h2 (fun k _ hk => ?_) hab).symm
      rw [Finset.mem_union]
      refine ⟨.inl, fun h => h.elim id fun h => ?_⟩
      rwa [le_antisymm hk (h3' k h).1]
    · refine (tot_congr h1' h2' (fun k hk _ => ?_) hbc).symm
      rw [Finset.mem_union]
      refine ⟨.inr, fun h => h.elim (fun h => ?_) id⟩
      rwa [le_antisymm (h3 k h).2.1 hk]

theorem flat_one (h : IsMesh p μ) {z : ℝ} (hab : 1/200 ≤ p b - p a) (h1 : p b - p a < 3/200)
    (hw : ∀ l, a ≤ l → l ≤ b → |W l - z| ≤ 1/10^6) (hS : ∀ l, a ≤ l → l ≤ b → l ∉ S) :
    Has p W S a b (3/10^5 * (p b - p a)) := by
  have hlt : a < b := h.mono.lt_iff_lt.1 (by linarith)
  refine Has.bin hlt (hS a le_rfl hlt.le) (hS b hlt.le le_rfl) ?_
  have e1 := abs_le.1 (hw a le_rfl hlt.le)
  have e2 := abs_le.1 (hw b hlt.le le_rfl)
  unfold binCost
  set L := p b - p a
  have hL : 0 < L := by linarith
  have h2 : (W b - W a)^2 ≤ 4/10^12 := by
    have : |W b - W a| ≤ 2/10^6 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (by norm_num)
  have h3 : (W b - W a)^2/L ≤ 1/10^6 * L := by
    rw [div_le_iff₀ hL]; nlinarith
  have h4 : L^3/12 ≤ 2/10^5 * L := by
    have : L^2 ≤ (3/200)^2 := pow_le_pow_left₀ hL.le h1.le 2
    nlinarith
  linarith

/-- A flat piece costs at most 3/100000 per length. -/
theorem flat_has (h : IsMesh p μ) (hμ : μ ≤ 1/400) {z : ℝ} (hab : 1/200 ≤ p b - p a)
    (hw : ∀ l, a ≤ l → l ≤ b → |W l - z| ≤ 1/10^6) (hS : ∀ l, a ≤ l → l ≤ b → l ∉ S) :
    Has p W S a b (3/10^5 * (p b - p a)) := by
  induction hn : b - a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases h1 : p b - p a < 3/200
    · exact flat_one h hab h1 hw hS
    · have h1 := not_lt.1 h1
      obtain ⟨a', h2, h3, h4⟩ := h.cross' (z := p a + 1/200) (M := b)
        (by linarith [h.mono.monotone (Nat.zero_le a)]) (by linarith)
      have h5 := h.gap a'
      have h6 : a < a'+1 := h.mono.lt_iff_lt.1 (by linarith)
      have h7 := ih (b - (a'+1)) (by omega) (a := a'+1) (by linarith)
        (fun l hl => hw l (by omega)) (fun l hl => hS l (by omega)) rfl
      have h8 : Has p W S a (a'+1) (3/10^5 * (p (a'+1) - p a)) := by
        exact flat_one h (by linarith) (by linarith) (fun l hl hl' => hw l hl (by omega))
          fun l hl hl' => hS l hl (by omega)
      exact (h8.join h6.le h2 h7).mono (by linarith)

/-! ### Least partitions -/

/-- Replace the knots of π between a and b by those of σ. -/
def splice (π σ : Finset ℕ) (a b : ℕ) : Finset ℕ := π.filter (fun k => k ≤ a ∨ b ≤ k) ∪ σ

theorem mem_splice {k : ℕ} : k ∈ splice π σ a b ↔ (k ∈ π ∧ (k ≤ a ∨ b ≤ k)) ∨ k ∈ σ := by
  simp [splice]

theorem total_splice (ha : a ∈ π) (hb : b ∈ π) (h0 : 0 ∈ π) (hM : M ∈ π) (hab : a ≤ b)
    (hbM : b ≤ M) (ha' : a ∈ σ) (hb' : b ∈ σ) (hσ : ∀ k ∈ σ, a ≤ k ∧ k ≤ b) :
    total p W (splice π σ a b) 0 M =
      total p W π 0 M - total p W π a b + total p W σ a b := by
  have e1 : total p W π 0 a = total p W (splice π σ a b) 0 a := by
    refine tot_congr h0 ha (fun k _ hk => ?_) (Nat.zero_le a)
    rw [mem_splice]
    refine ⟨fun h => .inl ⟨h, .inl hk⟩, fun h => h.elim And.left fun h => ?_⟩
    rwa [le_antisymm hk (hσ k h).1]
  have e2 : total p W π b M = total p W (splice π σ a b) b M := by
    refine tot_congr hb hM (fun k hk _ => ?_) hbM
    rw [mem_splice]
    refine ⟨fun h => .inl ⟨h, .inr hk⟩, fun h => h.elim And.left fun h => ?_⟩
    rwa [le_antisymm (hσ k h).2 hk]
  have e3 : total p W σ a b = total p W (splice π σ a b) a b := by
    refine tot_congr ha' hb' (fun k hk hk' => ?_) hab
    rw [mem_splice]
    refine ⟨.inr, fun h => h.elim (fun h => ?_) id⟩
    rcases h.2 with h | h
    · rwa [le_antisymm h hk]
    · rwa [← le_antisymm h hk']
  rw [total_add π (Nat.zero_le a) (hab.trans hbM), total_add π hab hbM,
    total_add (splice π σ a b) (Nat.zero_le a) (hab.trans hbM),
    total_add (splice π σ a b) hab hbM, e1, e2, e3]
  ring

/-- π is a partition of the cells 0, …, M-1 without knots in S. -/
structure Avoids (S : Set ℕ) (M : ℕ) (π : Finset ℕ) : Prop where
  zero : 0 ∈ π
  last : M ∈ π
  le : ∀ k ∈ π, k ≤ M
  avoid : ∀ k ∈ π, k ∉ S

/-- π is least among the partitions without knots in S. -/
structure Least (p W : ℕ → ℝ) (S : Set ℕ) (M : ℕ) (π : Finset ℕ) : Prop extends Avoids S M π where
  least : ∀ σ, Avoids S M σ → total p W π 0 M ≤ total p W σ 0 M

theorem exists_least (p W : ℕ → ℝ) (hπ : Avoids S M π) :
    ∃ σ, Least p W S M σ := by
  classical
  let T := (Finset.range (M+1)).powerset.filter (Avoids S M)
  have hT (σ : Finset ℕ) (h : Avoids S M σ) : σ ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (h.le k hk)), h⟩
  obtain ⟨σ, h1, h2⟩ := T.exists_min_image (fun σ => total p W σ 0 M) ⟨π, hT π hπ⟩
  exact ⟨σ, (Finset.mem_filter.1 h1).2, fun σ' h => h2 σ' (hT σ' h)⟩

/-- A least partition is least between any two of its knots. -/
theorem Least.le_has (h : Least p W S M π) (ha : a ∈ π) (hb : b ∈ π) (hab : a ≤ b)
    (hK : Has p W S a b K) : total p W π a b ≤ K := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := hK
  have h5 := h.least (splice π σ a b) ⟨mem_splice.2 (.inl ⟨h.zero, .inl (Nat.zero_le _)⟩),
    mem_splice.2 (.inl ⟨h.last, .inr (h.le b hb)⟩), fun k hk => ?_, fun k hk => ?_⟩
  · rw [total_splice ha hb h.zero h.last hab (h.le b hb) h1 h2 fun k hk =>
      ⟨(h3 k hk).1, (h3 k hk).2.1⟩] at h5
    linarith
  · rcases mem_splice.1 hk with hk | hk
    · exact h.le k hk.1
    · exact (h3 k hk).2.1.trans (h.le b hb)
  · rcases mem_splice.1 hk with hk | hk
    · exact h.avoid k hk.1
    · exact (h3 k hk).2.2

end OracleCount.MeshExcess
