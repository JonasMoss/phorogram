import MenuOrder.Tax

/-! # The knots of the optimal chain, and a cost with a rule

`On c M q` says that q is a knot of the optimal chain that ends in M. `ruled w` is the base cost with
the penalty 1/(j-i) and the price w at each end. A high price forbids a knot. -/

open Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess

variable {c : ℕ → ℕ → ℝ} {α g w : ℕ → ℝ} {i j k q r m M : ℕ}

/-- The knots of the chain that ends in M. -/
inductive On (c : ℕ → ℕ → ℝ) (M : ℕ) : ℕ → Prop
  | top : On c M M
  | step {q : ℕ} : On c M q → 0 < q → On c M (prev c q)

theorem On.le (h : On c M q) : q ≤ M := by
  induction h with
  | top => exact le_rfl
  | step _ hq ih => exact (prev_lt c hq).le.trans ih

theorem On.trans (h : On c M q) (h' : On c q r) : On c M r := by
  induction h' with
  | top => exact h
  | step _ hq ih => exact ih.step hq

theorem On.cases_top (h : On c M q) : q = M ∨ (0 < M ∧ On c (prev c M) q) := by
  induction h with
  | top => exact Or.inl rfl
  | step _ hq ih =>
    rcases ih with rfl | ⟨h0, h1⟩
    · exact Or.inr ⟨hq, On.top⟩
    · exact Or.inr ⟨h0, h1.step hq⟩

/-- The first knot at or after r. -/
theorem hit (c : ℕ → ℕ → ℝ) (hr : 0 < r) (h : r ≤ M) : ∃ j, On c M j ∧ r ≤ j ∧ prev c j < r := by
  revert h
  induction M using chain_ind c with
  | h0 => intro h; omega
  | hs M hM ih =>
    intro h
    rcases lt_or_ge (prev c M) r with h1 | h1
    · exact ⟨M, On.top, h, h1⟩
    · obtain ⟨j, h2, h3, h4⟩ := ih h1
      exact ⟨j, (On.top.step hM).trans h2, h3, h4⟩

theorem binSum_tail (f : ℕ → ℕ → ℝ) (h : On c M q) :
    binSum c f M = binSum c f q + binSum c (fun i j => if q ≤ i then f i j else 0) M := by
  revert h
  induction M using chain_ind c with
  | h0 =>
    intro h
    have : q = 0 := by have := h.le; omega
    subst this; simp [binSum_zero]
  | hs M hM ih =>
    intro h
    rcases h.cases_top with rfl | ⟨-, h1⟩
    · have : binSum c (fun i j => if q ≤ i then f i j else 0) q = binSum c (fun _ _ => 0) q :=
        binSum_congr fun i j h1 h2 => ite_eq_right (by omega)
      rw [this]
      have := binSum_mul c (fun _ _ => 0) 0 q
      simp only [mul_zero, zero_mul] at this
      rw [this, add_zero]
    · rw [binSum_pos _ f hM, ih h1, binSum_pos _ _ hM, ite_eq_left h1.le]; ring

theorem knotSum_le_of_on {h : ℕ → ℕ → ℕ → ℝ} (h0 : ∀ i k j, 0 ≤ h i k j) (hq : On c M q) :
    knotSum c h q ≤ knotSum c h M := by
  induction hq with
  | top => exact le_rfl
  | step _ hq ih =>
    refine le_trans ?_ ih
    rw [knotSum_pos c h hq]
    split_ifs
    · exact le_add_of_nonneg_right (h0 _ _ _)
    · rw [add_zero]

theorem binSum_mono_on {f f' : ℕ → ℕ → ℝ}
    (h : ∀ j, On c M j → 0 < j → f (prev c j) j ≤ f' (prev c j) j) : binSum c f M ≤ binSum c f' M := by
  revert h
  induction M using chain_ind c with
  | h0 => intro _; simp only [binSum_zero, le_refl]
  | hs M hM ih =>
    intro h
    rw [binSum_pos _ f hM, binSum_pos _ f' hM]
    exact add_le_add (ih fun j h1 h2 => h j ((On.top.step hM).trans h1) h2) (h M On.top hM)

/-- Range of α on the two bins at the knot q. -/
def ph (α : ℕ → ℝ) (i q j : ℕ) : ℝ := osc α i q + osc α q j

theorem ph_nonneg (α : ℕ → ℝ) (i q j : ℕ) : 0 ≤ ph α i q j :=
  add_nonneg (osc_nonneg _ _ _) (osc_nonneg _ _ _)

/-- Base cost, penalty, and the price w of the knots. -/
def ruled (w α g : ℕ → ℝ) (i j : ℕ) : ℝ := pen 1 α g i j + (w i + w j)

theorem ruled_knot (hw : 0 ≤ w k) (h1 : i < k) (h2 : k < j)
    (h : ruled w α g i k + ruled w α g k j ≤ ruled w α g i j) :
    |MeshExcess.slope g k j - MeshExcess.slope g i k| ≤ ph α i k j ∧
    1 / ((k:ℝ) - i) + 1 / ((j:ℝ) - k) ≤ 2 * ph α i k j := by
  have h' : pen 1 α g i k + pen 1 α g k j ≤ pen 1 α g i j := by unfold ruled at h; linarith
  have h3 := pen_inv (w := 1) one_pos h1 h2 (by simpa using h')
  rw [div_one] at h3
  refine ⟨?_, h3⟩
  have ha := len_pos h1
  have hb := len_pos h2
  have hj := jump_le (α := α) h1 h2
  have hy0 := ph_nonneg α i k j
  unfold MeshExcess.slope at hj ⊢
  unfold pen base at h'
  have e1 : (j:ℝ) - i = ((k:ℝ) - i) + ((j:ℝ) - k) := by ring
  have e2 : psum g j - psum g i = (psum g k - psum g i) + (psum g j - psum g k) := by ring
  have e3 : psum α j - psum α i = (psum α k - psum α i) + (psum α j - psum α k) := by ring
  rw [e1, e2, e3] at h'
  change _ ≤ ph α i k j at hj
  set a := (k:ℝ) - i
  set b := (j:ℝ) - k
  set y := ph α i k j
  have hc := core (e := 1) (τ := 0) zero_le_one ha hb hj (by linarith)
  have hx0 : 0 < a*b/(a+b) := by positivity
  have h4 : 0 ≤ (1:ℝ)*(3/4 * ((a+b)/(a*b))) := by positivity
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith) hx0) hy0

theorem ph_sum (c : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (m : ℕ) : knotSum c (ph α) m ≤ 2 * var α m := jumps_le c α m

/-- Means of two bins of the chain, with all knots between them. -/
theorem walk {s : ℕ → ℕ → ℝ} (hs : ∀ i k j, i < k → k < j → c i k + c k j ≤ c i j →
      |s k j - s i k| ≤ ph α i k j) (hq : 0 < q) (h : On c M q) :
    |s (prev c q) q - s (prev c M) M| ≤ knotSum c (fun i k j => if q ≤ k then ph α i k j else 0) M := by
  revert h
  induction M using chain_ind c with
  | h0 => intro h; have := h.le; omega
  | hs M hM ih =>
    intro h
    rcases h.cases_top with rfl | ⟨-, h1⟩
    · rw [sub_self, abs_zero]
      refine knotSum_nonneg fun i k j _ _ _ => ?_
      split_ifs
      · exact ph_nonneg _ _ _ _
      · exact le_rfl
    · have hp : 0 < prev c M := hq.trans_le h1.le
      have h2 := ih h1
      have h3 := hs _ _ _ (prev_lt c hp) (prev_lt c hM) (knot_opt c hM hp)
      rw [knotSum_pos _ _ hM, ite_eq_left hp, ite_eq_left h1.le]
      rw [abs_sub_comm] at h3
      exact (abs_sub_le _ _ _).trans (add_le_add h2 h3)

theorem knotSum_cut {h : ℕ → ℕ → ℕ → ℝ} (h0 : ∀ i k j, 0 ≤ h i k j) (P : ℕ → Prop) [DecidablePred P] :
    knotSum c (fun i k j => if P k then h i k j else 0) m ≤ knotSum c h m :=
  knotSum_mono fun i k j _ _ _ => by split_ifs; exacts [le_rfl, h0 _ _ _]

theorem ruled_slopes (hw : ∀ q, 0 ≤ w q) (i k j : ℕ) (h1 : i < k) (h2 : k < j)
    (h : ruled w α g i k + ruled w α g k j ≤ ruled w α g i j) :
    |MeshExcess.slope g k j - MeshExcess.slope g i k| ≤ ph α i k j := (ruled_knot (hw k) h1 h2 h).1

/-- All bins of the chain have small mean noise. -/
theorem slopes_bdd (hw : ∀ q, 0 ≤ w q) (h0 : psum g M = 0) (hM : 0 < M)
    (h : On (ruled w α g) M q) (hq : 0 < q) :
    |MeshExcess.slope g (prev (ruled w α g) q) q| ≤ 4 * var α M := by
  set c := ruled w α g with hc
  set S := MeshExcess.slope g (prev c M) M with hS
  have key : ∀ q, On c M q → 0 < q → |MeshExcess.slope g (prev c q) q - S| ≤ 2 * var α M :=
    fun q h hq => (walk (ruled_slopes hw) hq h).trans
      ((knotSum_cut (ph_nonneg α) _).trans (ph_sum _ _ _))
  have e : binSum c (fun i j => MeshExcess.slope g i j * ((j:ℝ) - i)) M = 0 := by
    have : binSum c (fun i j => MeshExcess.slope g i j * ((j:ℝ) - i)) M =
        binSum c (fun i j => psum g j - psum g i) M := binSum_congr fun i j h _ => by
      have := len_pos h
      unfold MeshExcess.slope; field_simp
    rw [this, binSum_telescope, h0, psum_zero, sub_zero]
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have tel (x : ℝ) : binSum c (fun i j => x * ((j:ℝ) - i)) M = x * M := by
    rw [binSum_mul, binSum_telescope c (fun j => (j:ℝ))]; simp
  have a1 : (S - 2*var α M) * M ≤ 0 := by
    rw [← tel, ← e]
    refine binSum_mono_on fun j h1 h2 => mul_le_mul_of_nonneg_right ?_ (len_pos (prev_lt c h2)).le
    have := (abs_le.1 (key j h1 h2)).1; linarith
  have a2 : 0 ≤ (S + 2*var α M) * M := by
    rw [← tel, ← e]
    refine binSum_mono_on fun j h1 h2 => mul_le_mul_of_nonneg_right ?_ (len_pos (prev_lt c h2)).le
    have := (abs_le.1 (key j h1 h2)).2; linarith
  have b1 : S - 2*var α M ≤ 0 := by by_contra h; push Not at h; have := mul_pos h hM'; linarith
  have b2 : 0 ≤ S + 2*var α M := nonneg_of_mul_nonneg_left a2 hM'
  have := abs_le.1 (key q h hq)
  rw [abs_le]; constructor <;> linarith

end OracleCount.MenuOrder
