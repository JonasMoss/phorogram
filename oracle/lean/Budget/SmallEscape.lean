module

public import Budget.SmallTube
public import GridH1.VisitCells
public import GridCounts.Strip
import Mathlib.Tactic

/-! # Few cells of the tube are left at a large distance

A cell that meets the tube |gap| ≤ a and has a gap larger than 2a at one of its ends passes one of
the levels 3a/2 and -3a/2. If V bounds the number of cells in which the gap takes a given value,
then there are at most 6V+4 such cells (`escape_count`). The bound V comes from `curve_cells_all`,
for every level, since a shift of the level is a shift of the curve (`level_visits`). -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.GridH1
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk SharpCount

/-! ### Counting -/

/-- If between any two elements of U there is an element of W, then U is at most twice as large. -/
theorem card_between {U W : Finset ℕ}
    (h : ∀ j ∈ U, ∀ k ∈ U, j < k → ∃ m ∈ W, j ≤ m ∧ m ≤ k) : U.card ≤ 2*(W.card+1) := by
  classical
  let φ (j : ℕ) : ℕ := (W.filter (· < j)).card
  have h1 (j) : φ j ∈ Finset.range (W.card+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  have h2 (j k l) (hj : j ∈ U) (hk : k ∈ U) (hjk : j < k) (hkl : k < l) : φ j < φ l := by
    obtain ⟨m, hm, h3, h4⟩ := h j hj k hk hjk
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).mpr ⟨m, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
    · rw [Finset.mem_filter]; exact ⟨hm, by omega⟩
    · rw [Finset.mem_filter]; omega
  have h3 : U.card ≤ 2*(U.image φ).card := by
    refine Finset.card_le_mul_card_image _ 2 fun v _ => ?_
    by_contra! hc
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hc
    simp only [Finset.mem_filter] at ha hb hc'
    have key (i j k) (hi : i ∈ U ∧ φ i = v) (hj : j ∈ U ∧ φ j = v) (hk : k ∈ U ∧ φ k = v)
        (h4 : i < j) (h5 : j < k) : False := by
      have := h2 i j k hi.1 hj.1 h4 h5; omega
    rcases lt_or_gt_of_ne hab with h4 | h4 <;> rcases lt_or_gt_of_ne hac with h5 | h5 <;>
      rcases lt_or_gt_of_ne hbc with h6 | h6
    · exact key a b c ha hb hc' h4 h6
    · exact key a c b ha hc' hb h5 h6
    · omega
    · exact key c a b hc' ha hb h5 h4
    · exact key b a c hb ha hc' h4 h5
    · omega
    · exact key b c a hb hc' ha h6 h5
    · exact key c b a hc' hb ha h6 h4
  have h4 : (U.image φ).card ≤ W.card+1 := by
    refine (Finset.card_le_card fun v hv => ?_).trans (Finset.card_range _).le
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact h1 j
  omega

/-- A point between two cuts lies in a cell between them. -/
theorem exists_cell {x : ℕ → ℝ} {i j : ℕ} {z : ℝ} (hij : i ≤ j) (hz : z ∈ Ioc (x i) (x j)) :
    ∃ m, i ≤ m ∧ m < j ∧ z ∈ Ioc (x m) (x (m+1)) := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd (hz.1.trans_le hz.2) (lt_irrefl _)
  | succ j hij ih =>
    rcases le_or_gt z (x j) with h | h
    · obtain ⟨m, h1, h2, h3⟩ := ih ⟨hz.1, h⟩
      exact ⟨m, h1, by omega, h3⟩
    · exact ⟨j, hij, by omega, h, hz.2⟩

/-- Few cells of the tube are left at a large distance. -/
theorem escape_count {M : ℕ} {x : ℕ → ℝ} {N G : ℝ → ℝ} {a V : ℝ} (hx : Monotone x)
    (hN : Monotone N) (hG : ContinuousOn G (Icc (x 0) (x M))) (ha : 0 < a)
    (hV : ∀ (β : ℝ) (W : Finset ℕ), W ⊆ Finset.range M →
      (∀ k ∈ W, ∃ z ∈ Ioc (x k) (x (k+1)), N z - G z = β) → (W.card:ℝ) ≤ V)
    {S : Finset ℕ} (hS : S ⊆ Finset.range M)
    (h : ∀ k ∈ S, ∃ y ∈ Ioc (x k) (x (k+1)), |N y - G y| ≤ a ∧
      (2*a < |N (x k) - G (x k)| ∨ 2*a < |N (x (k+1)) - G (x (k+1))|)) :
    (S.card:ℝ) ≤ 6*V+4 := by
  classical
  choose! y hy hya hends using h
  let g (z : ℝ) : ℝ := N z - G z
  let W (β : ℝ) : Finset ℕ := (Finset.range M).filter fun k => ∃ z ∈ Ioc (x k) (x (k+1)), g z = β
  have hW (β) : ((W β).card:ℝ) ≤ V := hV β _ (Finset.filter_subset _ _) fun k hk =>
    (Finset.mem_filter.mp hk).2
  have hkM (k) (hk : k ∈ S) : k + 1 ≤ M := Finset.mem_range.mp (hS hk)
  have pass (p q β : ℝ) (hpq : p ≤ q) (h0 : x 0 ≤ p) (h1 : q ≤ x M) (hp : β < g p)
      (hq : g q ≤ β) : ∃ z ∈ Ioc p q, g z = β := by
    obtain ⟨z, hz, hz1⟩ := exists_pass hN (hG.mono (Icc_subset_Icc h0 h1)) hpq hp.le hq
    refine ⟨z, ⟨hz.1.lt_of_ne fun h => ?_, hz.2⟩, hz1⟩
    rw [← h] at hz1
    exact hp.ne' hz1
  let b := 3/2*a
  let D₁ := S.filter fun k => 2*a < g (x k)
  let D₂ := S.filter fun k => g (x (k+1)) < -(2*a)
  let U₁ := S.filter fun k => 2*a < g (x (k+1))
  let U₂ := S.filter fun k => g (x k) < -(2*a)
  have hya' (k) (hk : k ∈ S) : -a ≤ g (y k) ∧ g (y k) ≤ a := abs_le.mp (hya k hk)
  have e1 : S ⊆ (D₁ ∪ D₂) ∪ (U₁ ∪ U₂) := fun k hk => by
    simp only [Finset.mem_union, D₁, D₂, U₁, U₂, Finset.mem_filter, hk, true_and]
    rcases hends k hk with h1 | h1 <;> rcases lt_abs.mp h1 with h2 | h2
    · exact .inl (.inl h2)
    · exact .inr (.inr (by change _ < -(N (x k) - G (x k)) at h2; simp only [g]; linarith))
    · exact .inr (.inl h2)
    · exact .inl (.inr (by simp only [g]; linarith))
  have d1 : D₁ ⊆ W b := fun k hk => by
    obtain ⟨hk, h1⟩ := Finset.mem_filter.mp hk
    obtain ⟨z, hz, hz1⟩ := pass (x k) (y k) b (hy k hk).1.le (hx (Nat.zero_le _))
      ((hy k hk).2.trans (hx (hkM k hk))) (by simp only [b]; linarith)
      (by simp only [b]; linarith [(hya' k hk).2])
    exact Finset.mem_filter.mpr ⟨hS hk, z, ⟨hz.1, hz.2.trans (hy k hk).2⟩, hz1⟩
  have d2 : D₂ ⊆ W (-b) := fun k hk => by
    obtain ⟨hk, h1⟩ := Finset.mem_filter.mp hk
    obtain ⟨z, hz, hz1⟩ := pass (y k) (x (k+1)) (-b) (hy k hk).2
      ((hx (Nat.zero_le _)).trans (hy k hk).1.le) (hx (hkM k hk))
      (by simp only [b]; linarith [(hya' k hk).1]) (by simp only [b]; linarith)
    exact Finset.mem_filter.mpr ⟨hS hk, z, ⟨(hy k hk).1.trans hz.1, hz.2⟩, hz1⟩
  have u1 : U₁.card ≤ 2*((W b).card+1) := card_between fun j hj k hk hjk => by
    obtain ⟨hj, h1⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, -⟩ := Finset.mem_filter.mp hk
    obtain ⟨z, hz, hz1⟩ := pass (x (j+1)) (y k) b ((hx hjk).trans (hy k hk).1.le)
      (hx (Nat.zero_le _)) ((hy k hk).2.trans (hx (hkM k hk))) (by simp only [b]; linarith)
      (by simp only [b]; linarith [(hya' k hk).2])
    obtain ⟨m, h2, h3, h4⟩ := exists_cell (x := x) (show j+1 ≤ k+1 by omega)
      ⟨hz.1, hz.2.trans (hy k hk).2⟩
    have := hkM k hk
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), z, h4, hz1⟩, by omega,
      by omega⟩
  have u2 : U₂.card ≤ 2*((W (-b)).card+1) := card_between fun j hj k hk hjk => by
    obtain ⟨hj, -⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, h1⟩ := Finset.mem_filter.mp hk
    have := hkM k hk
    obtain ⟨z, hz, hz1⟩ := pass (y j) (x k) (-b) ((hy j hj).2.trans (hx hjk))
      ((hx (Nat.zero_le _)).trans (hy j hj).1.le) (hx (by omega))
      (by simp only [b]; linarith [(hya' j hj).1]) (by simp only [b]; linarith)
    obtain ⟨m, h2, h3, h4⟩ := exists_cell (x := x) hjk.le ⟨(hy j hj).1.trans hz.1, hz.2⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), z, h4, hz1⟩, by omega,
      by omega⟩
  have t : S.card ≤ (W b).card + (W (-b)).card + (2*((W b).card+1) + 2*((W (-b)).card+1)) := by
    have c0 := Finset.card_le_card e1
    have c1 := Finset.card_union_le (D₁ ∪ D₂) (U₁ ∪ U₂)
    have c2 := Finset.card_union_le D₁ D₂
    have c3 := Finset.card_union_le U₁ U₂
    have c4 := Finset.card_le_card d1
    have c5 := Finset.card_le_card d2
    omega
  have t' : (S.card:ℝ) ≤ (W b).card + (W (-b)).card + (2*((W b).card+1) + 2*((W (-b)).card+1)) := by
    exact_mod_cast t
  linarith [hW b, hW (-b)]

/-! ### Visited cells -/

theorem lin_low (x : ℝ) : 1/2 ≤ lin x := by
  have h : max 0 (min x 1) ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have h1 := (density_bounds h).1
  simpa only [lin, ext] using h1

theorem lin_posDens : ∃ g, PosDens lin g (1/2) := ⟨_, lin_dens, by norm_num, lin_low⟩

/-- **Visited cells.** The number of cells in which the gap takes the value β, for all β and all
partitions with a loss of at most D. -/
theorem level_visits {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → (n:ℝ) = T^3 → T ≤ 2^d → Scales n T d J →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw lin) n) →
    ∫ X, D X ∂iidLaw (densLaw lin) n ≤ A₀*T →
    ∃ H : ℕ → (Fin n → ℝ) → ℝ, (∀ i ≤ d+J, Integrable (H i) (iidLaw (densLaw lin) n) ∧
      (∀ X, 0 ≤ H i X) ∧ ∫ X, H i X ∂iidLaw (densLaw lin) n ≤ A*(√T*√((2:ℝ)^i))) ∧
      ∀ᵐ X ∂iidLaw (densLaw lin) n, ∀ B, FreePartition B → n*histLoss density X B ≤ D X →
        ∀ β : ℝ, ∀ i ≤ d+J, ∀ W : Finset ℕ,
        (∀ k ∈ W, ∃ z ∈ Ioc (0:ℝ) 1, gap X B z = β ∧ cellOf i (prim lin z) = k) →
        (W.card:ℝ) ≤ H i X := by
  classical
  obtain ⟨A, hA, h⟩ := curve_cells_all hA₀
  refine ⟨A, hA, fun n T d J hT hn hTd hs D hD hD0 hDi hDm => ?_⟩
  obtain ⟨g, hf⟩ := lin_posDens
  obtain ⟨H, h1, h2⟩ := h n T d J hT hTd hs hf D hD hD0 hDi hDm
  refine ⟨H, h1, ?_⟩
  have hT0 : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  filter_upwards [h2] with X hX B hB hl β i hi W hW
  choose! z hz hz1 hz2 using hW
  have hE := loss_energy (X := X) lin_dens hB hT0 hn le_rfl zero_lt_one le_rfl
    (by norm_num : (0:ℝ) < 1/2) fun x _ => lin_low x
  have p0 : prim lin 0 = 0 := prim_zero
  have p1 : prim lin 1 = 1 := hf.prim_one
  rw [p0, p1, show lin = ext density from rfl, loss_ext le_rfl zero_le_one le_rfl] at hE
  have hE1 := (hE.mono le_rfl le_rfl (show _ ≤ 2*D X by
    change n*histLoss density X B/(1/2) ≤ _
    linarith)).add_const (β/√(n:ℝ))
  have h3 := hX _ hE1 (W.image fun k => prim lin (z k)) (fun y hy => ?_) i hi
  · refine le_trans ?_ h3
    refine Nat.cast_le.mpr (Finset.card_le_card fun k hk => ?_)
    refine Finset.mem_image.mpr ⟨prim lin (z k), Finset.mem_image_of_mem _ hk, hz2 k hk⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have h4 := hz k hk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← p0]; exact hf.strict h4.1
    · rw [← p1]; exact hf.strict.monotone h4.2
    · have h5 := curve_gap (X := X) lin_dens hB hT0 hn (Ioc_subset_Icc_self h4) (hf.fpos _)
      have h6 : √(n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      change √(n:ℝ)*(timeCurve lin X B T (prim lin (z k)) + β/√(n:ℝ)) = _
      rw [mul_add, h5, mul_div_cancel₀ _ h6, hz1 k hk]
      ring

end OracleCount.Budget
