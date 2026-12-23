module

public import PhiFinite.SumsNeg
public import PhiFinite.WedgeShape
public import PhiFinite.LevelMeans
public import PhiFinite.EndsMean
public import PhiFinite.BadCount
import Mathlib.Tactic

/-! # One more coarse window, from above, on one path

9.11 of `oracle/notes/phi-law-finite.md`. The window c becomes coarse, and G is the change of the
cost.

* `good_move`: if the path is quiet and the chain has a good knot in the window with a positive
  kink, then this knot moves to the highest even point, and G is at most the loss of the window,
  integrated over the levels it comes close to (`nearGap`), and the tax of this knot.
* `win_above`: in all cases. A knot with a negative kink is one of the path -g. If the path is not
  quiet, or if no knot in the window is good, then the rounding is used.
* `sum_above_path`: the sum over the windows. Each knot is in one window only. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {δ e ρ σ U Y s h x ε K Kₑ : ℝ} {S : Set ℕ} {N M m c a : ℕ} {g : ℕ → ℝ} {T : Finset ℕ}

/-! ### Sums over the knots -/

theorem knotSum_sum {α : Type*} (P : Finset ℕ) (A : Finset α) (f : α → ℕ → ℕ → ℕ → ℝ) :
    ∑ c ∈ A, knotSum P (f c) = knotSum P (fun i p j => ∑ c ∈ A, f c i p j) :=
  Finset.sum_comm

/-- One knot is at most the sum over all knots. -/
theorem knotSum_term {P : Finset ℕ} {f : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i p j, Next P i p → Next P p j → 0 ≤ f i p j) {i p j : ℕ} (h1 : Next P i p)
    (h2 : Next P p j) : f i p j ≤ knotSum P f := by
  classical
  unfold knotSum
  refine Finset.single_le_sum (f := fun y : ℕ × ℕ × ℕ => f y.1 y.2.1 y.2.2)
    (fun y hy => ?_) (a := (i, p, j)) ?_
  · have h3 := (Finset.mem_filter.1 hy).2
    exact h _ _ _ h3.1 h3.2
  · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.1, Finset.mem_product.2 ⟨h1.2.1, h2.2.1⟩⟩,
      h1, h2⟩

theorem mem_win_bounds (hN : 0 < N) (hN2 : Even N) {p : ℕ} (h : p ∈ win N c) :
    c*N < p ∧ p < c*N + N := by
  obtain ⟨h1, h2⟩ := h
  have h3 := Nat.div_add_mod' p N
  have h4 := Nat.mod_lt p hN
  rw [h2] at h3
  have h5 : p ≠ c*N := fun h => by
    rw [h] at h1
    exact (Nat.not_even_iff_odd.2 h1) (hN2.mul_left c)
  omega

/-! ### One window -/

/-- The loss of the window, integrated over the levels that the path reaches up to h. -/
def nearGap (δ e ρ Y s U h : ℝ) (S : Set ℕ) (a N M : ℕ) (g : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo s U, ENNReal.ofReal
    ({u | lev δ e ρ Y S a N M u g ≤ high a N g + h}.indicator (fun _ => gap a N g) u)

/-- The knots of a path that is not quiet. -/
def loud (δ ρ U Y : ℝ) (a N : ℕ) (g : ℕ → ℝ) : ℝ :=
  open scoped Classical in
  if Quiet δ Y a g then 0 else
    ∑ p ∈ Finset.Ico a (a+N), (√δ * U * |g (p-1)| + 2/ρ * δ * g (p-1)^2)

/-- What a knot costs apart from the main term: its tax, the rounding if it is not good, and the
small terms. -/
def restAt (δ e ρ σ U Y ε K Kₑ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  √δ * ((√e + ε/ρ) * (δ * ((j:ℝ) - i))) + (K * badAt δ ρ σ U Y g i p j + Kₑ * moveRest δ g i p j)

theorem badAt_nonneg (hδ : 0 < δ) (g : ℕ → ℝ) {i p j : ℕ} (h1 : i < p) (h2 : p < j) :
    0 ≤ badAt δ ρ σ U Y g i p j := by
  unfold badAt
  split_ifs
  exacts [le_rfl, moveMain_nonneg hδ g h1 h2]

theorem restAt_nonneg (hδ : 0 < δ) (hρ : 0 < ρ) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hKₑ : 0 ≤ Kₑ)
    (g : ℕ → ℝ) {i p j : ℕ} (h1 : i < p) (h2 : p < j) :
    0 ≤ restAt δ e ρ σ U Y ε K Kₑ g i p j := by
  have a1 := len_pos (h1.trans h2)
  have a2 := badAt_nonneg (ρ := ρ) (σ := σ) (U := U) (Y := Y) hδ g h1 h2
  have a3 := moveRest_nonneg hδ g h1 h2
  unfold restAt; positivity

theorem loud_nonneg (hδ : 0 < δ) (hρ : 0 < ρ) (hU : 0 ≤ U) (a N : ℕ) (g : ℕ → ℝ) :
    0 ≤ loud δ ρ U Y a N g := by
  unfold loud
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun p _ => by positivity

/-- The path is close to all levels up to (1-x)κ, by `LevelKnot`. -/
theorem near_ge (hs : 0 < s) {i p j : ℕ}
    (hL : LevelKnot δ e ρ s U Y h x S a N M g) (hm : Mild δ ρ Y (chain δ e S M g) a N g i p j)
    (h1 : s ≤ x * kink δ g i p j) (h2 : kink δ g i p j ≤ U) :
    ENNReal.ofReal ((1 - 2*x) * kink δ g i p j * gap a N g) ≤
      nearGap δ e ρ Y s U h S a N M g := by
  set κ := kink δ g i p j with hκ
  have hκ0 : 0 < κ := hm.2.2.2.2.2.2.2.2.2
  have hg := gap_nonneg a N g
  have h3 : (1-x)*κ ≤ U := by nlinarith
  have h4 : Ioo s ((1-x)*κ) ⊆ Ioo s U := Ioo_subset_Ioo_right h3
  calc ENNReal.ofReal ((1 - 2*x) * κ * gap a N g)
      ≤ ENNReal.ofReal (gap a N g * ((1-x)*κ - s)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (1-2*x)*κ ≤ (1-x)*κ - s := by linarith
        calc _ = gap a N g * ((1-2*x)*κ) := by ring
          _ ≤ _ := by gcongr
    _ = ∫⁻ _u in Ioo s ((1-x)*κ), ENNReal.ofReal (gap a N g) := (const_lint hg).symm
    _ ≤ ∫⁻ u in Ioo s ((1-x)*κ), ENNReal.ofReal
          ({u | lev δ e ρ Y S a N M u g ≤ high a N g + h}.indicator (fun _ => gap a N g) u) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        rw [indicator_of_mem]
        exact (hL i p j hm u (h4 hu)).1 hu.2.le
    _ ≤ _ := lintegral_mono_set h4

/-- A good knot with a positive kink on a quiet path. -/
theorem good_move (hδ : 0 < δ) (hρ : 0 < ρ) (hε : 0 ≤ ε) (hs : 0 < s) (hx : 0 < x)
    (hx1 : 2*x < 1) (hsσ : s ≤ x*σ) (hN : 0 < N) (hN2 : Even N) {i p j : ℕ}
    (hL : LevelKnot δ e ρ s U Y h x S (c*N) N M g)
    (hE : ∀ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j →
      cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
        √δ * (2 * kink δ g i p j * gap (c*N) N g + √e * (δ * ((j:ℝ) - i)) + ε))
    (h1 : Next (chain δ e S M g) i p) (h2 : Next (chain δ e S M g) p j) (hp : p ∈ win N c)
    (hG : GoodKnot δ ρ σ U Y g i p j) (hk : 0 < kink δ g i p j) :
    ENNReal.ofReal (cost δ e (S ∪ win N c) M g - cost δ e S M g) ≤
      ENNReal.ofReal (√δ * (2/(1-2*x))) * nearGap δ e ρ Y s U h S (c*N) N M g +
        ENNReal.ofReal (√δ * ((√e + ε/ρ) * (δ * ((j:ℝ) - i)))) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hG
  rw [abs_of_pos hk] at b6 b7
  obtain ⟨p1, p2⟩ := mem_win_bounds hN hN2 hp
  have hm : Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j :=
    ⟨h1, h2, p1, p2, b1, b2, b3, b4, b5, hk⟩
  have hg := gap_nonneg (c*N) N g
  have hx2 : 0 < 1 - 2*x := by linarith
  have a1 := near_ge hs hL hm (hsσ.trans (by gcongr)) b7
  have a2 := hE i p j hm
  have a3 : ε ≤ ε/ρ * (δ * ((j:ℝ) - i)) := by
    have : ρ ≤ δ * ((j:ℝ) - i) := by
      have := mul_nonneg hδ.le (len_pos h2.2.2.1).le
      linarith
    calc ε = ε/ρ * ρ := by field_simp
      _ ≤ _ := by gcongr
  have a4 : cost δ e (S ∪ win N c) M g - cost δ e S M g ≤
      √δ * (2/(1-2*x)) * ((1 - 2*x) * kink δ g i p j * gap (c*N) N g) +
        √δ * ((√e + ε/ρ) * (δ * ((j:ℝ) - i))) := by
    have : √δ * (2/(1-2*x)) * ((1 - 2*x) * kink δ g i p j * gap (c*N) N g) =
      √δ * (2 * kink δ g i p j * gap (c*N) N g) := by field_simp
    rw [this, ← mul_add]
    refine (sub_le_iff_le_add'.2 a2).trans ?_
    gcongr √δ * ?_
    linarith
  have a5 : 0 ≤ √δ * (2/(1-2*x)) := by positivity
  refine (ENNReal.ofReal_le_ofReal a4).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_mul a5]
  gcongr

/-- **One window, on every path.** -/
theorem win_above (hδ : 0 < δ) (hρ : 0 < ρ) (hσ : 0 < σ) (hU : 0 ≤ U) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hKₑ : 0 ≤ Kₑ) (hs : 0 < s) (hx : 0 < x) (hx1 : 2*x < 1) (hsσ : s ≤ x*σ) (hN : 0 < N)
    (hN2 : Even N)
    (hL : ∀ g, Quiet δ Y (c*N) g → LevelKnot δ e ρ s U Y h x S (c*N) N M g)
    (hE : ∀ g, Quiet δ Y (c*N) g → ∀ i p j, Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j →
      cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
        √δ * (2 * kink δ g i p j * gap (c*N) N g + √e * (δ * ((j:ℝ) - i)) + ε))
    (hR : cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
      knotSum (chain δ e S M g) (roundCost δ K Kₑ (win N c) g)) :
    ENNReal.ofReal (cost δ e (S ∪ win N c) M g - cost δ e S M g) ≤
      ENNReal.ofReal (√δ * (2/(1-2*x))) * (nearGap δ e ρ Y s U h S (c*N) N M g +
        nearGap δ e ρ Y s U h S (c*N) N M (-g)) +
      ENNReal.ofReal (knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
        if p ∈ win N c then restAt δ e ρ σ U Y ε K Kₑ g i p j else 0) +
          K * loud δ ρ U Y (c*N) N g) := by
  classical
  set P := chain δ e S M g with hP
  have r0 (i p j : ℕ) (h1 : Next P i p) (h2 : Next P p j) :=
    restAt_nonneg (e := e) (σ := σ) (U := U) (Y := Y) hδ hρ hε hK hKₑ g h1.2.2.1 h2.2.2.1
  have r1 (i p j : ℕ) (h1 : Next P i p) (h2 : Next P p j) :
      0 ≤ if p ∈ win N c then restAt δ e ρ σ U Y ε K Kₑ g i p j else 0 := by
    split_ifs
    exacts [r0 i p j h1 h2, le_rfl]
  have l0 := mul_nonneg hK (loud_nonneg (Y := Y) hδ hρ hU (c*N) N g)
  by_cases hq : Quiet δ Y (c*N) g ∧ ∃ i p j, Next P i p ∧ Next P p j ∧ p ∈ win N c ∧
      GoodKnot δ ρ σ U Y g i p j
  · obtain ⟨hq, i, p, j, h1, h2, hp, hG⟩ := hq
    have t1 := knotSum_term r1 h1 h2
    rw [ite_eq_left hp] at t1
    have t2 : √δ * ((√e + ε/ρ) * (δ * ((j:ℝ) - i))) ≤ restAt δ e ρ σ U Y ε K Kₑ g i p j := by
      have b1 := mul_nonneg hK
        (badAt_nonneg (ρ := ρ) (σ := σ) (U := U) (Y := Y) hδ g h1.2.2.1 h2.2.2.1)
      have b2 := mul_nonneg hKₑ (moveRest_nonneg hδ g h1.2.2.1 h2.2.2.1)
      unfold restAt; linarith
    have t3 := ENNReal.ofReal_le_ofReal (t2.trans (t1.trans (le_add_of_nonneg_right l0)))
    have hk0 : kink δ g i p j ≠ 0 := fun h0 => by
      have := hG.2.2.2.2.2.1
      rw [h0, abs_zero] at this
      linarith
    rcases lt_or_gt_of_ne hk0 with hk | hk
    · have hq' := (quiet_neg δ Y (c*N) g).2 hq
      have t4 := good_move (g := -g) hδ hρ hε hs hx hx1 hsσ hN hN2 (hL _ hq') (hE _ hq')
        (by rw [chain_neg]; exact h1) (by rw [chain_neg]; exact h2) hp ((goodKnot_neg i p j).2 hG)
        (by rw [kink_neg]; linarith)
      rw [cost_neg, cost_neg] at t4
      refine t4.trans (add_le_add ?_ t3)
      gcongr
      exact le_add_self
    · refine (good_move hδ hρ hε hs hx hx1 hsσ hN hN2 (hL _ hq) (hE _ hq) h1 h2 hp hG
        hk).trans (add_le_add ?_ t3)
      gcongr
      exact le_self_add
  · refine le_add_of_nonneg_of_le zero_le (ENNReal.ofReal_le_ofReal ?_)
    refine (sub_le_iff_le_add'.2 hR).trans ?_
    have t1 : knotSum P (fun i p j =>
        if p ∈ win N c ∧ GoodKnot δ ρ σ U Y g i p j then moveMain δ g i p j else 0) ≤
          loud δ ρ U Y (c*N) N g := by
      by_cases hq1 : Quiet δ Y (c*N) g
      · refine (knotSum_le (f' := fun _ _ _ => 0) fun i p j h1 h2 => ?_).trans
          (le_of_eq_of_le (by simp [knotSum]) (loud_nonneg hδ hρ hU (c*N) N g))
        rw [ite_eq_right fun h3 => hq ⟨hq1, i, p, j, h1, h2, h3⟩]
      · unfold loud
        rw [ite_eq_right hq1]
        refine knotSum_points (F := fun p => √δ * U * |g (p-1)| + 2/ρ * δ * g (p-1)^2)
          (fun p _ => by positivity) fun i p j h1 h2 => ?_
        by_cases h3 : p ∈ win N c ∧ GoodKnot δ ρ σ U Y g i p j
        · rw [ite_eq_left h3]
          obtain ⟨p1, p2⟩ := mem_win_bounds hN hN2 h3.1
          refine .inr ⟨Finset.mem_Ico.2 ⟨p1.le, p2⟩, ?_⟩
          obtain ⟨b1, b2, -, -, -, -, b7⟩ := h3.2
          have c1 := one_div_le_one_div_of_le hρ b1
          have c2 := one_div_le_one_div_of_le hρ b2
          unfold moveMain
          calc _ ≤ √δ * U * |g (p-1)| + δ * g (p-1)^2 * (1/ρ + 1/ρ) := by gcongr
            _ = _ := by ring
        · rw [ite_eq_right h3]; exact .inl le_rfl
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left t1 hK))
    rw [← knotSum_mul, ← knotSum_add]
    refine knotSum_le fun i p j h1 h2 => ?_
    have b1 := mul_nonneg hKₑ (moveRest_nonneg hδ g h1.2.2.1 h2.2.2.1)
    have b2 : 0 ≤ √δ * ((√e + ε/ρ) * (δ * ((j:ℝ) - i))) := by
      have := len_pos (h1.2.2.1.trans h2.2.2.1)
      positivity
    unfold roundCost restAt badAt
    by_cases h3 : p ∈ win N c <;> by_cases h4 : GoodKnot δ ρ σ U Y g i p j <;>
      simp only [h3, h4, ite_true, ite_false, and_true, and_false] <;> linarith

/-! ### All windows -/

theorem odds_insert (N c : ℕ) (T : Finset ℕ) : odds N (insert c T) = odds N T ∪ win N c := by
  ext k
  simp only [odds, win, mem_union, mem_ofPred_eq, Finset.mem_insert]
  tauto

/-- **The sum over the windows, on every path.** -/
theorem sum_above_path (hδ : 0 < δ) (hρ : 0 < ρ) (hσ : 0 < σ) (hU : 0 ≤ U) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hKₑ : 0 ≤ Kₑ) (hs : 0 < s) (hx : 0 < x) (hx1 : 2*x < 1) (hsσ : s ≤ x*σ)
    (hN : 0 < N) (hN2 : Even N) (A : Finset ℕ)
    (hL : ∀ c ∈ A, ∀ g, Quiet δ Y (c*N) g → LevelKnot δ e ρ s U Y h x S (c*N) N M g)
    (hE : ∀ c ∈ A, ∀ g, Quiet δ Y (c*N) g → ∀ i p j,
      Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j → cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
        √δ * (2 * kink δ g i p j * gap (c*N) N g + √e * (δ * ((j:ℝ) - i)) + ε))
    (hR : ∀ c ∈ A, cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
      knotSum (chain δ e S M g) (roundCost δ K Kₑ (win N c) g)) :
    ENNReal.ofReal (∑ c ∈ A, (cost δ e (S ∪ win N c) M g - cost δ e S M g)) ≤
      ENNReal.ofReal (√δ * (2/(1-2*x))) * (∑ c ∈ A, (nearGap δ e ρ Y s U h S (c*N) N M g +
        nearGap δ e ρ Y s U h S (c*N) N M (-g))) +
      ENNReal.ofReal (knotSum (chain δ e S M g) (restAt δ e ρ σ U Y ε K Kₑ g) +
        K * ∑ c ∈ A, loud δ ρ U Y (c*N) N g) := by
  classical
  set P := chain δ e S M g with hP
  have r0 (i p j : ℕ) (h1 : Next P i p) (h2 : Next P p j) :=
    restAt_nonneg (e := e) (σ := σ) (U := U) (Y := Y) hδ hρ hε hK hKₑ g h1.2.2.1 h2.2.2.1
  have h0 (F : ℕ → ℝ) : ENNReal.ofReal (∑ c ∈ A, F c) ≤ ∑ c ∈ A, ENNReal.ofReal (F c) :=
    Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _
  refine (h0 _).trans ((Finset.sum_le_sum fun c hc =>
    win_above hδ hρ hσ hU hε hK hKₑ hs hx hx1 hsσ hN hN2 (hL c hc) (hE c hc) (hR c hc)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, knotSum_sum]
    refine add_le_add (knotSum_le fun i p j h1 h2 => ?_) le_rfl
    have h3 (c : ℕ) : (if p ∈ win N c then restAt δ e ρ σ U Y ε K Kₑ g i p j else 0) ≤
        if p / N = c then restAt δ e ρ σ U Y ε K Kₑ g i p j else 0 := by
      split_ifs with a b b
      exacts [le_rfl, absurd a.2 b, r0 i p j h1 h2, le_rfl]
    refine (Finset.sum_le_sum fun c _ => h3 c).trans ?_
    rw [Finset.sum_ite_eq]
    split_ifs
    exacts [le_rfl, r0 i p j h1 h2]
  · intro c _
    refine add_nonneg (knotSum_nonneg fun i p j h1 h2 => ?_)
      (mul_nonneg hK (loud_nonneg hδ hρ hU (c*N) N g))
    split_ifs
    exacts [r0 i p j h1 h2, le_rfl]

end OracleCount.PhiFinite
