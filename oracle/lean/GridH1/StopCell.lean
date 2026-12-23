module

public import GridH1.Level
public import GridCounts.Levels

/-! # Two points in one stopped cell fit

Points in the same stopped cell form an interval, so the number of pairs of adjacent bins that do
not fit at a scale is at most twice the number of visited stopped cells, plus one. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {g : ℝ → ℝ} {w x y z κ₁ κ₂ : ℝ} {N M : ℕ}

theorem cellOf_mono (N : ℕ) : Monotone (cellOf N) := fun x y h => by
  unfold cellOf
  have : x*2^N ≤ y*2^N := by gcongr
  exact Nat.sub_le_sub_right (Nat.ceil_mono this) 1

/-- The dyadic cells of a point are nested. -/
theorem cell_nested (hx : 0 < x) (h : N ≤ M) :
    left N (cellOf N x) ≤ left M (cellOf M x) ∧ right M (cellOf M x) ≤ right N (cellOf N x) := by
  have h1 := cellOf_div (N := M) (j := M-N) (by omega) hx
  rw [Nat.sub_sub_self h] at h1
  have h2 := Nat.div_mul_le_self (cellOf M x) (2^(M-N))
  have h3 := Nat.lt_div_mul_add (a := cellOf M x) (show 0 < 2^(M-N) by positivity)
  rw [h1] at h2 h3
  have h2' : (cellOf N x:ℝ)*2^(M-N) ≤ cellOf M x := by exact_mod_cast h2
  have h3' : (cellOf M x:ℝ)+1 ≤ cellOf N x*2^(M-N)+2^(M-N) := by
    exact_mod_cast Nat.succ_le_of_lt h3
  have hw := width_pos M
  have e : width N = 2^(M-N)*width M := by
    unfold width
    conv_rhs => rw [show M = (M-N)+N by omega, pow_add, Nat.add_sub_cancel, ← mul_assoc, ← mul_pow]
    norm_num
  unfold right left
  rw [e]
  push_cast
  constructor <;> nlinarith

theorem cell_unit (hx : 0 < x) (hx1 : x ≤ 1) (N : ℕ) :
    0 ≤ left N (cellOf N x) ∧ right N (cellOf N x) ≤ 1 :=
  ⟨left_nonneg _ _, right_le (cellOf_lt hx hx1)⟩

theorem sq_mono (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) {a b c d : ℝ}
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    0 ≤ ∫ x in a..b, g x ^ 2 ∧ ∫ x in a..b, g x ^ 2 ≤ ∫ x in c..d, g x ^ 2 :=
  ⟨intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _,
    intervalIntegral.integral_mono_interval hca hab hbd
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hg _ _)⟩

/-- Fineness passes to smaller cells. -/
theorem Fine.sub (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hx : 0 < x)
    (hNM : N ≤ M) (h : Fine g w N (cellOf N x)) : Fine g w M (cellOf M x) := by
  obtain ⟨h1, h2⟩ := cell_nested hx hNM
  obtain ⟨h3, h4⟩ := sq_mono hg h1 (left_lt_right M (cellOf M x)).le h2
  have h5 : width M ≤ width N := width_anti.antitone hNM
  have h6 := (width_pos M).le
  refine ⟨h5.trans h.1, le_trans ?_ h.2⟩
  gcongr

theorem fine_exists (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hw : 0 < w)
    (hx : 0 < x) (hx1 : x ≤ 1) : ∃ N, Fine g w N (cellOf N x) := by
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (lt_min (lt_min hw one_pos) (show 0 < w^5/(Γ+1) by positivity)) (show (1/2:ℝ) < 1 by norm_num)
  change width N < _ at hN
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hN
  obtain ⟨h1, h3⟩ := lt_min_iff.mp h1
  obtain ⟨h4, h5⟩ := cell_unit hx hx1 N
  obtain ⟨h6, h7⟩ := sq_mono hg h4 (left_lt_right N (cellOf N x)).le h5
  have h8 := width_pos N
  rw [lt_div_iff₀ (by positivity)] at h2
  refine ⟨N, h1.le, ?_⟩
  have h9 : width N^4 ≤ width N := by
    calc width N^4 = width N^3*width N := by ring
      _ ≤ 1*width N := mul_le_mul_of_nonneg_right (pow_le_one₀ h8.le h3.le) h8.le
      _ = _ := one_mul _
  calc _ ≤ width N*Γ := mul_le_mul h9 h7 h6 h8.le
    _ ≤ width N*(Γ+1) := by nlinarith
    _ ≤ _ := h2.le

theorem stop_fine (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hw : 0 < w)
    (hx : 0 < x) (hx1 : x ≤ 1) : Fine g w (stopDepth g w x) (cellOf (stopDepth g w x) x) :=
  Nat.sInf_mem (s := {N | Fine g w N (cellOf N x)}) (fine_exists hg hw hx hx1)

/-- The stopped cell of x depends only on the cell of x at any depth that is at least as large. -/
theorem stop_congr (hx : 0 < x) (hy : 0 < y) (hN : Fine g w N (cellOf N x))
    (h : cellOf N x = cellOf N y) : stopCell g w x = stopCell g w y := by
  have hc (M) (hM : M ≤ N) : cellOf M x = cellOf M y := by
    have h1 := cellOf_div (N := N) (j := N-M) (by omega) hx
    have h2 := cellOf_div (N := N) (j := N-M) (by omega) hy
    rw [Nat.sub_sub_self hM] at h1 h2
    rw [← h1, ← h2, h]
  have hy' : Fine g w N (cellOf N y) := h ▸ hN
  have h1 : stopDepth g w x ≤ N := Nat.sInf_le hN
  have h2 : stopDepth g w y ≤ N := Nat.sInf_le hy'
  have h3 := Nat.sInf_mem (s := {N | Fine g w N (cellOf N x)}) ⟨N, hN⟩
  have h4 := Nat.sInf_mem (s := {N | Fine g w N (cellOf N y)}) ⟨N, hy'⟩
  have h5 : stopDepth g w y ≤ stopDepth g w x := by
    refine Nat.sInf_le ?_
    change Fine g w (stopDepth g w x) (cellOf (stopDepth g w x) y)
    rw [← hc _ h1]; exact h3
  have h6 : stopDepth g w x ≤ stopDepth g w y := by
    refine Nat.sInf_le ?_
    change Fine g w (stopDepth g w y) (cellOf (stopDepth g w y) x)
    rw [hc _ h2]; exact h4
  have h7 := le_antisymm h6 h5
  unfold stopCell
  rw [← h7, hc _ h1]

/-- The points of one stopped cell form an interval. -/
theorem stop_mid (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hw : 0 < w)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) (h : stopCell g w x = stopCell g w z) :
    stopCell g w x = stopCell g w y := by
  have h1 := stop_fine hg hw hx (hxy.trans (hyz.trans hz))
  refine stop_congr hx (hx.trans_le hxy) h1 (le_antisymm (cellOf_mono _ hxy) ?_)
  unfold stopCell at h
  rw [Prod.mk.injEq] at h
  conv_rhs => rw [h.2, ← h.1]
  exact cellOf_mono _ hyz

/-- Two grid points in one stopped cell fit at every scale that allows the length w. -/
theorem stop_fits (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hw : 0 < w)
    {G k a b : ℕ} (hG : 0 < G) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ G)
    (h1 : w^5 ≤ κ₁*32^k) (h2 : w ≤ κ₂*2^k)
    (h : stopCell g w ((a:ℝ)/G) = stopCell g w ((b:ℝ)/G)) : Fits g κ₁ κ₂ G k a b := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hx : 0 < (a:ℝ)/G := by positivity
  have hle := grid_le G hab
  have hz : (b:ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hb)
  obtain ⟨h3, h4⟩ := stop_fine hg hw hx (hle.trans hz)
  unfold stopCell at h
  rw [Prod.mk.injEq] at h
  have h5 := cellOf_mem (N := stopDepth g w ((a:ℝ)/G)) hx
  have h6 := cellOf_mem (N := stopDepth g w ((a:ℝ)/G)) (hx.trans_le hle)
  have h7 := h.2
  rw [← h.1] at h7
  rw [← h7] at h6
  set N := stopDepth g w ((a:ℝ)/G)
  obtain ⟨h8, h9⟩ := sq_mono hg h5.1.le hle h6.2
  have h10 : gridLen G a b ≤ width N := by
    rw [gridLen, sub_div, ← right_sub_left N (cellOf N ((a:ℝ)/G))]
    linarith [h5.1, h6.2]
  have h11 := gridLen_nonneg (G := G) hab
  refine ⟨le_trans ?_ (h4.trans h1), h10.trans (h3.trans h2)⟩
  unfold gridE
  gcongr

/-- If the points of equal value form intervals, the value changes over two steps at most twice as
often as there are values. -/
theorem moves_two {α : Type*} [DecidableEq α] (m : ℕ) (σ : ℕ → α)
    (h : ∀ i j l, 0 < i → i ≤ j → j ≤ l → l ≤ m → σ i = σ l → σ i = σ j) :
    ((Finset.Ico 1 (m-1)).filter fun j => σ j ≠ σ (j+2)).card ≤
      2*((Finset.Ico 1 m).image σ).card := by
  set S := (Finset.Ico 1 (m-1)).filter fun j => σ j ≠ σ (j+2)
  have hS {j} (hj : j ∈ S) : 0 < j ∧ j+2 ≤ m ∧ σ j ≠ σ (j+2) := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    have := Finset.mem_Ico.mp h1
    exact ⟨by omega, by omega, h2⟩
  have h1 : S.card ≤ 2*(S.image σ).card := by
    refine Finset.card_le_mul_card_image S 2 fun c _ => ?_
    set F := S.filter fun j => σ j = c
    rcases F.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image F id hne
    have hsub : F ⊆ {a, a+1} := by
      intro b hb
      have h2 : a ≤ b := hmin b hb
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact (hS ha1).2.2 (h a (a+2) b (hS ha1).1 (by omega) (by omega)
        (by have := (hS hb1).2.1; omega) (ha2.trans hb2.symm))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  refine h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.image_subset_image ?_)))
  intro j hj
  have := hS hj
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

/-- **Pairs that do not fit.** At most twice the number of visited stopped cells, plus one. -/
theorem unfit_le {B : Bins} {G m k : ℕ} {t : ℕ → ℕ} (s : GridSeq B G m t) (hG : 0 < G)
    (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hw : 0 < w)
    (h1 : w^5 ≤ κ₁*32^k) (h2 : w ≤ κ₂*2^k) :
    ((Finset.range (m-1)).filter fun j => ¬ Fits g κ₁ κ₂ G k (t j) (t (j+2))).card ≤
      2*((posKnots B).image (stopCell g w)).card + 1 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let σ (j : ℕ) := stopCell g w ((t j:ℝ)/G)
  have hle {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : (t i:ℝ)/G ≤ (t j:ℝ)/G :=
    grid_le G (s.le_of_le hij hj)
  have hpos {j : ℕ} (hj : 0 < j) (hjm : j ≤ m) : 0 < t j := by
    have h3 := s.lt 0 (by omega)
    have h4 := s.le_of_le (show 0+1 ≤ j by omega) hjm
    omega
  have hone {j : ℕ} (hj : j ≤ m) : (t j:ℝ)/G ≤ 1 := by
    have h3 := s.le_of_le hj le_rfl
    rw [s.last] at h3
    exact (div_le_one hG').mpr (by exact_mod_cast h3)
  have hsub : ((Finset.range (m-1)).filter fun j => ¬ Fits g κ₁ κ₂ G k (t j) (t (j+2))) ⊆
      ((Finset.Ico 1 (m-1)).filter fun j => σ j ≠ σ (j+2)) ∪ {0} := by
    intro j hj
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hj
    have h5 := Finset.mem_range.mp h3
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h0, h5⟩, ?_⟩)
    intro h6
    have h7 := s.le_of_le (show j+2 ≤ m by omega) le_rfl
    rw [s.last] at h7
    exact h4 (stop_fits hg hw hG (hpos h0 (by omega))
      (s.le_of_le (by omega) (by omega)) h7 h1 h2 h6)
  have hmv := moves_two m σ fun i j l hi hij hjl hl he => by
    have h0 : (0:ℝ) < t i := by exact_mod_cast hpos hi (by omega)
    exact stop_mid hg hw (by positivity) (hle hij (by omega)) (hle hjl hl) (hone hl) he
  have himg : (Finset.Ico 1 m).image σ ⊆ (posKnots B).image (stopCell g w) := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.mp hj
    have h0 : (0:ℝ) < t j := by exact_mod_cast hpos h3 h4.le
    refine Finset.mem_image_of_mem _ (Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨s.mem j h4, ?_⟩, rfl⟩)
    change 0 < (t j:ℝ)/G
    positivity
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := add_le_add (hmv.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card himg))) (by simp)

/-- The level as a number of scales. -/
theorem level_card {G a b K : ℕ} (hK : Fits g κ₁ κ₂ G K a b) :
    level g κ₁ κ₂ G a b ≤ ((Finset.range K).filter fun k => ¬ Fits g κ₁ κ₂ G k a b).card := by
  have h3 := level_le hK
  calc level g κ₁ κ₂ G a b = (Finset.range (level g κ₁ κ₂ G a b)).card :=
        (Finset.card_range _).symm
    _ ≤ _ := Finset.card_le_card fun k hk => by
      have h4 := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        fun h => (level_le h).not_gt h4⟩

end OracleCount.GridH1
