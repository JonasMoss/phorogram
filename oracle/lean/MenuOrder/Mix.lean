import MenuOrder.Rule

/-! # The price of one flagged point

X is a sample whose best chain has a knot at the point k. Z has the same observations outside
the cells l, …, r-1, and the same counts on both sides of k. If k, l and r are
not flagged in Z, then the price for k in X costs little (`price_le`). -/

open Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {i j k l q r M : ℕ} {X Z : Fin n → ℝ} {S : Finset ℕ}

/-- Z is X with the points in the cells l, …, k-1 moved inside this block, and the same for the
block k, …, r-1. -/
def Mixed (X Z : Fin n → ℝ) (N l k r : ℕ) : Prop := ∀ i, Z i = X i ∨
  (X i ∈ Ico (gp N l) (gp N k) ∧ Z i ∈ Ico (gp N l) (gp N k)) ∨
  (X i ∈ Ico (gp N k) (gp N r) ∧ Z i ∈ Ico (gp N k) (gp N r))

theorem Mixed.refl (X : Fin n → ℝ) (N l k r : ℕ) : Mixed X X N l k r := fun _ => Or.inl rfl

theorem Mixed.lt (h : Mixed X Z N l k r) (hlk : l ≤ k) (hkr : k ≤ r) (hq : q ≤ l ∨ q = k ∨ r ≤ q)
    (i : Fin n) : Z i < gp N q ↔ X i < gp N q := by
  have h1 := gp_mono N hlk
  have h2 := gp_mono N hkr
  rcases h i with e | ⟨⟨a, b⟩, a', b'⟩ | ⟨⟨a, b⟩, a', b'⟩
  · rw [e]
  · rcases hq with hq | rfl | hq
    · have := gp_mono N hq; constructor <;> intro <;> linarith
    · exact ⟨fun _ => b, fun _ => b'⟩
    · have := gp_mono N hq; constructor <;> intro <;> linarith
  · rcases hq with hq | rfl | hq
    · have := gp_mono N hq; constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
    · have := gp_mono N hq; constructor <;> intro <;> linarith

theorem Mixed.mem (h : Mixed X Z N l k r) (hlk : l ≤ k) (hkr : k ≤ r) {a b : ℕ}
    (ha : a ≤ l ∨ a = k ∨ r ≤ a) (hb : b ≤ l ∨ b = k ∨ r ≤ b) (i : Fin n) :
    Z i ∈ Ico (gp N a) (gp N b) ↔ X i ∈ Ico (gp N a) (gp N b) := by
  rw [mem_Ico, mem_Ico, ← not_lt, ← not_lt, h.lt hlk hkr ha i, h.lt hlk hkr hb i]

theorem Mixed.cnt (h : Mixed X Z N l k r) (hlk : l ≤ k) (hkr : k ≤ r) {a b : ℕ}
    (ha : a ≤ l ∨ a = k ∨ r ≤ a) (hb : b ≤ l ∨ b = k ∨ r ≤ b) : cnt Z N a b = cnt X N a b := by
  unfold MenuOrder.cnt
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.mem hlk hkr ha hb i
  by_cases hx : X i ∈ Ico (gp N a) (gp N b)
  · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (this.1 h))]

theorem Mixed.occ (h : Mixed X Z N l k r) (hlk : l ≤ k) (hkr : k ≤ r) (hq : q < l ∨ r ≤ q) :
    occ Z N q ↔ occ X N q :=
  exists_congr fun i => h.mem hlk hkr (by omega) (by omega) i

theorem Mixed.unit (h : Mixed X Z N l k r) (hN : 0 < N) (hlk : l ≤ k) (hkr : k ≤ r) (hr : r ≤ N)
    (hX : Unit X) : Unit Z := fun i => by
  have := (h.mem hlk hkr (Or.inl (Nat.zero_le _)) (Or.inr (Or.inr hr)) i).2
  rw [gp_zero, gp_self hN] at this
  exact this (hX i)

theorem Mixed.psum (h : Mixed X Z N l k r) (hn : 0 < n) (hlk : l ≤ k) (hkr : k ≤ r)
    (hq : q ≤ l ∨ q = k ∨ r ≤ q) : psum (ga f f' Z N) q = psum (ga f f' X N) q := by
  have h1 := ga_sub (f := f) (f' := f') hn X N (Nat.zero_le q)
  have h2 := ga_sub (f := f) (f' := f') hn Z N (Nat.zero_le q)
  rw [h.cnt hlk hkr (Or.inl (Nat.zero_le _)) hq] at h2
  rw [psum_zero, psum_zero] at h1 h2
  linarith

/-- Prices outside the block. -/
theorem Mixed.flag (h : Mixed X Z N l k r) (hlk : l ≤ k) (hkr : k ≤ r)
    (hq : q < l ∨ r < q ∨ q = 0) : Flag Z N q ↔ Flag X N q := by
  unfold Flag
  refine and_congr_right fun h2 => ?_
  rw [h.occ hlk hkr (q := q-1) (by omega), h.occ hlk hkr (q := q) (by omega)]

/-- The last grid point is not flagged. -/
theorem flag_end (hN : 0 < N) (hX : Unit X) (hq : N ≤ q) : ¬ Flag X N q := fun h => by
  obtain ⟨p, hp⟩ := h.2.2
  have h1 := gp_mono N hq
  rw [gp_self hN] at h1
  exact absurd (h1.trans hp.1) (not_le.2 (hX p).2)

/-- A block with less than one observation per cell has a point that is not flagged. -/
theorem free_point (hlr : l < r) (h : cnt X N l r < (r:ℝ) - l) : ∃ t, l ≤ t ∧ t < r ∧ ¬ Flag X N t := by
  by_contra hc
  push Not at hc
  have key : ∀ m, l + m ≤ r → (m:ℝ) ≤ cnt X N l (l+m) := by
    intro m
    induction m with
    | zero => intro _; exact_mod_cast cnt_nonneg X N l (l+0)
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := occ_cnt (hc (l+m) (by omega) (by omega)).2.2
      have h3 := cnt_add (show l ≤ l+m by omega) (show l+m ≤ l+(m+1) by omega) X N
      rw [h3]; push_cast; rw [← add_assoc]; linarith
  have h1 := key (r-l) (by omega)
  rw [show l + (r-l) = r by omega, Nat.cast_sub hlr.le] at h1
  linarith

/-- Sum of the ranges at the knots strictly inside a block. -/
def inn (f f' : ℝ → ℝ) (S : Finset ℕ) (N l r : ℕ) (X : Fin n → ℝ) : ℝ :=
  knotSum (rul f f' S X N) (fun i q j => if l < q ∧ q < r then ph (al f f' N) i q j else 0) N

theorem inn_nonneg (S : Finset ℕ) (N l r : ℕ) (X : Fin n → ℝ) : 0 ≤ inn f f' S N l r X :=
  knotSum_nonneg fun i k j _ _ _ => by split_ifs; exacts [ph_nonneg _ _ _ _, le_rfl]

theorem inn_le (hD : Dens f f') (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0) (S : Finset ℕ) (l r : ℕ)
    (X : Fin n → ℝ) : inn f f' S N l r X ≤ 1/8 := by
  have := var_al hD hN h1
  exact (knotSum_cut (ph_nonneg _) _).trans ((ph_sum _ _ _).trans (by linarith))

section main
variable (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0)
include hD hn hN h1

/-- The points of the block may be put anywhere: a bound without a knot at k. -/
theorem price_block (hbig : 162 * top f' < N/n) (hZ : Unit Z) (hm : Mixed X Z N l k r) (hlk : l < k)
    (hkr : k < r) (hr : r ≤ N) {S S' : Finset ℕ} (hS : ∀ q, q ≠ k → (q ∈ S' ↔ q ∈ S))
    (hc : N/n * cnt X N l r ≤ 162 * top f' * ((r:ℝ) - l)) :
    opt (rul f f' S' X N) N ≤ opt (rul f f' S Z N) N +
      240 * ((r:ℝ) - l) * inn f f' S N (l-1) (r+1) Z := by
  have ht := thk_ge f'
  have ht' := top_ge f'
  have hb := one_le_len (hlk.trans hkr)
  have hV := var_al hD hN h1
  have hX : Unit X := fun i => by
    have := (hm.mem hlk.le hkr.le (Or.inl (Nat.zero_le _)) (Or.inr (Or.inr hr)) i).1
    rw [gp_zero, gp_self hN] at this
    exact this (hZ i)
  obtain ⟨t, t1, t2, t3⟩ := free_point (X := X) (N := N) (hlk.trans hkr) (by
    have hP : 0 < (N:ℝ)/n := by positivity
    refine lt_of_mul_lt_mul_left (hc.trans_lt ?_) hP.le
    exact mul_lt_mul_of_pos_right hbig (by linarith))
  have flag (q : ℕ) (hq : q ≤ l-1 ∨ r+1 ≤ q) : Flag Z N q ↔ Flag X N q :=
    hm.flag hlk.le hkr.le (by omega)
  -- sums inside the block
  have cb {Y : Fin n → ℝ} (hY : N/n * cnt Y N l r ≤ 162 * top f' * ((r:ℝ) - l)) {q : ℕ} (hlq : l ≤ q)
      (hqr : q ≤ r) : psum (ga f f' Y N) q - psum (ga f f' Y N) l ≤ 81/16*((r:ℝ) - l) ∧
        -(1/32 * ((r:ℝ) - l)) ≤ psum (ga f f' Y N) q - psum (ga f f' Y N) l := by
    rw [ga_sub hn Y N hlq]
    have a1 : N/n * cnt Y N l q ≤ 162 * top f' * ((r:ℝ) - l) :=
      (mul_le_mul_of_nonneg_left (cnt_mono le_rfl hqr _ _) (by positivity)).trans hY
    have a2 : (thk f')⁻¹ * (N/n * cnt Y N l q) ≤ 81/16*((r:ℝ) - l) := by
      rw [inv_mul_le_iff₀ (by positivity)]
      refine a1.trans (le_of_eq ?_)
      unfold thk; ring
    have a3 : 0 ≤ (thk f')⁻¹ * (N/n * cnt Y N l q) := by have := cnt_nonneg Y N l q; positivity
    have a4 : 0 ≤ psum (al f f' N) q - psum (al f f' N) l ∧
        psum (al f f' N) q - psum (al f f' N) l ≤ 1/32*((r:ℝ) - l) := by
      rcases hlq.eq_or_lt with rfl | h
      · rw [sub_self]; exact ⟨le_rfl, by linarith⟩
      · have h3 := slope_mem (al_mem hD) h (hqr.trans hr)
        have h4 := len_pos h
        have h5 : (q:ℝ) ≤ r := by exact_mod_cast hqr
        rw [MeshExcess.slope, le_div_iff₀ h4, div_le_iff₀ h4] at h3
        constructor <;> linarith
    constructor <;> linarith
  have hcZ : N/n * cnt Z N l r ≤ 162 * top f' * ((r:ℝ) - l) := by
    rwa [hm.cnt hlk.le hkr.le (Or.inl le_rfl) (Or.inr (Or.inr le_rfl))]
  have el := hm.psum (f := f) (f' := f') hn hlk.le hkr.le (Or.inl (le_refl l))
  -- the length of the wider block
  have w1 : (r:ℝ) - l ≤ ((r+1:ℕ):ℝ) - ((l-1:ℕ):ℝ) := by
    have : ((l-1:ℕ):ℝ) ≤ l := by exact_mod_cast Nat.sub_le l 1
    push_cast; linarith
  have w2 : ((r+1:ℕ):ℝ) - ((l-1:ℕ):ℝ) ≤ 2*((r:ℝ) - l) := by
    have e1 : (l:ℝ) ≤ ((l-1:ℕ):ℝ) + 1 := by exact_mod_cast (show l ≤ l-1+1 by omega)
    have e2 : (l:ℝ) + 2 ≤ r := by exact_mod_cast (show l + 2 ≤ r by omega)
    push_cast; linarith
  have main {R : ℕ} (hrR : r ≤ R) (hR1 : R ≤ r+1) (hRN : R ≤ N) (hw1 : (r:ℝ) - l ≤ (R:ℝ) - ((l-1:ℕ):ℝ))
      (hflag : ∀ q, R ≤ q → (Flag Z N q ↔ Flag X N q)) :
      opt (rul f f' S' X N) N ≤ opt (rul f f' S Z N) N +
        120 * ((R:ℝ) - ((l-1:ℕ):ℝ)) * inn f f' S N (l-1) R Z := by
    have := no_knots (T := 6) (α := al f f' N) (g := ga f f' Z N) (g' := ga f f' X N) (w := price S Z N)
      (w' := price S' X N) (l := l-1) (r := R) (M := N) (t := t) (price_nonneg _ _ _)
      (by omega) (by omega) (by unfold price; exact ite_eq_right fun h => t3 h.1) (by omega) hRN (by norm_num)
      (fun q hq => (hm.psum hn hlk.le hkr.le (by omega)).symm) (fun q hq => by
        have h3 : Flag Z N q ↔ Flag X N q := hq.elim (fun h => flag q (Or.inl h)) (hflag q)
        have h4 : q ≠ k := by omega
        unfold price; simp only [h3, hS q h4])
      (fun q hq => ⟨(al_mem hD q hq).1, (al_mem hD q hq).2.trans (by norm_num)⟩)
      (fun q hq hq0 => (rul_slope hD hn hN h1 hZ hq hq0).trans (by norm_num)) (by linarith)
      (fun q hlq hqr => by
        have a1 := cb hcZ (q := q) (by omega) (by omega)
        have a2 := cb hc t1 t2.le
        rw [el] at a1
        rw [abs_le]; constructor <;> linarith)
    rw [show (20:ℝ)*6 = 120 by norm_num] at this
    exact this
  have i0 := inn_nonneg (f := f) (f' := f') S N (l-1) (r+1) Z
  rcases hr.eq_or_lt with h | h
  · have h2 := main (R := r) le_rfl (by omega) hr (by
      have : ((l-1:ℕ):ℝ) ≤ l := by exact_mod_cast Nat.sub_le l 1
      linarith) fun q hq => iff_of_false (flag_end hN hZ (by omega)) (flag_end hN hX (by omega))
    have h3 : inn f f' S N (l-1) r Z ≤ inn f f' S N (l-1) (r+1) Z := knotSum_mono fun i q j _ _ _ => by
      have := ph_nonneg (al f f' N) i q j
      split_ifs with a b
      · exact le_rfl
      · exact absurd ⟨a.1, by omega⟩ b
      · exact this
      · exact le_rfl
    refine h2.trans (add_le_add le_rfl (mul_le_mul ?_ h3 (inn_nonneg _ _ _ _ _) (by positivity)))
    push_cast at w2 ⊢; linarith
  · refine (main (R := r+1) (by omega) le_rfl h w1 fun q hq => flag q (Or.inr hq)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ i0))
    linarith

/-- **A flagged knot k of X that is not flagged in Z.** -/
theorem price_le (hbig : 162 * top f' < N/n) (hX : Unit X) (hm : Mixed X Z N l k r) (hlk : l < k) (hkr : k < r) (hr : r ≤ N)
    (hc : N/n * cnt X N l r ≤ 162 * top f' * ((r:ℝ) - l))
    (hk : On (rul f f' (insert k S) X N) N k) (hl : prev (rul f f' (insert k S) X N) k ≤ l)
    (hj : ∀ q, On (rul f f' (insert k S) X N) N q → q ≤ k ∨ r ≤ q) (hZk : ¬ Flag Z N k)
    (hZl : ¬ Flag Z N l) (hZr : ¬ Flag Z N r) :
    opt (rul f f' (S.erase k) X N) N ≤ opt (rul f f' (insert k S) X N) N +
      240 * ((r:ℝ) - l) * inn f f' S N (l-1) (r+1) Z := by
  have hZ := hm.unit hN hlk.le hkr.le hr hX
  refine (price_block hD hn hN h1 hbig hZ hm hlk hkr hr (S := S) (S' := S.erase k)
    (fun q hq => by simp [hq]) hc).trans (add_le_add_left ?_ _)
  refine opt_le_of_chain fun a ha ha0 => ?_
  have key : ∀ q, On (rul f f' (insert k S) X N) N q → q ≤ l ∨ q = k ∨ r ≤ q := fun q hq => by
    rcases hj q hq with h | h
    · rcases h.eq_or_lt with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl ((hk.pred hq h).trans hl)
    · exact Or.inr (Or.inr h)
  have pr : ∀ q, On (rul f f' (insert k S) X N) N q → price S Z N q ≤ price (insert k S) X N q :=
    fun q hq => by
    by_cases hF : Flag Z N q
    swap
    · have e : price S Z N q = 0 := by unfold price; exact ite_eq_right fun h => hF h.1
      rw [e]; exact price_nonneg _ _ _ _
    · have h : q ≠ k := fun e => hZk (e ▸ hF)
      have h2 : q ≠ l := fun e => hZl (e ▸ hF)
      have h4 : q ≠ r := fun e => hZr (e ▸ hF)
      have h3 := hm.flag hlk.le hkr.le (q := q) (by have := key q hq; omega)
      unfold price; simp only [h3, Finset.mem_insert, h, false_or, le_refl]
  have h2 := ha.step ha0
  have e1 := hm.psum (f := f) (f' := f') hn hlk.le hkr.le (key a ha)
  have e2 := hm.psum (f := f) (f' := f') hn hlk.le hkr.le (key _ h2)
  have p1 := pr a ha
  have p2 := pr _ h2
  change pen 1 (al f f' N) (ga f f' Z N) _ _ + _ ≤ pen 1 (al f f' N) (ga f f' X N) _ _ + _
  unfold pen base
  rw [e1, e2]
  exact add_le_add le_rfl (add_le_add p2 p1)

end main

/-- Without the flag nothing changes. -/
theorem price_same (h : ¬ Flag X N k) : rul f f' (S.erase k) X N = rul f f' (insert k S) X N := by
  have : price (S.erase k) X N = price (insert k S) X N := by
    funext q
    unfold price
    by_cases hq : q = k
    · subst hq; rw [ite_eq_right (fun a => h a.1), ite_eq_right (fun a => h a.1)]
    · simp [hq]
  unfold rul; rw [this]

/-- Without a knot at k there is no price. -/
theorem price_off (h : ¬ On (rul f f' (insert k S) X N) N k) :
    opt (rul f f' (S.erase k) X N) N ≤ opt (rul f f' (insert k S) X N) N := by
  refine opt_le_of_chain fun a ha ha0 => ?_
  have pr : ∀ q, On (rul f f' (insert k S) X N) N q →
      price (S.erase k) X N q = price (insert k S) X N q := fun q hq => by
    have : q ≠ k := fun e => h (e ▸ hq)
    unfold price; simp [this]
  unfold rul ruled at *
  rw [pr a ha, pr _ (ha.step ha0)]

end OracleCount.MenuOrder
