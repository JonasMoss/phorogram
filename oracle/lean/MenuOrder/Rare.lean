import MenuOrder.Wild

/-! # Flagged knots are rare: one knot and one level

The mean of range times squared noise at the knot k, at level m, is at most a small multiple of the
mean range at the knots near k (`rare_knot`). -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {k m q R : ℕ} {A Λ : ℝ} {α : ℕ → ℝ} {Re : ℕ → Prop}

/-- Sums up to a point outside the window, or up to k, do not change. -/
theorem psum_fresh (hn : 0 < n) {X : Fin n → ℝ} {Y : Fin n → ℝ × ℝ}
    (hY : Inside N k R Y) (hq : q + R ≤ k ∨ k + R ≤ q ∨ q = k) :
    psum (noi f (fresh N k R X Y) N) q = psum (noi f X N) q := by
  rw [psum_noi, psum_noi, dev_eq hn, dev_eq hn]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hY i
  have h0 := gp_nonneg N (k-R)
  have h1 := gp_nonneg N k
  have key : fresh N k R X Y i ∈ Ico 0 (gp N q) ↔ X i ∈ Ico 0 (gp N q) := by
    have a1 : gp N k ≤ gp N q ∨ gp N q ≤ gp N (k-R) := by
      rcases hq with h | h | h
      · exact Or.inr (gp_mono N (by omega))
      · exact Or.inl (gp_mono N (by omega))
      · exact Or.inl (gp_mono N h.ge)
    have a2 : gp N (k+R) ≤ gp N q ∨ gp N q ≤ gp N k := by
      rcases hq with h | h | h
      · exact Or.inr (gp_mono N (by omega))
      · exact Or.inl (gp_mono N h)
      · exact Or.inr (gp_mono N h.le)
    have b1 {x : ℝ} (hx : x ∈ lset N k R) : x ∈ Ico 0 (gp N q) ↔ gp N k ≤ gp N q := by
      refine ⟨fun h => ?_, fun h => ⟨h0.trans hx.1, hx.2.trans_le h⟩⟩
      rcases a1 with h' | h'
      · exact h'
      · exact absurd (h.2.trans_le h') hx.1.not_gt
    have b2 {x : ℝ} (hx : x ∈ rset N k R) : x ∈ Ico 0 (gp N q) ↔ gp N (k+R) ≤ gp N q := by
      refine ⟨fun h => ?_, fun h => ⟨h1.trans hx.1, hx.2.trans_le h⟩⟩
      rcases a2 with h' | h'
      · exact h'
      · exact absurd (h.2.trans_le h') hx.1.not_gt
    unfold fresh redraw renew
    split_ifs with h2 h3
    · rw [b1 h2, b1 hi.1]
    · rw [b2 h3, b2 hi.2]
    · exact Iff.rfl
  by_cases h : X i ∈ Ico 0 (gp N q)
  · rw [indicator_of_mem h, indicator_of_mem (key.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt key.1 h)]

/-- Sums inside the window. -/
theorem psum_diff {g Z : ℕ → ℝ} (hR : R ≤ k)
    (h : ∀ q, (q + R ≤ k ∨ k + R ≤ q ∨ q = k) → psum Z q = psum g q) (q : ℕ) :
    |psum g q - psum Z q| ≤ √(2*R*(wsq k R g + wsq k R Z)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have hw1 := wsq_nonneg k R g
  have hw2 := wsq_nonneg k R Z
  by_cases hq : q + R ≤ k ∨ k + R ≤ q ∨ q = k
  · rw [h q hq, sub_self, zero_pow two_ne_zero]; positivity
  push Not at hq
  -- the cells between q and k
  obtain ⟨a, b, ha, hab, hb, hc, e⟩ : ∃ a b, k-R ≤ a ∧ a ≤ b ∧ b ≤ k+R ∧ b ≤ a + R ∧
      (psum g q - psum Z q)^2 = (∑ l ∈ Finset.Ico a b, (g l - Z l))^2 := by
    have hk := h k (Or.inr (Or.inr rfl))
    rcases le_total q k with h1 | h1
    · refine ⟨q, k, by omega, h1, by omega, by omega, ?_⟩
      rw [Finset.sum_sub_distrib, Finset.sum_Ico_eq_sub _ h1, Finset.sum_Ico_eq_sub _ h1]
      change _ = ((psum g k - psum g q) - (psum Z k - psum Z q))^2
      rw [hk]; ring
    · refine ⟨k, q, by omega, h1, by omega, by omega, ?_⟩
      rw [Finset.sum_sub_distrib, Finset.sum_Ico_eq_sub _ h1, Finset.sum_Ico_eq_sub _ h1]
      change _ = ((psum g q - psum g k) - (psum Z q - psum Z k))^2
      rw [hk]; ring
  rw [e]
  have h2 : ∑ l ∈ Finset.Ico a b, (g l - Z l)^2 ≤ 2*(wsq k R g + wsq k R Z) := by
    rw [wsq_eq, wsq_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha hb)
      fun _ _ _ => sq_nonneg _).trans (Finset.sum_le_sum fun l _ => ?_)
    nlinarith [sq_nonneg (g l + Z l)]
  have h3 : ((Finset.Ico a b).card : ℝ) ≤ R := by
    rw [Nat.card_Ico]; exact_mod_cast (show b - a ≤ R by omega)
  calc _ ≤ ((Finset.Ico a b).card : ℝ) * ∑ l ∈ Finset.Ico a b, (g l - Z l)^2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ R * (2*(wsq k R g + wsq k R Z)) := by
        refine mul_le_mul h3 h2 ?_ (Nat.cast_nonneg _); positivity
    _ = _ := by ring

/-- Marks away from the window do not change. -/
theorem mark_fresh {g Z : ℕ → ℝ}
    (h : ∀ q, (q + R ≤ k ∨ k + R ≤ q ∨ q = k) → psum Z q = psum g q) (q : ℕ)
    (hq : q + R < k ∨ k + R < q) : mark A Z q = mark A g q := by
  have e (l : ℕ) (hl : l + 1 + R ≤ k ∨ k + R ≤ l) : Z l = g l := by
    have h1 := h l (by omega)
    have h2 := h (l+1) (by omega)
    rw [psum_succ, psum_succ, h1] at h2
    linarith
  unfold mark
  by_cases h0 : q = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [e (q-1) (by omega), e q (by omega)]

theorem cell2_le_wsq (g : ℕ → ℝ) (hR : 1 ≤ R) (hk : R ≤ k) : cell2 g k ≤ wsq k R g := by
  have h1 := Finset.single_le_sum (f := fun l => g l ^ 2) (fun _ _ => sq_nonneg _)
    (show k-1 ∈ lblock k R by simp only [lblock, Finset.mem_Ico]; omega)
  have h2 := Finset.single_le_sum (f := fun l => g l ^ 2) (fun _ _ => sq_nonneg _)
    (show k ∈ rblock k R by simp only [rblock, Finset.mem_Ico]; omega)
  unfold cell2 wsq; exact add_le_add h1 h2

/-- Constant of one comparison. -/
def ccm (f' : ℝ → ℝ) (σ : ℝ) (A : ℝ) : ℝ := 15 + 12 * csz f' σ A

theorem csz_pos (f' : ℝ → ℝ) (σ : ℝ) (hA : 0 ≤ A) : 0 < csz f' σ A := by
  have := cfr_nonneg f' σ hA 1; unfold csz; positivity

theorem ccm_pos (f' : ℝ → ℝ) (σ : ℝ) (hA : 0 ≤ A) : 0 < ccm f' σ A := by
  have := csz_pos f' σ hA; unfold ccm; positivity

/-- The bound for one pair of samples. -/
theorem rare_point (w : Window f f' σ n N k (16^m)) (hA : 0 ≤ A) (hΛ : 2*Λ*(16^m+1) ≤ 1)
    {X : Fin n → ℝ} {Y : Fin n → ℝ × ℝ} (hY : Inside N k (16^m) Y)
    (hX : noi f X N ∈ levelSet A Λ α Re N k m)
    (hZ : fresh N k (16^m) X Y ∈ tameSet f f' σ n N A k m) :
    jump A α k N (noi f X N) * cell2 (noi f X N) k ≤
      nearby A α k (16^m) N (noi f (fresh N k (16^m) X Y) N) *
        (ccm f' σ A * (16^m)^2 * (1 + wsq k (16^m) (noi f X N))^2) := by
  obtain ⟨-, h1, h2, h3, -, -⟩ := hX
  obtain ⟨h4, h5⟩ := hZ
  set g := noi f X N
  set Z := noi f (fresh N k (16^m) X Y) N
  obtain ⟨i, j, hi, hj, hjN, -, he, hb⟩ := room (R := 16^m) h1 (by
    push_cast; refine le_trans ?_ hΛ; gcongr)
  have hs : ∀ q, (q + 16^m ≤ k ∨ k + 16^m ≤ q ∨ q = k) → psum Z q = psum g q :=
    fun q hq => psum_fresh w.n_pos hY hq
  have hR := w.left
  have hR1 := w.pos
  have hc := compare (α := α) (by omega) hs (fun q hq => mark_fresh hs q hq)
    (psum_diff hR hs) h3 h4 hi hj hjN hb
  rw [← he] at hc
  have hw := wsq_nonneg k (16^m) g
  have hwZ := wsq_nonneg k (16^m) Z
  have hn := nearby_nonneg A α k (16^m) N Z
  have hcs := csz_pos f' σ hA
  have hr : (1:ℝ) ≤ 16^m := one_le_pow₀ (by norm_num)
  rw [Real.sq_sqrt (by positivity)] at hc
  push_cast at hc h5
  set Q := wsq k (16^m) g with hQ
  set r : ℝ := 16^m with hrdef
  have h7 : 3 + 6*(2*r*(Q + wsq k (16^m) Z)) ≤ ccm f' σ A * r^2 * (1+Q) := by
    have h8 : 6*(2*r*(Q + wsq k (16^m) Z)) ≤ 6*(2*r*(Q + csz f' σ A * r)) := by gcongr
    have h9 : r ≤ r^2 := by nlinarith
    have h10 : r*Q ≤ r^2*Q := mul_le_mul_of_nonneg_right h9 hw
    have h11 : 1 ≤ r^2 := by nlinarith
    have h12 : 0 ≤ r^2*Q := by positivity
    have h13 : 0 ≤ csz f' σ A * (r^2*Q) := by positivity
    unfold ccm
    nlinarith
  have h8 : cell2 g k ≤ 1 + Q := by have := cell2_le_wsq g hR1 hR; linarith
  calc _ ≤ (ccm f' σ A * r^2 * (1+Q) * nearby A α k (16^m) N Z) * (1+Q) := by
        refine mul_le_mul (hc.trans (mul_le_mul_of_nonneg_right h7 hn)) h8 (cell2_nonneg _ _) ?_
        have := ccm_pos f' σ hA; positivity
    _ = _ := by ring

/-! ### Measurability and bounds -/

theorem base_meas (α : ℕ → ℝ) (i j : ℕ) : Measurable fun g : ℕ → ℝ => base α g i j := by
  unfold base psum; fun_prop

theorem mark_meas' (A : ℝ) (k : ℕ) : Measurable fun g : ℕ → ℝ => mark A g k := by
  unfold mark
  exact Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite
    ((measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))))
      measurable_const measurable_const)

theorem taxed_meas (A : ℝ) (α : ℕ → ℝ) (i j : ℕ) : Measurable fun g : ℕ → ℝ => taxed A α g i j := by
  unfold taxed
  exact ((base_meas α i j).add_const _).add (((mark_meas' A i).add (mark_meas' A j)).const_mul _)

theorem jump_meas (A : ℝ) (α : ℕ → ℝ) (k M : ℕ) : Measurable (jump A α k M) :=
  knotSum_measurable (h := fun _ i q j => if q = k then osc α i q + osc α q j else 0)
    (fun i j => taxed_meas A α i j) (fun _ _ _ => measurable_const) M

theorem nearby_meas (A : ℝ) (α : ℕ → ℝ) (k R M : ℕ) : Measurable (nearby A α k R M) :=
  knotSum_measurable (h := fun _ i q j =>
    if k ≤ q + R ∧ q ≤ k + R then osc α i q + osc α q j else 0)
    (fun i j => taxed_meas A α i j) (fun _ _ _ => measurable_const) M

theorem levelSet_meas (A Λ : ℝ) (α : ℕ → ℝ) (Re : ℕ → Prop) (M k m : ℕ) :
    MeasurableSet (levelSet A Λ α Re M k m) := by
  have e : levelSet A Λ α Re M k m = {_g | Re k} ∩ ({g | 0 < jump A α k M g} ∩
      ({g | jump A α k M g ≤ Λ} ∩ ({g | mark A g k = 1} ∩ (calmL A k m ∩ rareL A k m)))) := rfl
  rw [e]
  exact (MeasurableSet.const _).inter (((measurableSet_lt measurable_const (jump_meas A α k M))).inter
    ((measurableSet_le (jump_meas A α k M) measurable_const).inter
      ((measurableSet_eq_fun (mark_meas' A k) measurable_const).inter
        ((calmL_measurable A k m).inter (rareL_measurable A k m)))))

theorem levelT_meas (A Λ : ℝ) (α : ℕ → ℝ) (Re : ℕ → Prop) (M k m : ℕ) :
    Measurable (levelT A Λ α Re M k m) :=
  Measurable.ite (levelSet_meas A Λ α Re M k m)
    ((jump_meas A α k M).mul (by unfold cell2; fun_prop)) measurable_const

/-- The noise of the window is bounded, uniformly in the sample. -/
theorem wsq_bdd (w : Window f f' σ n N k R) : ∃ C, ∀ X : Fin n → ℝ, wsq k R (noi f X N) ≤ C := by
  have := w.dens.prob
  have h : ∀ l ∈ Finset.Ico (k-R) (k+R), ∃ C, ∀ X : Fin n → ℝ, noi f X N l ^ 2 ≤ C := fun l hl => by
    have hl' : l + 1 ≤ N := by have := Finset.mem_Ico.1 hl; have := w.right; omega
    obtain ⟨C, hC⟩ := (noi_tame w.dens w.n_pos w.cells l.le_succ hl').bdd
    refine ⟨(C / nu n N)^2, fun X => ?_⟩
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [noi, abs_div, abs_of_pos (nu_pos w.n_pos w.cells)]
    exact div_le_div_of_nonneg_right (hC X) (nu_pos w.n_pos w.cells).le
  choose! C hC using h
  refine ⟨∑ l ∈ Finset.Ico (k-R) (k+R), C l, fun X => ?_⟩
  rw [wsq_eq]
  exact Finset.sum_le_sum fun l hl => hC l hl X

/-- **One knot and one level.** -/
theorem rare_knot (w : Window f f' σ n N k (16^m)) (h400 : A = 400 * (wid σ * top f')) (hm : 1 ≤ m)
    (hΛ : 2*Λ*(16^m+1) ≤ 1) :
    ∫ X, levelT A Λ α Re N k m (noi f X N) ∂iidLaw (densLaw f) n ≤
      2*(ccm f' σ A * (16^m)^2 * (cinn f' σ A * (1/2:ℝ)^(32*(m-1)) * ((16:ℝ)^m)^4)) *
        ∫ X, nearby A α k (16^m) N (noi f X N) ∂iidLaw (densLaw f) n := by
  have hprob := w.dens.prob
  have ht := top_ge f'
  have hq := wid_ge σ
  have hqt : 2 ≤ wid σ * top f' := by nlinarith
  have hA0 : 0 < A := by rw [h400]; linarith
  have hcc := ccm_pos f' σ hA0.le
  have hci := cinn_pos f' σ hA0.le
  obtain ⟨C, hC⟩ := wsq_bdd w
  have hC0 : 0 ≤ C := (wsq_nonneg _ _ _).trans (hC 0)
  have hV := var_nonneg α N
  have hz := noi_meas f n N
  have hR := w.left
  have hR1 := w.pos
  set r : ℝ := 16^m with hr
  have hr0 : 0 < r := by positivity
  let W (g : ℕ → ℝ) : ℝ := ccm f' σ A * r^2 *
    ((1 + wsq k (16^m) g)^2 * (if g ∈ rareL A k m then 1 else 0))
  have hWm : Measurable W := ((((wsq_measurable k (16^m)).const_add 1).pow_const 2).mul
    (Measurable.ite (rareL_measurable A k m) measurable_const measurable_const)).const_mul _
  have hW0 (g) : 0 ≤ W g := by simp only [W]; split_ifs <;> positivity
  have hW1 (X : Fin n → ℝ) : W (noi f X N) ≤ ccm f' σ A * r^2 * (1 + C)^2 := by
    simp only [W]
    have h1 := wsq_nonneg k (16^m) (noi f X N)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : (1 + wsq k (16^m) (noi f X N))^2 ≤ (1+C)^2 := by have := hC X; gcongr
    split_ifs
    · rw [mul_one]; exact h2
    · rw [mul_zero]; positivity
  have F1 (X : Fin n → ℝ) : levelT A Λ α Re N k m (noi f X N) ≤ 2*var α N * C := by
    unfold levelT; split_ifs
    · exact mul_le_mul (jump_le_var _ _ _ _ _) ((cell2_le_wsq _ hR1 hR).trans (hC X))
        (cell2_nonneg _ _) (by positivity)
    · positivity
  set K := 2*var α N * C + 2*var α N + ccm f' σ A * r^2 * (1 + C)^2 with hK
  have k1 : 0 ≤ 2*var α N * C := by positivity
  have k2 : 0 ≤ ccm f' σ A * r^2 * (1 + C)^2 := by positivity
  refine exchange (U := lset N k (16^m)) (V := rset N k (16^m)) (K := K)
    (F := fun X => levelT A Λ α Re N k m (noi f X N))
    (N := fun X => nearby A α k (16^m) N (noi f X N)) (W := fun X => W (noi f X N))
    (𝒞 := {X | noi f X N ∈ calmL A k m}) (G := tameSet f f' σ n N A k m)
    measurableSet_Ico measurableSet_Ico (sets_disjoint _ _ _) w.lne w.rne
    ((levelT_meas _ _ _ _ _ _ _).comp hz) ((nearby_meas _ _ _ _ _).comp hz) (hWm.comp hz)
    (hz (calmL_measurable _ _ _)) (tameSet_meas f f' σ n N A k m) (fun X => levelT_nonneg _ _ _ _ _ _ _ _)
    (fun X => nearby_nonneg _ _ _ _ _ _) (fun X => hW0 _) (fun X => (F1 X).trans (by linarith))
    (fun X => (nearby_le _ _ _ _ _ _).trans (by linarith)) (fun X => (hW1 X).trans (by linarith))
    (by positivity) (fun X hX => ?_) (fun X Y hY => ?_) (fun X Y hY hX hZ => ?_)
    (fun X hX => good_half w hA0.le hm hX h400) (fun X hX => ?_)
  · have : noi f X N ∉ levelSet A Λ α Re N k m := fun h => hX h.2.2.2.2.1
    simp only [levelT, ite_eq_right this]
  · have hs := fun q hq => psum_fresh (f := f) (X := X) (q := q) w.n_pos hY hq
    have e1 : ∑ l ∈ lblock k (16^m), noi f (fresh N k (16^m) X Y) N l =
        ∑ l ∈ lblock k (16^m), noi f X N l := by
      rw [lblock, Finset.sum_Ico_eq_sub _ (Nat.sub_le _ _), Finset.sum_Ico_eq_sub _ (Nat.sub_le _ _)]
      change psum _ k - psum _ (k-16^m) = psum _ k - psum _ (k-16^m)
      rw [hs k (Or.inr (Or.inr rfl)), hs (k-16^m) (Or.inl (by omega))]
    have e2 : ∑ l ∈ rblock k (16^m), noi f (fresh N k (16^m) X Y) N l =
        ∑ l ∈ rblock k (16^m), noi f X N l := by
      rw [rblock, Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _),
        Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _)]
      change psum _ (k+16^m) - psum _ k = psum _ (k+16^m) - psum _ k
      rw [hs k (Or.inr (Or.inr rfl)), hs (k+16^m) (Or.inr (Or.inl le_rfl))]
    change noi f (fresh N k (16^m) X Y) N ∈ calmL A k m ↔ noi f X N ∈ calmL A k m
    simp only [calmL, calm, mem_ofPred_eq, e1, e2]
  · by_cases hl : noi f X N ∈ levelSet A Λ α Re N k m
    · have h1 := rare_point w hA0.le hΛ hY hl hZ
      simp only [levelT, ite_eq_left hl, W, ite_eq_left hl.2.2.2.2.2, mul_one]
      exact h1
    · simp only [levelT, ite_eq_right hl]
      exact mul_nonneg (nearby_nonneg _ _ _ _ _ _) (hW0 _)
  · simp only [W]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (inner_le w hA0 hm hX) (by positivity)

end OracleCount.MenuOrder
