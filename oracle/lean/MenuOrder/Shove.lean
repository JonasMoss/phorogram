import MenuOrder.Sum

/-! # Moving the odd knots across an empty cell

With the rule for flagged points, every odd knot of the best chain has an empty cell on one side. The
knot moves across this cell to an even point. All moves together cost at most 1 (`shove`). -/

open Set
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {α g : ℕ → ℝ} {c : ℕ → ℕ → ℝ} {i j k q m M : ℕ} {X : Fin n → ℝ}

theorem knotSum_mono_on {h h' : ℕ → ℕ → ℕ → ℝ} (hh : ∀ j, On c M j → 0 < j → 0 < prev c j →
    h (prev c (prev c j)) (prev c j) j ≤ h' (prev c (prev c j)) (prev c j) j) :
    knotSum c h M ≤ knotSum c h' M := by
  revert hh
  induction M using chain_ind c with
  | h0 => intro _; simp only [knotSum_zero, le_refl]
  | hs M hM ih =>
    intro hh
    rw [knotSum_pos c h hM, knotSum_pos c h' hM]
    refine add_le_add (ih fun j h1 h2 => hh j ((On.top.step hM).trans h1) h2) ?_
    split_ifs with h0
    · exact hh M On.top hM h0
    · exact le_rfl

/-- Terms at the ends of the bins, sorted by knots. -/
theorem ends_eq (e : ℕ → ℕ → ℕ → ℝ) (h0 : ∀ i j, e i j 0 = 0) (hM : 0 < M) :
    binSum c (fun i j => e i j j - e i j i) M =
      knotSum c (fun i k j => e i k k - e k j k) M + e (prev c M) M M := by
  induction M using chain_ind c with
  | h0 => omega
  | hs M _ ih =>
    rw [binSum_pos _ _ hM, knotSum_pos _ _ hM]
    rcases Nat.eq_zero_or_pos (prev c M) with h | h
    · rw [ite_eq_right (by omega), h, binSum_zero, knotSum_zero, h0]; ring
    · rw [ih h, ite_eq_left h]; ring

/-- A chain with all knots moved. -/
theorem opt_moved (C : ℕ → ℕ → ℝ) (ρ : ℕ → ℕ) (h0 : ρ 0 = 0)
    (h : ∀ j, On c M j → 0 < j → ρ (prev c j) < ρ j) :
    opt C (ρ M) ≤ binSum c (fun i j => C (ρ i) (ρ j)) M := by
  revert h
  induction M using chain_ind c with
  | h0 => intro _; rw [h0, opt_zero, binSum_zero]
  | hs M hM ih =>
    intro h
    rw [binSum_pos _ _ hM]
    have h1 := opt_le C (h M On.top hM)
    have h2 := ih fun j h1 h2 => h j ((On.top.step hM).trans h1) h2
    linarith

/-- One bin with both ends moved by at most one cell. -/
theorem moved_bin {i' j' : ℕ} (h : (4:ℝ) ≤ (j:ℝ) - i) (h' : i' < j') (hi : |(i':ℝ) - i| ≤ 1)
    (hj : |(j':ℝ) - j| ≤ 1) (hx : |psum g i' - psum g i| ≤ 1/32) (hy : |psum g j' - psum g j| ≤ 1/32)
    (hs : |MeshExcess.slope g i j| ≤ 1/4) :
    base α g i' j' ≤ pen 1 α g i j +
      ((quad α g (MeshExcess.slope α i j) (MeshExcess.slope g i j) j' -
        quad α g (MeshExcess.slope α i j) (MeshExcess.slope g i j) j) -
      (quad α g (MeshExcess.slope α i j) (MeshExcess.slope g i j) i' -
        quad α g (MeshExcess.slope α i j) (MeshExcess.slope g i j) i)) := by
  have hij : i < j := by
    have : (i:ℝ) < j := by linarith
    exact_mod_cast this
  have hl := len_pos hij
  have hl' := len_pos h'
  set a := MeshExcess.slope α i j with ha
  set s := MeshExcess.slope g i j with hsd
  have b1 := base_quad α g h' a s
  have b2 := base_quad α g hij a s
  rw [← ha, ← hsd, sub_self, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero] at b2
  have b3 : 0 ≤ ((j':ℝ) - i') * (MeshExcess.slope α i' j' - a)^2 := by positivity
  have e1 : ((j':ℝ) - i') * (MeshExcess.slope g i' j' - s)^2 =
      ((psum g j' - psum g i') - s*((j':ℝ) - i'))^2 / ((j':ℝ) - i') := by
    unfold MeshExcess.slope; field_simp
  have e2 : psum g j - psum g i = s * ((j:ℝ) - i) := by rw [hsd, MeshExcess.slope]; field_simp
  have e3 : (psum g j' - psum g i') - s*((j':ℝ) - i') = (psum g j' - psum g j) - (psum g i' - psum g i) -
      s * (((j':ℝ) - j) - ((i':ℝ) - i)) := by linarith
  have hv : |((j':ℝ) - j) - ((i':ℝ) - i)| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hsv : |s * (((j':ℝ) - j) - ((i':ℝ) - i))| ≤ 1/4*2 := by
    rw [abs_mul]; exact mul_le_mul hs hv (abs_nonneg _) (by norm_num)
  have h4 : ((psum g j' - psum g i') - s*((j':ℝ) - i'))^2 ≤ 1/2 := by
    rw [e3]
    have : |(psum g j' - psum g j) - (psum g i' - psum g i) - s * (((j':ℝ) - j) - ((i':ℝ) - i))| ≤ 9/16 :=
      (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hsv).trans (by linarith))
    have := sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    linarith
  have h5 : ((psum g j' - psum g i') - s*((j':ℝ) - i'))^2 / ((j':ℝ) - i') ≤ 1/((j:ℝ) - i) := by
    rw [div_le_div_iff₀ hl' hl]
    have := (abs_le.1 hv).1
    nlinarith
  unfold pen
  linarith

/-- The two bins at a knot that moves across an empty cell. -/
theorem moved_knot {q' : ℕ} {a s a' s' φ : ℝ} (h : (q' = q + 1 ∧ g q = -α q ∧ 0 ≤ α q ∧ α q ≤ 1/32) ∨
      (q' + 1 = q ∧ g q' = -α q' ∧ 0 ≤ α q' ∧ α q' ≤ 1/32) ∨ q' = q)
    (ha : |a| ≤ 1/32) (ha' : |a'| ≤ 1/32) (hs : |s| ≤ 1/4) (hs' : |s'| ≤ 1/4) (h1 : |a' - a| ≤ φ)
    (h2 : |s' - s| ≤ φ) :
    (quad α g a s q' - quad α g a s q) - (quad α g a' s' q' - quad α g a' s' q) ≤ φ := by
  have hφ : 0 ≤ φ := (abs_nonneg _).trans h1
  have key {l : ℕ} (hg : g l = -α l) (h0 : 0 ≤ α l) (h3 : α l ≤ 1/32) :
      |(quad α g a s (l+1) - quad α g a s l) - (quad α g a' s' (l+1) - quad α g a' s' l)| ≤ φ := by
    have e : (quad α g a s (l+1) - quad α g a s l) - (quad α g a' s' (l+1) - quad α g a' s' l) =
        (a' - a) * (2*α l - a - a') + (s' - s) * (2*α l + s + s') := by
      unfold quad; rw [psum_succ, psum_succ, psum_succ, hg]; push_cast; ring
    rw [e]
    have k1 : |2*α l - a - a'| ≤ 1/8 := by
      rw [abs_le] at ha ha' ⊢; constructor <;> linarith
    have k2 : |2*α l + s + s'| ≤ 9/16 := by
      rw [abs_le] at hs hs' ⊢; constructor <;> linarith
    calc _ ≤ |(a' - a) * (2*α l - a - a')| + |(s' - s) * (2*α l + s + s')| := abs_add_le _ _
      _ ≤ φ * (1/8) + φ * (9/16) := by rw [abs_mul, abs_mul]; gcongr
      _ ≤ φ := by linarith
  rcases h with ⟨rfl, hg, h0, h3⟩ | ⟨rfl, hg, h0, h3⟩ | rfl
  · exact (abs_le.1 (key hg h0 h3)).2
  · have := (abs_le.1 (key hg h0 h3)).1; linarith
  · simpa using hφ

/-- An empty cell. -/
theorem ga_empty (hn : 0 < n) {l : ℕ} (h : ¬ occ X N l) : ga f f' X N l = - al f f' N l := by
  have h1 := ga_sub (f := f) (f' := f') hn X N l.le_succ
  have h2 : cnt X N l (l+1) = 0 := Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h ⟨i, hi⟩) _
  rw [psum_succ, psum_succ, h2] at h1
  linarith

/-- The new place of a knot. -/
def shift (X : Fin n → ℝ) (N q : ℕ) : ℕ := if q % 2 = 0 then q else if occ X N q then q - 1 else q + 1

theorem shift_even (q : ℕ) : shift X N q % 2 = 0 := by unfold shift; split_ifs <;> omega

theorem shift_near (q : ℕ) : shift X N q ≤ q + 1 ∧ q ≤ shift X N q + 1 := by
  unfold shift; split_ifs <;> omega

variable (hD : Dens f f') (hn : 0 < n) (hm : 0 < m) (hN : N = 2*m) (h1 : ∀ x, 1 < x → f' x = 0)
  (hX : Unit X)
include hD hn hm hN h1 hX

/-- No flagged point is a knot. -/
theorem not_flagged (hq : On (rul f f' ∅ X N) N q) (hq0 : 0 < q) : ¬ Flag X N q := by
  intro hF
  have hN0 : 0 < N := by omega
  have pos : ∀ i j, i < j → 0 ≤ rul f f' ∅ X N i j := fun i j hij => by
    have := len_pos hij
    have := base_nonneg (al f f' N) (ga f f' X N) hij
    have := price_nonneg ∅ X N i; have := price_nonneg ∅ X N j
    unfold rul ruled pen; positivity
  have a1 := binSum_tail (rul f f' ∅ X N) hq
  rw [binSum_self, binSum_self] at a1
  have a2 : 0 ≤ binSum (rul f f' ∅ X N) (fun i j => if q ≤ i then rul f f' ∅ X N i j else 0) N :=
    binSum_nonneg fun i j hij _ => by split_ifs; exacts [pos i j hij, le_rfl]
  have a3 := opt_prev (rul f f' ∅ X N) hq0
  have a4 := opt_nonneg pos (prev (rul f f' ∅ X N) q)
  have hp := prev_lt (rul f f' ∅ X N) hq0
  have a5 : (N:ℝ) + 2 ≤ rul f f' ∅ X N (prev (rul f f' ∅ X N) q) q := by
    have := len_pos hp
    have b1 := base_nonneg (al f f' N) (ga f f' X N) hp
    have b2 := price_nonneg ∅ X N (prev (rul f f' ∅ X N) q)
    have b3 : price ∅ X N q = N + 2 := by unfold price; exact ite_eq_left ⟨hF, Finset.notMem_empty _⟩
    have b4 : 0 ≤ 1 * (1/((q:ℝ) - prev (rul f f' ∅ X N) q)) := by positivity
    unfold rul ruled pen at *; linarith
  have a6 := opt_le_one (rul f f' ∅ X N) hN0
  have a7 : rul f f' ∅ X N 0 N ≤ N + 1 := by
    have b1 : price ∅ X N 0 = 0 := by unfold price; exact ite_eq_right fun h => by have := h.1.1; omega
    have b2 : price ∅ X N N = 0 := by unfold price; exact ite_eq_right fun h => by have := h.1.1; omega
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN0
    have b3 : 1/((N:ℝ) - (0:ℕ)) ≤ 1 := by
      rw [Nat.cast_zero, sub_zero, div_le_one (by positivity)]; exact hN'
    have b4 : psum (fun l => al f f' N l ^ 2) N - psum (fun l => al f f' N l ^ 2) 0 ≤ N := by
      rw [psum_sub _ (Nat.zero_le N)]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun l hl => ?_).trans (by simp)
      have := al_mem hD l (Finset.mem_Ico.1 hl).2
      nlinarith
    have b5 : ((psum (ga f f' X N) N - psum (ga f f' X N) 0)^2 -
        (psum (al f f' N) N - psum (al f f' N) 0)^2)/((N:ℝ) - (0:ℕ)) ≤ 0 := by
      rw [ga_total hD hn hN0 hX, psum_zero, sub_self, zero_pow two_ne_zero, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by simp)
    unfold rul ruled pen base
    rw [b1, b2]; linarith
  linarith

/-- **The best even knots.** -/
theorem shove : opt (fun i j => base (al f f' N) (ga f f' X N) (2*i) (2*j)) m ≤
    opt (rul f f' ∅ X N) N + 1 := by
  have hN0 : 0 < N := by omega
  set c := rul f f' ∅ X N with hc
  set α := al f f' N with hα
  set g := ga f f' X N with hg
  let ρ (q : ℕ) : ℕ := shift X N q
  have ρ0 : ρ 0 = 0 := by simp [ρ, shift]
  have ρN : ρ N = N := by simp only [ρ, shift]; rw [ite_eq_left (by omega)]
  have hV := var_al hD hN0 h1
  -- how a knot moves
  have mv (q : ℕ) (hq : On c N q) : (ρ q = q + 1 ∧ g q = -α q ∧ 0 ≤ α q ∧ α q ≤ 1/32) ∨
      (ρ q + 1 = q ∧ g (ρ q) = -α (ρ q) ∧ 0 ≤ α (ρ q) ∧ α (ρ q) ≤ 1/32) ∨ ρ q = q := by
    have hqN := hq.le
    by_cases h2 : q % 2 = 0
    · exact Or.inr (Or.inr (by simp only [ρ, shift]; rw [ite_eq_left h2]))
    by_cases h3 : occ X N q
    · have e : ρ q = q - 1 := by simp only [ρ, shift]; rw [ite_eq_right h2, ite_eq_left h3]
      have h4 : ¬ occ X N (q-1) := fun h =>
        not_flagged hD hn hm hN h1 hX hq (by omega) ⟨by omega, h, h3⟩
      have h5 := al_mem hD (q-1) (by omega : q-1 < N)
      rw [e]
      exact Or.inr (Or.inl ⟨by omega, ga_empty hn h4, h5.1, h5.2⟩)
    · have e : ρ q = q + 1 := by simp only [ρ, shift]; rw [ite_eq_right h2, ite_eq_right h3]
      have h5 := al_mem hD q (by omega : q < N)
      exact Or.inl ⟨e, ga_empty hn h3, h5.1, h5.2⟩
  have mvx (q : ℕ) (hq : On c N q) : |psum g (ρ q) - psum g q| ≤ 1/32 := by
    rcases mv q hq with ⟨e, h2, h3, h4⟩ | ⟨e, h2, h3, h4⟩ | e
    · rw [e, psum_succ, add_sub_cancel_left, h2, abs_neg, abs_of_nonneg h3]; exact h4
    · have : psum g q = psum g (ρ q) + g (ρ q) := by rw [← psum_succ, e]
      rw [this, h2, abs_sub_comm, add_sub_cancel_left, abs_neg, abs_of_nonneg h3]; exact h4
    · rw [e, sub_self, abs_zero]; norm_num
  have mvu (q : ℕ) : |(ρ q:ℝ) - q| ≤ 1 := by
    have h2 := (shift_near (X := X) (N := N) q)
    have h3 : (ρ q:ℝ) ≤ q + 1 := by exact_mod_cast h2.1
    have h4 : (q:ℝ) ≤ ρ q + 1 := by exact_mod_cast h2.2
    rw [abs_le]; constructor <;> linarith
  -- length of the bins
  have len (j : ℕ) (hj : On c N j) (hj0 : 0 < j) : (prev c j = 0 ∧ j = N) ∨ (4:ℝ) ≤ (j:ℝ) - prev c j := by
    have hp := prev_lt c hj0
    have hl := len_pos hp
    have inv {x : ℝ} (hx : 0 < x) (h : 1/x ≤ 1/4) : 4 ≤ x := (one_div_le_one_div hx (by norm_num)).1 h
    rcases Nat.eq_zero_or_pos (prev c j) with h2 | h2
    · rcases hj.le.eq_or_lt with h3 | h3
      · exact Or.inl ⟨h2, h3⟩
      · obtain ⟨j', o1, o2, o3, -⟩ := hj.next h3
        have h4 := knot_opt c o2 (by omega)
        rw [o3] at h4
        have h5 := prev_lt c o2
        have h6 := rul_long hD hn hN0 h1 hX hp (by omega) o1.le h4
        have : 0 < 1/((j':ℝ) - j) := one_div_pos.2 (len_pos (by omega))
        exact Or.inr (inv hl (by linarith))
    · have h4 := knot_opt c hj0 h2
      have h6 := rul_long hD hn hN0 h1 hX (prev_lt c h2) hp hj.le h4
      have : 0 < 1/((prev c j:ℝ) - prev c (prev c j)) := one_div_pos.2 (len_pos (prev_lt c h2))
      exact Or.inr (inv hl (by linarith))
  have inc (j : ℕ) (hj : On c N j) (hj0 : 0 < j) : ρ (prev c j) < ρ j := by
    rcases len j hj hj0 with ⟨h2, h3⟩ | h2
    · rw [h2, h3, ρ0, ρN]; exact hN0
    · have h3 := (shift_near (X := X) (N := N) j).2
      have h4 := (shift_near (X := X) (N := N) (prev c j)).1
      have h5 : prev c j + 4 ≤ j := by
        have : ((prev c j + 4 : ℕ):ℝ) ≤ j := by push_cast; linarith
        exact_mod_cast this
      change shift X N _ < shift X N _
      omega
  have slg (j : ℕ) (hj : On c N j) (hj0 : 0 < j) := rul_slope hD hn hN0 h1 hX hj hj0
  have sla (j : ℕ) (hj : On c N j) (hj0 : 0 < j) : |MeshExcess.slope α (prev c j) j| ≤ 1/32 := by
    have h2 := slope_mem (al_mem hD) (prev_lt c hj0) hj.le
    rw [abs_of_nonneg h2.1]; exact h2.2
  -- the moved chain
  let e (i j q : ℕ) : ℝ := quad α g (MeshExcess.slope α i j) (MeshExcess.slope g i j) (ρ q) -
    quad α g (MeshExcess.slope α i j) (MeshExcess.slope g i j) q
  have s1 := opt_moved (c := c) (M := N) (fun i j => base α g (2*i) (2*j)) (fun q => ρ q / 2)
    (by simp only [ρ0]) fun j hj hj0 => by
      have h2 := inc j hj hj0
      have h3 := shift_even (X := X) (N := N) j
      have h4 := shift_even (X := X) (N := N) (prev c j)
      change shift X N _ / 2 < shift X N _ / 2
      change shift X N _ < shift X N _ at h2
      omega
  have eN : ρ N / 2 = m := by rw [ρN]; omega
  simp only [eN] at s1
  have s3 : binSum c (fun i j => base α g (2*(ρ i/2)) (2*(ρ j/2))) N ≤
      binSum c (fun i j => c i j + (e i j j - e i j i)) N := by
    refine binSum_mono_on fun j hj hj0 => ?_
    have ev (q : ℕ) : 2*(ρ q/2) = ρ q := by have := shift_even (X := X) (N := N) q; simp only [ρ]; omega
    rw [ev, ev]
    have hw : pen 1 α g (prev c j) j ≤ c (prev c j) j := by
      have := price_nonneg ∅ X N (prev c j); have := price_nonneg ∅ X N j
      change pen 1 α g (prev c j) j ≤ pen 1 α g (prev c j) j + (price ∅ X N (prev c j) + price ∅ X N j)
      linarith
    rcases len j hj hj0 with ⟨h2, h3⟩ | h2
    · rw [h2, h3] at hw ⊢
      simp only [e, ρ0, ρN, sub_self, add_zero]
      refine le_trans ?_ hw
      have := len_pos hN0
      have : 0 ≤ 1 * (1/((N:ℝ) - (0:ℕ))) := by positivity
      unfold pen; linarith
    · have := moved_bin (α := α) (g := g) h2 (inc j hj hj0) (mvu _) (mvu _) (mvx _ (hj.step hj0)) (mvx _ hj)
        (slg j hj hj0)
      simp only [e]; linarith
  have s4 := binSum_add c c (fun i j => e i j j - e i j i) N
  have s5 := ends_eq (c := c) (M := N) e (fun i j => by simp only [e, ρ0, sub_self]) hN0
  have s6 : knotSum c (fun i k j => e i k k - e k j k) N ≤ knotSum c (ph α) N := by
    refine knotSum_mono_on fun j hj hj0 hp0 => ?_
    have hj' := hj.step hj0
    have h3 := prev_lt c hj0
    have h4 := prev_lt c hp0
    exact moved_knot (mv _ hj') (sla _ hj' hp0) (sla _ hj hj0) (slg _ hj' hp0) (slg _ hj hj0)
      (jump_le h4 h3) (ruled_knot (price_nonneg ∅ X N _) h4 h3 (knot_opt c hj0 hp0)).1
  have s7 := ph_sum c α N
  have s8 : e (prev c N) N N = 0 := by simp only [e, ρN, sub_self]
  rw [binSum_self] at s4
  linarith

end OracleCount.MenuOrder
