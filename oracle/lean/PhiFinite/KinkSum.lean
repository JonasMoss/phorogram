module

public import PhiFinite.KinkRun

/-! # Sums of kinks on every path

Part A of stage 5 in `oracle/notes/phi-law-finite.md`: the steps (i) and (ii) for Corollary 10.

* `kink_steep`: the kinks at long or steep bins are bounded by the cost of the chain.
* `kink_short`: the kinks between two short bins are bounded by the length of the short bins. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {b : ℕ → ℝ} {c : ℕ → ℕ → ℝ} {i j m M : ℕ} {P : Finset ℕ}

/-! ### From knots to bins -/

open scoped Classical in
/-- Every bin is the left bin of at most one knot. -/
theorem triple_left {f : ℕ → ℕ → ℝ} {Q : ℕ → ℕ → ℕ → Prop} {R : ℕ → ℕ → Prop}
    (hf : ∀ i j, Next P i j → 0 ≤ f i j) (hQ : ∀ i p j, Q i p j → R i p) :
    ∑ x ∈ (P ×ˢ P ×ˢ P).filter fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧
        Q x.1 x.2.1 x.2.2, f x.1 x.2.1 ≤
      ∑ x ∈ (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ R x.1 x.2, f x.1 x.2 := by
  have inj : Set.InjOn (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1)) ((P ×ˢ P ×ˢ P).filter fun x =>
      Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧ Q x.1 x.2.1 x.2.2) := by
    rintro ⟨i, p, j⟩ hx ⟨i', p', j'⟩ hy h
    obtain ⟨-, -, h1, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, -, h2, -⟩ := Finset.mem_filter.1 hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Prod.ext rfl (h1.right_eq h2))
  rw [← Finset.sum_image (f := fun y : ℕ × ℕ => f y.1 y.2) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y hy _ =>
    hf _ _ (Finset.mem_filter.1 hy).2.1
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨-, h1, -, h3⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1.1, h1.2.1⟩, h1, hQ _ _ _ h3⟩

open scoped Classical in
/-- Every bin is the right bin of at most one knot. -/
theorem triple_right {f : ℕ → ℕ → ℝ} {Q : ℕ → ℕ → ℕ → Prop} {R : ℕ → ℕ → Prop}
    (hf : ∀ i j, Next P i j → 0 ≤ f i j) (hQ : ∀ i p j, Q i p j → R p j) :
    ∑ x ∈ (P ×ˢ P ×ˢ P).filter fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧
        Q x.1 x.2.1 x.2.2, f x.2.1 x.2.2 ≤
      ∑ x ∈ (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ R x.1 x.2, f x.1 x.2 := by
  have inj : Set.InjOn (fun x : ℕ × ℕ × ℕ => x.2) ((P ×ˢ P ×ˢ P).filter fun x =>
      Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧ Q x.1 x.2.1 x.2.2) := by
    rintro ⟨i, p, j⟩ hx ⟨i', p', j'⟩ hy h
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, h2, -⟩ := Finset.mem_filter.1 hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (h1.left_eq h2) rfl
  rw [← Finset.sum_image (f := fun y : ℕ × ℕ => f y.1 y.2) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y hy _ =>
    hf _ _ (Finset.mem_filter.1 hy).2.1
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨-, -, h2, h3⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2.1, h2.2.1⟩, h2, hQ _ _ _ h3⟩

open scoped Classical in
/-- A bound for every knot by its two bins gives a bound for the sum. -/
theorem kinkSum_le {g : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {Q : ℕ → ℕ → ℕ → Prop} {R : ℕ → ℕ → Prop} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i j, Next P i j → 0 ≤ f i j) (hQ : ∀ i p j, Q i p j → R i p ∧ R p j)
    (h : ∀ i p j, Next P i p → Next P p j → Q i p j →
      |MeshExcess.slope g p j - MeshExcess.slope g i p| / √δ ≤ C * (f i p + f p j)) :
    kinkSum δ g P Q ≤
      2 * C * ∑ x ∈ (P ×ˢ P).filter fun x => Next P x.1 x.2 ∧ R x.1 x.2, f x.1 x.2 := by
  have l4 := add_le_add (triple_left hf fun i p j h => (hQ i p j h).1)
    (triple_right hf fun i p j h => (hQ i p j h).2)
  rw [← Finset.sum_add_distrib] at l4
  unfold kinkSum
  refine (Finset.sum_le_sum fun x hx => ?_).trans ((Finset.mul_sum _ _ C).symm.trans_le
    ((mul_le_mul_of_nonneg_left l4 hC).trans_eq (by ring)))
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hx
  exact h _ _ _ h1 h2 h3

theorem prev_sum (c : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ (pts c m).filter (0 < ·), c (prev c k) k = opt c m := by
  induction m using chain_ind c with
  | h0 => rw [pts_zero, opt_zero]; simp [Finset.filter_singleton]
  | hs m hm ih =>
    have h1 : m ∉ (pts c (prev c m)).filter (0 < ·) := fun h =>
      absurd (pts_le (Finset.mem_filter.1 h).1) (not_le.2 (prev_lt c hm))
    rw [pts_pos c hm, Finset.filter_insert, ite_eq_left hm, Finset.sum_insert h1, ih,
      opt_prev c hm, add_comm]

open scoped Classical in
/-- The bins of the chain cost at most the whole. -/
theorem pair_opt (hc : ∀ i j, i < j → 0 ≤ c i j) (R : ℕ → ℕ → Prop) (m : ℕ) :
    ∑ x ∈ (pts c m ×ˢ pts c m).filter fun x => Next (pts c m) x.1 x.2 ∧ R x.1 x.2, c x.1 x.2 ≤
      opt c m := by
  rw [← prev_sum c m]
  have inj : Set.InjOn (fun x : ℕ × ℕ => x.2) ((pts c m ×ˢ pts c m).filter fun x =>
      Next (pts c m) x.1 x.2 ∧ R x.1 x.2) := by
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy h
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, h2, -⟩ := Finset.mem_filter.1 hy
    obtain rfl : j = j' := h
    exact Prod.ext (h1.left_eq h2) rfl
  calc _ = ∑ x ∈ (pts c m ×ˢ pts c m).filter fun x => Next (pts c m) x.1 x.2 ∧ R x.1 x.2,
        c (prev c x.2) x.2 := Finset.sum_congr rfl fun x hx => by
          rw [← next_prev (Finset.mem_filter.1 hx).2.1]
    _ = _ := (Finset.sum_image (f := fun k => c (prev c k) k) inj).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k hk _ =>
        hc _ _ (prev_lt c (Finset.mem_filter.1 hk).2)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
      have h := (Finset.mem_filter.1 hx).2.1
      exact Finset.mem_filter.2 ⟨h.2.1, (Nat.zero_le _).trans_lt h.2.2.1⟩

/-! ### Long or steep bins -/

/-- One knot. s, s' are the slopes and n, n' the lengths of its bins. -/
theorem steep_core {s s' n n' Y : ℝ} (hY : 0 < Y) (hn : 0 < n) (hn' : 0 < n')
    (hκ : |s' - s| ≤ 3/2 * (n + n')) (h : Y < n + n' ∨ Y < |s| ∨ Y < |s'|) :
    |s' - s| ≤ 648/Y^2 * ((s^2*n + n^3/12) + (s'^2*n' + n'^3/12)) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hκ (sq_nonneg Y)).trans ?_
  have p1 : 0 ≤ s^2*n := by positivity
  have p2 : 0 ≤ s'^2*n' := by positivity
  rcases le_or_gt (n + n') (Y/3) with hl | hl
  · -- both slopes are at least Y/2
    have h1 := abs_sub_abs_le_abs_sub s' s
    have h2 := abs_sub_abs_le_abs_sub s s'
    rw [abs_sub_comm] at h2
    have h3 : Y/2 ≤ |s| ∧ Y/2 ≤ |s'| := by
      rcases h with h | h | h
      · linarith
      · constructor <;> linarith
      · constructor <;> linarith
    have h4 : (Y/2)^2 ≤ s^2 := by rw [← sq_abs s]; gcongr; exact h3.1
    have h5 : (Y/2)^2 ≤ s'^2 := by rw [← sq_abs s']; gcongr; exact h3.2
    have h6 := mul_le_mul_of_nonneg_right h4 hn.le
    have h7 := mul_le_mul_of_nonneg_right h5 hn'.le
    have p3 : 0 ≤ n^3 := by positivity
    have p4 : 0 ≤ n'^3 := by positivity
    linarith
  · have h1 : Y^2 ≤ (3*(n+n'))^2 := by gcongr; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3/2*(n+n') by positivity)
    have h3 : 0 ≤ (n+n')*(n-n')^2 := by positivity
    linarith

theorem fin_slope (hδ : 0 < δ) (he : 0 < e) (hb : Site b) (g : ℕ → ℝ) (h : i < j) :
    (MeshExcess.slope g i j / √δ)^2 * (δ * ((j:ℝ) - i)) + (δ * ((j:ℝ) - i))^3 / 12 ≤
      finCost δ e b g i j := by
  have h1 := fin_lower hδ he b g h
  have h2 := hb.1 j
  have h3 : 0 < δ * ((j:ℝ) - i) := mul_pos hδ (len_pos h)
  rw [rise_eq hδ g h, mul_pow, sq (δ * ((j:ℝ) - i)), ← mul_assoc, mul_div_cancel_right₀ _ h3.ne']
    at h1
  linarith

/-- The kink of a knot in the units of the path. -/
theorem kink_real (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hb : Site b) (g : ℕ → ℝ) {i p j : ℕ}
    (h1 : Next (pts (finCost δ e b g) M) i p) (h2 : Next (pts (finCost δ e b g) M) p j) :
    |MeshExcess.slope g p j / √δ - MeshExcess.slope g i p / √δ| ≤
      3/2 * (δ * ((p:ℝ) - i) + δ * ((j:ℝ) - p)) := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  refine (knot_next hδ he he1 hb g h1 h2).2.trans (le_of_eq ?_)
  ring

/-- The knots with a long bin or a steep bin. -/
theorem kink_steep {δ e Y : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) (hY : 0 < Y) {b : ℕ → ℝ}
    (hb : Site b) (g : ℕ → ℝ) (M : ℕ) :
    kinkSum δ g (pts (finCost δ e b g) M) (fun i p j => Y < δ * ((j:ℝ) - i) ∨
        Y * √δ < |MeshExcess.slope g i p| ∨ Y * √δ < |MeshExcess.slope g p j|) ≤
      1400 / Y^2 * opt (finCost δ e b g) M := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hc (i j : ℕ) (h : i < j) : 0 ≤ finCost δ e b g i j := finCost_nonneg hδ he (hb.1 j) g h
  have hs {i j : ℕ} (h : Y * √δ < |MeshExcess.slope g i j|) :
      Y < |MeshExcess.slope g i j / √δ| := by
    rwa [abs_div, abs_of_pos hr, lt_div_iff₀ hr]
  have hO : 0 ≤ opt (finCost δ e b g) M := by
    rw [← binSum_self]; exact binSum_nonneg fun i j h _ => hc i j h
  refine (kinkSum_le (C := 648/Y^2) (f := finCost δ e b g) (R := fun _ _ => True) (by positivity)
    (fun i j h => hc i j h.2.2.1) (fun _ _ _ _ => ⟨trivial, trivial⟩)
    fun i p j h1 h2 h3 => ?_).trans ?_
  · have hn : 0 < δ * ((p:ℝ) - i) := mul_pos hδ (len_pos h1.2.2.1)
    have hn' : 0 < δ * ((j:ℝ) - p) := mul_pos hδ (len_pos h2.2.2.1)
    have h4 := steep_core hY hn hn' (kink_real hδ he he1 hb g h1 h2) (by
      rcases h3 with h3 | h3 | h3
      · exact .inl (by linarith)
      · exact .inr (.inl (hs h3))
      · exact .inr (.inr (hs h3)))
    rw [← sub_div, abs_div, abs_of_pos hr] at h4
    refine h4.trans ?_
    gcongr
    · exact fin_slope hδ he hb g h1.2.2.1
    · exact fin_slope hδ he hb g h2.2.2.1
  · calc _ ≤ 2 * (648/Y^2) * opt (finCost δ e b g) M :=
          mul_le_mul_of_nonneg_left (pair_opt hc (fun _ _ => True) M) (by positivity)
      _ = 1296 / Y^2 * opt (finCost δ e b g) M := by ring
      _ ≤ _ := by gcongr; norm_num

/-! ### Two short bins -/

/-- The knots with two short bins. -/
theorem kink_short {δ e ρ : ℝ} (hδ : 0 < δ) (he : 0 < e) (he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) (M : ℕ) :
    kinkSum δ g (pts (finCost δ e b g) M)
        (fun i p j => δ * ((p:ℝ) - i) < ρ ∧ δ * ((j:ℝ) - p) < ρ) ≤
      3 * shortLen δ ρ (pts (finCost δ e b g) M) := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  refine (kinkSum_le (C := 3/2) (f := fun i j => δ * ((j:ℝ) - i))
    (R := fun i j => δ * ((j:ℝ) - i) < ρ) (by norm_num)
    (fun i j h => (mul_pos hδ (len_pos h.2.2.1)).le) (fun _ _ _ h => h)
    fun i p j h1 h2 _ => ?_).trans_eq ?_
  · have h4 := kink_real hδ he he1 hb g h1 h2
    rwa [← sub_div, abs_div, abs_of_pos hr] at h4
  · unfold shortLen
    norm_num

end OracleCount.PhiFinite
