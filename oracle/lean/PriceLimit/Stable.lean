module

public import PriceLimit.BinCount
import Mathlib.Tactic

/-! # Lemma A5: the cost of thinning is stable

Two sets in one block that are close to each other have almost the same cost of thinning.
`cub_close` compares the cubes, `cub_move` moves an optimal subset to the other set. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {s d c σ η N : ℝ} {K Y Y' : Finset ℕ} {p q a e x t : ℕ}

theorem close_symm {r : ℝ} (h : Close d r Y Y') : Close d r Y' Y :=
  ⟨fun y hy => by simpa only [abs_sub_comm] using h.2 y hy,
    fun y hy => by simpa only [abs_sub_comm] using h.1 y hy⟩

/-- Close in cells: with t = ⌊r/d⌋ each point has a partner at most t cells away. -/
theorem close_cells {r : ℝ} (hd : 0 < d) (h : Close d r Y Y') {y : ℕ} (hy : y ∈ Y) :
    ∃ y' ∈ Y', y ≤ y' + ⌊r/d⌋₊ ∧ y' ≤ y + ⌊r/d⌋₊ := by
  obtain ⟨y', h1, h2⟩ := h.1 y hy
  refine ⟨y', h1, ?_⟩
  rw [← le_div_iff₀ hd] at h2
  have h3 : |((y:ℤ) - y' : ℤ)| ≤ (⌊r/d⌋₊ : ℤ) := by
    rw [Int.natCast_floor_eq_floor ((abs_nonneg _).trans h2)]
    refine Int.le_floor.2 ?_
    push_cast
    exact h2
  rw [abs_le] at h3
  omega

/-- The cells far from the ends of a gap of Y lie in wide gaps of Y'. -/
theorem gap_close (hd : 0 < d) (hp : p ∈ Y') (hq : q ∈ Y') (hpa : p ≤ a) (heq : e ≤ q)
    (hae : a < e) (hgap : ∀ k ∈ Y, a < k → e ≤ k)
    (h : ∀ y' ∈ Y', ∃ y ∈ Y, y' ≤ y + t ∧ y ≤ y' + t) (ht : a + 2*t ≤ e) :
    (wid d a e - 2*(t*d))^3/12 ≤ cub d Y' a e := by
  have hw : 0 ≤ wid d a e - 2*(t*d) := by
    have h1 : (a:ℝ) + 2*t ≤ e := by exact_mod_cast ht
    unfold wid; nlinarith
  have hsub : Finset.Ico (a+t) (e-t) ⊆ Finset.Ico a e :=
    Finset.Ico_subset_Ico (by omega) (by omega)
  have hcard : ((Finset.Ico (a+t) (e-t)).card : ℝ) * d = wid d a e - 2*(t*d) := by
    rw [card_mul (by omega), wid, wid, Nat.cast_sub (by omega)]; push_cast; ring
  unfold cub tot
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ?_)
  swap
  · unfold pen; rw [zero_div, add_zero]; positivity
  have h1 : ∀ x ∈ Finset.Ico (a+t) (e-t), d*((wid d a e - 2*(t*d))^2/12) ≤
      pen 0 d (lo Y' x) (hi Y' x) x := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have hx1 : p ≤ x := by omega
    have hx2 : x < q := by omega
    have h2 : lo Y' x ≤ a + t := by
      by_contra hc
      obtain ⟨y, hy, h3, h4⟩ := h _ (lo_mem hp hx1)
      have h5 := lo_le Y' x
      have := hgap y hy (by omega)
      omega
    have h3 : e ≤ hi Y' x + t := by
      by_contra hc
      obtain ⟨y, hy, h3, h4⟩ := h _ (hi_mem hq hx2)
      have h5 := lt_hi hq hx2
      have := hgap y hy (by omega)
      omega
    have h4 : wid d a e - 2*(t*d) ≤ wid d (lo Y' x) (hi Y' x) := by
      have h5 : (lo Y' x:ℝ) ≤ a + t := by exact_mod_cast h2
      have h6 : (e:ℝ) ≤ hi Y' x + t := by exact_mod_cast h3
      unfold wid; nlinarith
    unfold pen
    rw [zero_div, add_zero]
    gcongr
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h1)
  rw [Finset.sum_const, nsmul_eq_mul]
  linear_combination (-(wid d a e - 2*(t*d))^2/12) * hcard

/-- **The cubes of two close sets.** -/
theorem cub_close (hd : 0 < d) (hpY : p ∈ Y) (hp : p ∈ Y') (hq : q ∈ Y')
    (h : ∀ y' ∈ Y', ∃ y ∈ Y, y' ≤ y + t ∧ y ≤ y' + t) {T : ℝ} (hT : wid d p q ≤ T)
    (hqY : q ∈ Y) (hpq : p ≤ q) :
    cub d Y p q ≤ cub d Y' p q + T*(t*d)/2 * wid d p q := by
  have hT0 : 0 ≤ T := (wid_nonneg hd hpq).trans hT
  refine chain_induct (P := fun e => e ≤ q → cub d Y p e ≤ cub d Y' p e +
    T*(t*d)/2 * wid d p e) hpY (fun _ => by simp [cub, tot_self, wid_self])
    (fun a e ha he h1 h2 h3 ih h4 => ?_) q hqY hpq le_rfl
  have ih := ih (h2.le.trans h4)
  rw [cub_add d Y h1 h2.le, cub_add d Y' h1 h2.le, cub_bin ha he h2 h3, ← wid_add d p a e]
  set L := wid d a e with hL
  have hL0 : 0 < L := wid_pos hd h2
  have hLT : L ≤ T := (wid_le hd h1 h4).trans hT
  have hu : 0 ≤ (t:ℝ)*d := by positivity
  suffices H : L^3/12 ≤ cub d Y' a e + T*(t*d)/2*L by linarith
  have h5 : L*(t*d)/2*L ≤ T*(t*d)/2*L := by gcongr
  rcases le_total (a+2*t) e with ht | ht
  · have h6 := gap_close hd hp hq h1 h4 h2 h3 h ht
    rw [← hL] at h6
    have h7 : 2*(t*d) ≤ L := by
      have h8 : (a:ℝ) + 2*t ≤ e := by exact_mod_cast ht
      rw [hL]; unfold wid; nlinarith
    have h8 : L^3 - (L-2*(t*d))^3 ≤ 6*(t*d)*L^2 := by
      nlinarith [mul_nonneg (sq_nonneg (t*d)) (show 0 ≤ 12*L - 8*(t*d) by linarith)]
    nlinarith
  · have h6 := cub_nonneg hd Y' a e
    have h7 : L ≤ 2*(t*d) := by
      have h8 : (e:ℝ) ≤ a + 2*t := by exact_mod_cast ht
      rw [hL]; unfold wid; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg L)]

/-- **Move the points of K by a monotone map** by at most t cells. -/
theorem cub_move (hd : 0 < d) {φ : ℕ → ℕ} (hφ : Monotone φ) (h1 : ∀ k ∈ K, k ≤ φ k + t)
    (h2 : ∀ k ∈ K, φ k ≤ k + t) (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≤ q) {T : ℝ}
    (hT : wid d p q ≤ T) : cub d (K.image φ) (φ p) (φ q) ≤ cub d K p q +
      ((T*(t*d)/2 + (t*d)^2) * wid d p q + 2/3*(t*d)^3 * cnt K p q) := by
  have hT0 : 0 ≤ T := (wid_nonneg hd hpq).trans hT
  refine chain_induct (P := fun e => e ≤ q → cub d (K.image φ) (φ p) (φ e) ≤ cub d K p e +
      ((T*(t*d)/2 + (t*d)^2) * wid d p e + 2/3*(t*d)^3 * cnt K p e)) hp
    (fun _ => by simp [cub, tot_self, wid_self, cnt_self])
    (fun a e ha he h3 h4 h5 ih h6 => ?_) q hq hpq le_rfl
  have ih := ih (h4.le.trans h6)
  rw [cub_add d _ (hφ h3) (hφ h4.le), cub_add d K h3 h4.le, cub_bin ha he h4 h5,
    ← wid_add d p a e, cnt_add K h3 h4.le, cnt_bin ha h4 h5]
  set L := wid d a e with hL
  have hL0 : 0 < L := wid_pos hd h4
  have hLT : L ≤ T := (wid_le hd h3 h6).trans hT
  have hu : 0 ≤ (t:ℝ)*d := by positivity
  have h7 : cub d (K.image φ) (φ a) (φ e) ≤ (L + 2*(t*d))^3/12 := by
    rcases (hφ h4.le).eq_or_lt with h8 | h8
    · rw [h8, cub, tot_self]; positivity
    · rw [cub_bin (Finset.mem_image_of_mem φ ha) (Finset.mem_image_of_mem φ he) h8]
      · have h9 := wid_nonneg hd h8.le
        have h10 : wid d (φ a) (φ e) ≤ L + 2*(t*d) := by
          have k1 : (a:ℝ) ≤ φ a + t := by exact_mod_cast h1 a ha
          have k2 : (φ e:ℝ) ≤ e + t := by exact_mod_cast h2 e he
          rw [hL]; unfold wid; nlinarith
        gcongr
      · intro k hk hk1
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hk
        refine hφ (h5 k' hk' ?_)
        by_contra hc
        exact absurd hk1 (not_lt.2 (hφ (not_lt.1 hc)))
  have h8 : L*(t*d)/2*L ≤ T*(t*d)/2*L := by gcongr
  push_cast
  nlinarith

/-- One half of A5. -/
theorem mrg_stable_half (hd : 0 < d) (hσ : 0 < σ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hN : 1 ≤ N)
    (hpq : p < q) (hw : wid d p q ≤ N*σ) (hY : Y ⊆ Finset.Icc p q) (hY' : Y' ⊆ Finset.Icc p q)
    (hp : p ∈ Y) (hq : q ∈ Y) (hp' : p ∈ Y') (hq' : q ∈ Y') (h : Close d (η*σ) Y Y') :
    mrg (σ^3) d Y' p q ≤ mrg (σ^3) d Y p q + 4*N^3*η*σ^3 := by
  set t := ⌊η*σ/d⌋₊ with ht
  have htd : (t:ℝ)*d ≤ η*σ := by
    rw [← le_div_iff₀ hd]; exact Nat.floor_le (by positivity)
  have htd0 : 0 ≤ (t:ℝ)*d := by positivity
  obtain ⟨K, hK, h1, h2, he⟩ := exists_mrg (σ^3) d hp hq
  -- the monotone map: the last point of Y' up to k + t, but p stays
  let φ (k : ℕ) : ℕ := if k ≤ p then p else lo Y' (k+t)
  have hφp : φ p = p := by simp [φ]
  have hφq : φ q = q := by
    have h3 := le_lo hq' (Nat.le_add_right q t)
    have h4 := Finset.mem_Icc.1 (hY' (lo_mem hq' (Nat.le_add_right q t)))
    simp only [φ, ite_eq_right (not_le.2 hpq)]
    omega
  have hmono : Monotone φ := fun k k' hk => by
    simp only [φ]
    split_ifs with h3 h4 h4
    · exact le_rfl
    · exact le_lo hp' (by omega)
    · omega
    · exact le_lo (lo_mem hp' (by omega)) ((lo_le _ _).trans (by omega))
  have hφ1 : ∀ k ∈ K, k ≤ φ k + t := fun k hk => by
    simp only [φ]
    split_ifs with h3
    · omega
    · obtain ⟨y', hy', h4, h5⟩ := close_cells hd h (hK hk)
      rw [← ht] at h4 h5
      have := le_lo hy' h5
      omega
  have hφ2 : ∀ k ∈ K, φ k ≤ k + t := fun k hk => by
    have h3 := (Finset.mem_Icc.1 (hY (hK hk))).1
    simp only [φ]
    split_ifs with h4
    · omega
    · exact lo_le _ _
  have hK' : K.image φ ⊆ Y' := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    simp only [φ]
    split_ifs with h3
    · exact hp'
    · exact lo_mem hp' (by omega)
  have hcnt : cnt (K.image φ) p q ≤ cnt K p q := by
    unfold cnt
    refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_image_le (f := φ))
    rw [Finset.mem_inter, Finset.mem_Ico] at hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy.1
    have h3 := Finset.mem_Icc.1 (hY (hK hk))
    refine Finset.mem_image_of_mem φ (Finset.mem_inter.2 ⟨hk, Finset.mem_Ico.2 ⟨h3.1, ?_⟩⟩)
    refine lt_of_le_of_ne h3.2 fun h4 => ?_
    rw [h4, hφq] at hy; exact absurd hy.2.2 (lt_irrefl _)
  have m1 : p ∈ K.image φ := Finset.mem_image.2 ⟨p, h1, hφp⟩
  have m2 : q ∈ K.image φ := Finset.mem_image.2 ⟨q, h2, hφq⟩
  have a1 := mrg_le_of (s := σ^3) (d := d) hK' m1 m2
  rw [tot_pen_cnt _ d m1 m2 hpq.le] at a1
  have a2 := cub_move hd hmono hφ1 hφ2 h1 h2 hpq.le hw
  rw [hφp, hφq] at a2
  have a3 := cub_close (t := t) hd hp hp' hq' (fun y' hy' => by
    obtain ⟨y, hy, h3, h4⟩ := close_cells hd (close_symm h) hy'
    exact ⟨y, hy, h3, h4⟩) hw hq hpq.le
  have a4 := cnt_opt hd hK h1 h2 hpq he
  rw [tot_pen_cnt _ d h1 h2 hpq.le] at he
  have hw0 := wid_nonneg hd hpq.le
  have hσ3 : 0 < σ^3 := by positivity
  have a5 : (cnt K p q : ℝ) ≤ 1 + N^3/12 := by
    have h3 : wid d p q ^ 3 ≤ (N*σ)^3 := by gcongr
    have h4 : σ^3 * cnt K p q ≤ σ^3 * (1 + N^3/12) := by nlinarith
    exact le_of_mul_le_mul_left h4 hσ3
  have a6 : σ^3 * (cnt (K.image φ) p q : ℝ) ≤ σ^3 * cnt K p q := by
    have : (cnt (K.image φ) p q : ℝ) ≤ cnt K p q := by exact_mod_cast hcnt
    gcongr
  have b1 : N*σ*(t*d)/2 * wid d p q ≤ N*σ*(η*σ)/2*(N*σ) := by gcongr
  have b2 : (t*d)^2 * wid d p q ≤ (η*σ)^2*(N*σ) := by gcongr
  have b3 : 2/3*(t*d)^3 * cnt K p q ≤ 2/3*(η*σ)^3*(1 + N^3/12) := by gcongr
  have hN0 : 0 ≤ N := by linarith
  have c1 : N ≤ N^3 := le_self_pow₀ hN (by norm_num)
  have c2 : N^2 ≤ N^3 := pow_le_pow_right₀ hN (by norm_num)
  have c3 : 1 ≤ N^3 := one_le_pow₀ hN
  have c4 : η^2 ≤ η := by nlinarith
  have c5 : η^3 ≤ η := by nlinarith [mul_nonneg hη (sq_nonneg η)]
  have d1 : N*σ*(η*σ)/2*(N*σ) ≤ 1/2*(N^3*η*σ^3) := by
    have : N*σ*(η*σ)/2*(N*σ) = 1/2*(N^2*η*σ^3) := by ring
    rw [this]; gcongr
  have d2 : (η*σ)^2*(N*σ) ≤ N^3*η*σ^3 := by
    have : (η*σ)^2*(N*σ) = N*η^2*σ^3 := by ring
    rw [this]; gcongr
  have d3 : 2/3*(η*σ)^3*(1 + N^3/12) ≤ N^3*η*σ^3 := by
    have e1 : 2/3*(η*σ)^3*(1 + N^3/12) = (2/3*(1 + N^3/12))*η^3*σ^3 := by ring
    rw [e1]
    have : 2/3*(1 + N^3/12) ≤ N^3 := by linarith
    gcongr
  have d4 : 0 ≤ N^3*η*σ^3 := by positivity
  linarith

/-- **A5: stability.** -/
theorem mrg_stable (hd : 0 < d) (hσ : 0 < σ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hN : 1 ≤ N)
    (hpq : p < q) (hw : wid d p q ≤ N*σ) (hY : Y ⊆ Finset.Icc p q) (hY' : Y' ⊆ Finset.Icc p q)
    (hp : p ∈ Y) (hq : q ∈ Y) (hp' : p ∈ Y') (hq' : q ∈ Y') (h : Close d (η*σ) Y Y') :
    |mrg (σ^3) d Y p q - mrg (σ^3) d Y' p q| ≤ 4*N^3*η*σ^3 := by
  have h1 := mrg_stable_half hd hσ hη hη1 hN hpq hw hY hY' hp hq hp' hq' h
  have h2 := mrg_stable_half hd hσ hη hη1 hN hpq hw hY' hY hp' hq' hp hq (close_symm h)
  rw [abs_le]; constructor <;> linarith

end OracleCount.PriceLimit
