module

public import PriceLimit.Thin
import Mathlib.Tactic

/-! # The sandwich: Lemmas A1, A2 and A3

* `exists_sep` (A1): every set has a subset with bins of length at least β, whose cubes are not
  much larger.
* `noise_le`: the noise of a separated set of contacts is at most the energy of the curve, up to a
  small error.
* `lemA2` and `lemA3`: the optimum at price s is, up to a small error, the cost of a curve plus the
  cost of thinning its contacts. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {s d β ζ θ : ℝ} {K Z : Finset ℕ} {p q i j x : ℕ} {W c : ℕ → ℝ}

/-! ### Separated subsets -/

/-- Any two points of K have distance at least β. -/
def Sep (d β : ℝ) (K : Finset ℕ) : Prop := ∀ a ∈ K, ∀ b ∈ K, a < b → β ≤ wid d a b

theorem cub_add (d : ℝ) (Z : Finset ℕ) {p r q : ℕ} (h1 : p ≤ r) (h2 : r ≤ q) :
    cub d Z p q = cub d Z p r + cub d Z r q := tot_add _ Z h1 h2

theorem cub_bin (hs : i ∈ Z) (he : j ∈ Z) (hij : i < j) (h : ∀ k ∈ Z, i < k → j ≤ k) :
    cub d Z i j = wid d i j ^ 3 / 12 := by
  rw [cub, tot_bin hs he h, stepOf_pen 0 d hij, add_zero]

/-- A gap of Z that contains most of a bin contributes its cube. -/
theorem cub_gap (hd : 0 < d) (hi' : i ∈ Z) (hj : j ∈ Z) (hij : i < j) (hβ : 0 < β)
    (h : ∀ z ∈ Z, i < z → z < j → wid d i z < β ∨ wid d z j < β) :
    ∃ y : ℝ, 0 ≤ y ∧ wid d i j ≤ y + 2*β ∧ y^3/12 ≤ cub d Z i j := by
  -- the last point of Z close to i
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    (Z.filter fun z => i ≤ z ∧ z < j ∧ wid d i z < β) id
    ⟨i, by simp [hi', hij, wid_self, hβ]⟩
  simp only [Finset.mem_filter, id] at ha hmax
  obtain ⟨haZ, hia, haj, haβ⟩ := ha
  obtain ⟨hb, hab⟩ := hi_spec hj haj
  have hbj := hi_le hj haj
  set b := hi Z a with hbdef
  have hw := wid_pos hd hab
  refine ⟨wid d a b, hw.le, ?_, ?_⟩
  · have h1 := wid_add d i a j
    have h2 := wid_add d a b j
    have h3 : wid d b j ≤ β := by
      rcases hbj.eq_or_lt with h4 | h4
      · rw [h4, wid_self]; exact hβ.le
      · rcases h b hb (hia.trans_lt hab) h4 with h5 | h5
        · exact absurd (hmax b ⟨hb, by omega, h4, h5⟩) (not_le.2 hab)
        · exact h5.le
    linarith
  · rw [cub_add d Z hia haj.le, cub_add d Z hab.le hbj,
      cub_bin haZ hb hab fun k hk h1 => hi_le hk h1]
    linarith [cub_nonneg hd Z i a, cub_nonneg hd Z b j]

theorem cube_expand {y w β : ℝ} (hy : 0 ≤ y) (hβ : 0 < β) (hβ1 : β ≤ 1) (hw : 0 ≤ w)
    (h : w ≤ y + 2*β) : w^3/12 ≤ (1+6*β)*(y^3/12) + 2*β*w := by
  have hy3 : 0 ≤ y^3 := by positivity
  rcases le_total w (2*β) with h1 | h1
  · have h2 : w^2 ≤ 4*β := by nlinarith
    have h3 : w^3 ≤ 4*β*w := by nlinarith
    have : 0 ≤ (1+6*β)*(y^3/12) := by positivity
    nlinarith [mul_nonneg hβ.le hw]
  · -- replace y by w - 2β
    have h0 : 0 ≤ w - 2*β := by linarith
    have h2 : (w-2*β)^3 ≤ y^3 := by gcongr; linarith
    have h3 : w^3/12 ≤ (1+6*β)*((w-2*β)^3/12) + 2*β*w := by
      obtain ⟨t, ht⟩ : ∃ t, t = w - 2*β := ⟨_, rfl⟩
      obtain rfl : w = t + 2*β := by linarith
      rw [← ht] at h0 ⊢
      have e1 : 0 ≤ β*(t*(t-1)^2) := by positivity
      have e2 : 0 ≤ β*t*(1-β) := mul_nonneg (by positivity) (by linarith)
      have e3 : 0 ≤ β*β*(1-β) := mul_nonneg (by positivity) (by linarith)
      have e4 : 0 ≤ β*t^3 := by positivity
      have e5 : 0 ≤ β*t := by positivity
      nlinarith [mul_pos hβ hβ]
    refine h3.trans ?_
    gcongr

/-- **Lemma A1.** Every set Z has a subset with the same ends p and q, with bins of length at least
β, and with cubes that are not much larger. -/
theorem exists_sep (hd : 0 < d) (hβ : 0 < β) (hβ1 : β ≤ 1) (hp : p ∈ Z) (hq : q ∈ Z)
    (h : β ≤ wid d p q) : ∃ K ⊆ Z, p ∈ K ∧ q ∈ K ∧ Sep d β K ∧
      cub d K p q ≤ (1+6*β)*cub d Z p q + 2*β*wid d p q := by
  classical
  have hpq : p < q := by
    by_contra h1
    have : wid d p q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (Nat.cast_le.2 (not_lt.1 h1))) hd.le
    linarith
  -- a separated subset with the largest number of points
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image
    (Z.powerset.filter fun K => p ∈ K ∧ q ∈ K ∧ (∀ k ∈ K, p ≤ k ∧ k ≤ q) ∧ Sep d β K)
    Finset.card ⟨{p, q}, by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨by simp [Finset.insert_subset_iff, hp, hq], by simp, by simp, ?_, ?_⟩
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        obtain ⟨rfl, rfl⟩ : a = p ∧ b = q := by omega
        exact h⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hK hmax
  obtain ⟨hKZ, hpK, hqK, hKI, hsep⟩ := hK
  refine ⟨K, hKZ, hpK, hqK, hsep, ?_⟩
  -- no point of Z can be added
  have hadd (z : ℕ) (hz : z ∈ Z) (hzK : z ∉ K) (h1 : p ≤ z) (h2 : z ≤ q) :
      ∃ k ∈ K, (k < z ∧ wid d k z < β) ∨ (z < k ∧ wid d z k < β) := by
    by_contra hcon
    push Not at hcon
    have h3 := hmax (insert z K) ⟨Finset.insert_subset hz hKZ, by simp [hpK], by simp [hqK],
      fun k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact ⟨h1, h2⟩
        · exact hKI k hk, fun a ha b hb hab => by
        rcases Finset.mem_insert.1 ha with ha' | ha'
        · rcases Finset.mem_insert.1 hb with hb' | hb'
          · omega
          · rw [ha'] at hab ⊢; exact (hcon b hb').2 hab
        · rcases Finset.mem_insert.1 hb with hb' | hb'
          · rw [hb'] at hab ⊢; exact (hcon a ha').1 hab
          · exact hsep a ha' b hb' hab⟩
    rw [Finset.card_insert_of_notMem hzK] at h3
    omega
  refine chain_induct (P := fun k => cub d K p k ≤ (1+6*β)*cub d Z p k + 2*β*wid d p k) hpK
    (by simp [cub, tot_self, wid_self]) (fun i j hi' hj h1 h2 h3 ih => ?_) q hqK hpq.le
  obtain ⟨y, hy, hy1, hy2⟩ := cub_gap (Z := Z) hd (hKZ hi') (hKZ hj) h2 hβ fun z hz h4 h5 => by
    obtain ⟨k, hk, h6 | h6⟩ := hadd z hz (fun hzK => absurd (h3 z hzK h4) (not_le.2 h5))
      (by omega) (h5.le.trans (hKI j hj).2)
    · have : k ≤ i := by by_contra h7; exact absurd (h3 k hk (not_le.1 h7)) (by omega)
      exact .inl ((wid_le hd this le_rfl).trans_lt h6.2)
    · exact .inr ((wid_le hd le_rfl (h3 k hk (h4.trans h6.1))).trans_lt h6.2)
  have h4 := cube_expand hy hβ hβ1 (wid_nonneg hd h2.le) hy1
  have h5 : (1+6*β)*(y^3/12) ≤ (1+6*β)*cub d Z i j := by gcongr
  rw [cub_add d K h1 h2.le, cub_add d Z h1 h2.le, cub_bin hi' hj h2 h3, ← wid_add d p i j]
  linarith

/-- The number of bins of a separated set. -/
theorem share_sep (hs : 0 ≤ s) (hβ : 0 < β) (hK : Sep d β K) (hp : p ∈ K)
    (hq : q ∈ K) (hpq : p ≤ q) :
    ∑ x ∈ Finset.Ico p q, s / ((hi K x : ℝ) - lo K x) ≤ s/β * wid d p q := by
  change tot (fun i j _ => s / ((j:ℝ) - i)) K p q ≤ _
  refine chain_induct (P := fun k => tot (fun i j _ => s / ((j:ℝ) - i)) K p k ≤ s/β * wid d p k)
    hp (by simp [tot_self, wid_self]) (fun i j hi' hj h1 h2 h3 ih => ?_) q hq hpq
  rw [tot_add _ K h1 h2.le, tot_bin hi' hj h3, ← wid_add d p i j, mul_add]
  refine add_le_add ih ?_
  rw [stepOf, sum_share s h2, div_mul_eq_mul_div, le_div_iff₀ hβ]
  exact mul_le_mul_of_nonneg_left (hK i hi' j hj h2) hs

/-- The cost of thinning is at most of the order of the length and the cubes. -/
theorem mrg_le_len (hd : 0 < d) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hp : p ∈ Z) (hq : q ∈ Z)
    (h : 1 ≤ wid d p q) : mrg s d Z p q ≤ 6*cub d Z p q + 3*wid d p q := by
  have hpq : p ≤ q := by
    by_contra h1
    have : wid d p q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (Nat.cast_le.2 (not_le.1 h1).le)) hd.le
    linarith
  obtain ⟨K, hK, h1, h2, h3, h4⟩ := exists_sep hd one_pos le_rfl hp hq h
  have h5 := share_sep hs one_pos h3 h1 h2 hpq
  have h6 := mrg_le_of (s := s) (d := d) hK h1 h2
  rw [tot_pen] at h6
  have h7 : s/1 * wid d p q ≤ wid d p q := by
    rw [div_one]; exact mul_le_of_le_one_left (by linarith) hs1
  linarith

/-! ### The noise -/

/-- Squared noise per cell of a bin. -/
def nse (d : ℝ) (W : ℕ → ℝ) (i j _x : ℕ) : ℝ := d * slp d W i j ^ 2

theorem stepOf_nse (hd : 0 < d) (h : i < j) :
    stepOf (nse d W) i j = (W j - W i)^2 / wid d i j := by
  have hw := (wid_pos hd h).ne'
  unfold stepOf nse
  rw [sum_const_cells h.le, slp]
  field_simp

theorem tot_pcst_eq (s d : ℝ) (W : ℕ → ℝ) (K : Finset ℕ) (p q : ℕ) :
    tot (pcst s d W) K p q = tot (nse d W) K p q + tot (pen s d) K p q := by
  unfold tot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by unfold pcst cst nse pen; ring

theorem tot_cst_eq (d : ℝ) (W : ℕ → ℝ) (K : Finset ℕ) (p q : ℕ) :
    tot (cst d W) K p q = tot (nse d W) K p q + cub d K p q := by
  unfold cub tot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by unfold cst nse pen; ring

theorem ene_add (d : ℝ) (u : ℕ → ℝ) {p r q : ℕ} (h1 : p ≤ r) (h2 : r ≤ q) :
    ene d u p q = ene d u p r + ene d u r q := (Finset.sum_Ico_consecutive _ h1 h2).symm

theorem ene_nonneg (hd : 0 < d) (u : ℕ → ℝ) (p q : ℕ) : 0 ≤ ene d u p q :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- A straight line has the least energy. -/
theorem sq_le_ene (hd : 0 < d) (u : ℕ → ℝ) (h : i < j) :
    (u j - u i)^2 / wid d i j ≤ ene d u i j := by
  rw [div_le_iff₀ (wid_pos hd h)]
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico i j) (f := fun x => u (x+1) - u x)
  rw [Finset.sum_Ico_sub u h.le] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ene, ← card_mul h.le, ← Finset.sum_div]
  field_simp

/-- The energy of the interpolation is its noise. -/
theorem ene_eq (hd : 0 < d) (π : Finset ℕ) (hq : q ∈ π) :
    ene d (Itp d W π) p q = tot (nse d W) π p q := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Itp_succ hd hq (Finset.mem_Ico.1 hx).2, add_sub_cancel_left, nse, Slp]
  field_simp

/-- Fourth powers of the steps. -/
def fou (W : ℕ → ℝ) (p q : ℕ) : ℝ := ∑ x ∈ Finset.Ico p q, (W (x+1) - W x)^4

theorem fou_add (W : ℕ → ℝ) {p r q : ℕ} (h1 : p ≤ r) (h2 : r ≤ q) :
    fou W p q = fou W p r + fou W r q := (Finset.sum_Ico_consecutive _ h1 h2).symm

theorem single_le_fou (W : ℕ → ℝ) (h : i < j) : (W (i+1) - W i)^4 ≤ fou W i j :=
  Finset.single_le_sum (f := fun x => (W (x+1) - W x)^4) (fun _ _ => by positivity)
    (Finset.mem_Ico.2 ⟨le_rfl, h⟩)

theorem single_le_ene (hd : 0 < d) (u : ℕ → ℝ) (h : i < j) :
    (u (i+1) - u i)^2 ≤ d * ene d u i j := by
  have h1 := Finset.single_le_sum (f := fun x => (u (x+1) - u x)^2 / d)
    (fun _ _ => by positivity) (Finset.mem_Ico.2 ⟨le_rfl, h⟩)
  rwa [div_le_iff₀ hd, mul_comm] at h1

/-- At a contact the difference is at most one step. -/
theorem contact_sq (hθ : 0 < θ) (h : (W i - c i) * (W (i+1) - c (i+1)) ≤ 0) :
    (W i - c i)^2 ≤ 2*(θ + (W (i+1) - W i)^4/θ) + 2*(c (i+1) - c i)^2 := by
  have h1 : (W i - c i)^2 ≤ ((W (i+1) - W i) - (c (i+1) - c i))^2 := by
    nlinarith [sq_nonneg (W (i+1) - c (i+1))]
  have h2 : (W (i+1) - W i)^2 ≤ θ + (W (i+1) - W i)^4/θ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hθ]
    nlinarith [sq_nonneg ((W (i+1) - W i)^2 - θ), sq_nonneg θ, sq_nonneg (W (i+1) - W i),
      mul_nonneg hθ.le (sq_nonneg (W (i+1) - W i))]
  nlinarith [sq_nonneg ((W (i+1) - W i) + (c (i+1) - c i))]

/-- One bin: the noise of W against the energy of c. -/
theorem noise_bin (hd : 0 < d) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (h : i < j) (hw : ζ ≤ wid d i j) :
    (W j - W i)^2 / wid d i j ≤
      (1+ζ)*ene d c i j + 4/ζ^2*((W i - c i)^2 + (W j - c j)^2) := by
  have hw0 := wid_pos hd h
  have h1 := sq_le_ene hd c h
  set a := c j - c i
  set e := W i - c i
  set f := W j - c j with hf
  have h2 : W j - W i = a + (f - e) := by simp only [a, e, hf]; ring
  have h3 : (a + (f-e))^2 ≤ (1+ζ)*a^2 + 4/ζ*(e^2+f^2) := by
    have h4 : 0 ≤ (ζ*a - (f-e))^2/ζ := by positivity
    have h5 : (ζ*a - (f-e))^2/ζ = ζ*a^2 - 2*a*(f-e) + (f-e)^2/ζ := by
      field_simp; ring
    have h6 : (f-e)^2 ≤ (f-e)^2/ζ := by
      rw [le_div_iff₀ hζ]; exact mul_le_of_le_one_right (sq_nonneg _) hζ1
    have h7 : (f-e)^2/ζ ≤ 2*(e^2+f^2)/ζ := by gcongr; nlinarith [sq_nonneg (e+f)]
    have h8 : 4/ζ*(e^2+f^2) = 2*(2*(e^2+f^2)/ζ) := by ring
    rw [h8]; nlinarith
  rw [h2]
  calc _ ≤ ((1+ζ)*a^2 + 4/ζ*(e^2+f^2)) / wid d i j := by gcongr
    _ = (1+ζ)*(a^2/wid d i j) + 4/ζ*(e^2+f^2)/wid d i j := by ring
    _ ≤ (1+ζ)*ene d c i j + 4/ζ*(e^2+f^2)/ζ := by gcongr
    _ = _ := by field_simp

/-- **The noise of a separated set of contacts.** -/
theorem noise_le (hd : 0 < d) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hθ : 0 < θ) (hK : Sep d ζ K)
    (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≤ q) (hcq : W q = c q)
    (hc : ∀ x ∈ K, p ≤ x → x < q → (W x - c x) * (W (x+1) - c (x+1)) ≤ 0) :
    tot (nse d W) K p q ≤ (1+ζ)*ene d c p q +
      16/ζ^2*(wid d p q/ζ*θ + fou W p q/θ + d*ene d c p q) := by
  have key := chain_induct (P := fun k => k ≤ q → tot (nse d W) K p k ≤
      (1+ζ)*ene d c p k + 16/ζ^2*(wid d p k/ζ*θ + fou W p k/θ + d*ene d c p k) +
        4/ζ^2*(W k - c k)^2) hp
    (fun _ => by simp only [tot_self, ene, fou, wid_self, Finset.Ico_self, Finset.sum_empty]
                 simp only [mul_zero, zero_div, zero_mul, add_zero, zero_add]; positivity)
    (fun i j hi' hj h1 h2 h3 ih hjq => ?_) q hq hpq le_rfl
  · rw [hcq, sub_self] at key
    simpa using key
  have ih := ih (by omega)
  have hw := hK i hi' j hj h2
  have b1 := noise_bin (W := W) (c := c) hd hζ hζ1 h2 hw
  have hζ2 : 0 < 4/ζ^2 := by positivity
  -- the difference at i and at j
  have b2 := contact_sq hθ (hc i hi' h1 (by omega))
  have b3 := single_le_fou W h2
  have b4 := single_le_ene hd c h2
  have b6 : θ ≤ wid d i j/ζ*θ := by
    refine le_mul_of_one_le_left hθ.le ?_
    rwa [le_div_iff₀ hζ, one_mul]
  have b7 : (W i - c i)^2 ≤ 2*(wid d i j/ζ*θ + fou W i j/θ + d*ene d c i j) := by
    have : (W (i+1) - W i)^4/θ ≤ fou W i j/θ := by gcongr
    linarith
  rw [tot_add _ K h1 h2.le, tot_bin hi' hj h3, stepOf_nse hd h2, ene_add d c h1 h2.le,
    fou_add W h1 h2.le, ← wid_add d p i j]
  have b8 := mul_le_mul_of_nonneg_left b7 hζ2.le
  have e1 : (wid d p i + wid d i j)/ζ*θ = wid d p i/ζ*θ + wid d i j/ζ*θ := by ring
  have e2 : (fou W p i + fou W i j)/θ = fou W p i/θ + fou W i j/θ := by ring
  have e3 : (16:ℝ)/ζ^2 = 4*(4/ζ^2) := by ring
  rw [e3] at ih
  rw [e1, e2, e3]
  linarith

/-- For a single short bin the noise is at most the energy. -/
theorem noise_short (hd : 0 < d) (h : i < j) (h1 : W i = c i) (h2 : W j = c j) :
    stepOf (nse d W) i j ≤ ene d c i j := by
  rw [stepOf_nse hd h, h1, h2]; exact sq_le_ene hd c h

/-! ### The two bounds -/

theorem mem_zer {e : ℕ → ℝ} : x ∈ zer e 1 p q ↔
    x = p ∨ x = q ∨ (p ≤ x ∧ x < q ∧ e x * e (x+1) ≤ 0) := by
  simp [zer, and_assoc]

/-- The knots of a partition are contacts of its interpolation. -/
theorem knot_mem_zer {π : Finset ℕ} {m k : ℕ} (hk : k ∈ π) (hkm : k ≤ m) :
    k ∈ zer (fun x => W x - Itp d W π x) 1 0 m := by
  rcases hkm.eq_or_lt with rfl | h
  · exact right_mem_zer _ _ _ _
  · exact mem_zer.2 (.inr (.inr ⟨Nat.zero_le k, h, by simp [Itp_knot d W hk]⟩))

/-- At every point of the contact set before m there is a contact. -/
theorem zer_contact {π : Finset ℕ} {m : ℕ} (h0 : 0 ∈ π)
    (hx : x ∈ zer (fun x => W x - Itp d W π x) 1 0 m) (hxm : x < m) :
    (W x - Itp d W π x) * (W (x+1) - Itp d W π (x+1)) ≤ 0 := by
  rcases mem_zer.1 hx with rfl | rfl | h
  · simp [Itp_knot d W h0]
  · exact absurd hxm (lt_irrefl _)
  · exact h.2.2

theorem fou_zero (W : ℕ → ℝ) (m : ℕ) :
    fou W 0 m = ∑ x ∈ Finset.range m, (W (x+1) - W x)^4 := by
  rw [fou, Finset.range_eq_Ico]

/-- The cubes of a set of contacts are at most those of the partition. -/
theorem cub_zer_le {π : Finset ℕ} {m : ℕ} (hd : 0 < d) (h0 : 0 ∈ π) (hm : m ∈ π) :
    cub d (zer (fun x => W x - Itp d W π x) 1 0 m) 0 m ≤ cub d π 0 m := by
  have h1 : cub d π 0 m = cub d (π.filter (· ≤ m)) 0 m :=
    tot_congr h0 hm (fun k _ h => by simp [h]) (Nat.zero_le m)
  rw [h1]
  refine cub_mono hd (fun k hk => ?_) (by simp [h0]) (by simp [hm])
  rw [Finset.mem_filter] at hk
  exact knot_mem_zer hk.1 hk.2

/-- **Lemma A2.** -/
theorem lemA2 : LemA2 := by
  intro s d ζ θ W m π hs hs1 hd hζ hζ1 hθ hθ1 hm h0 h1
  set c := Itp d W π with hcdef
  set Z := zer (fun x => W x - c x) 1 0 m with hZdef
  have hl : wid d 0 m = m*d := by simp [wid]
  have hZ0 : 0 ∈ Z := left_mem_zer _ _ _ _
  have hZm : m ∈ Z := right_mem_zer _ _ _ _
  obtain ⟨K, hKZ, hK0, hKm, hKe⟩ := exists_mrg s d hZ0 hZm
  obtain ⟨L, hLK, hL0, hLm, hLs, hLc⟩ := exists_sep hd hζ hζ1 hK0 hKm (by rw [hl]; linarith)
  have b1 := noise_le (W := W) (c := c) hd hζ hζ1 hθ hLs hL0 hLm (Nat.zero_le m)
    (Itp_knot d W h1).symm fun x hx _ h3 => zer_contact h0 (hKZ (hLK hx)) h3
  have b2 := best_le_tot (G := pcst s d W) hL0 hLm (Nat.zero_le m)
  rw [tot_pcst_eq, tot_pen] at b2
  have b3 : ∑ x ∈ Finset.Ico 0 m, s / ((hi L x : ℝ) - lo L x) ≤
      ∑ x ∈ Finset.Ico 0 m, s / ((hi K x : ℝ) - lo K x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    have h3 := one_le_len hKm hx.2
    have h4 := wid_mono hd hLK hL0 hLm hx.1 hx.2
    exact div_le_div_of_nonneg_left hs (by linarith) (le_of_mul_le_mul_right h4 hd)
  rw [tot_pen] at hKe
  have b4 := mrg_le_len hd hs hs1 hZ0 hZm (by rw [hl]; exact hm)
  have b5 := cub_zer_le (d := d) (W := W) hd h0 h1
  rw [← hcdef, ← hZdef] at b5
  have b6 : ene d c 0 m = tot (nse d W) π 0 m := ene_eq hd π h1
  have b7 : 0 ≤ ∑ x ∈ Finset.Ico 0 m, s / ((hi K x : ℝ) - lo K x) :=
    Finset.sum_nonneg fun x hx => share_nonneg hs hKm (Finset.mem_Ico.1 hx).2
  have b8 := ene_nonneg hd c 0 m
  have b9 := cub_nonneg hd Z 0 m
  have b10 := cub_nonneg hd π 0 m
  have b0 : cub d K 0 m ≤ 7*cub d π 0 m + 3*(m*d) := by rw [hl] at b4; linarith
  have c1 : ζ*cub d K 0 m ≤ ζ*(7*cub d π 0 m + 3*(m*d)) := mul_le_mul_of_nonneg_left b0 hζ.le
  rw [tot_cst_eq, ← b6, rem, ← fou_zero]
  rw [hl] at b1 hLc
  have c2 : 16/ζ^2*(m*d/ζ*θ + fou W 0 m/θ + d*ene d c 0 m) ≤ 16/ζ^2*((m*d/ζ+1)*θ +
      fou W 0 m/θ + d*(ene d c 0 m + cub d π 0 m)) := by
    gcongr
    · linarith
    · linarith
  have c3 := mul_nonneg hζ.le b8
  have c4 := mul_nonneg hζ.le b10
  have c5 : 0 ≤ ζ*(m*d) := mul_nonneg hζ.le (by linarith)
  linarith

/-- **Lemma A3.** -/
theorem lemA3 : LemA3 := by
  intro s d ζ θ W m π hs hd hζ hζ1 hθ hθ1 hm h0 h1
  set c := Itp d W π with hcdef
  set Z := zer (fun x => W x - c x) 1 0 m with hZdef
  have hl : wid d 0 m = m*d := by simp [wid]
  -- thinning to the knots of π
  have a1 : mrg s d Z 0 m ≤ tot (pen s d) π 0 m - cub d Z 0 m := by
    rw [show tot (pen s d) π 0 m = tot (pen s d) (π.filter (· ≤ m)) 0 m from
      tot_congr h0 h1 (fun k _ h => by simp [h]) (Nat.zero_le m)]
    refine mrg_le_of (fun k hk => ?_) (by simp [h0]) (by simp [h1])
    rw [Finset.mem_filter] at hk
    exact knot_mem_zer hk.1 hk.2
  -- the free optimum, bin by bin
  have a2 := chain_induct (P := fun k => k ≤ m → best (cst d W) 0 k ≤ (1+ζ)*ene d c 0 k +
      16/ζ^2*(wid d 0 k/ζ*θ + fou W 0 k/θ + d*ene d c 0 k) +
        ((1+6*ζ)*cub d Z 0 k + 2*ζ*wid d 0 k)) h0
    (fun _ => by simp [best_self, ene, fou, wid_self, cub, tot_self])
    (fun i j hi' hj h2 h3 h4 ih hjm => ?_) m h1 (Nat.zero_le m) le_rfl
  · rw [hl] at a2
    have b5 := cub_zer_le (d := d) (W := W) hd h0 h1
    rw [← hcdef, ← hZdef] at b5
    have b6 : ene d c 0 m = tot (nse d W) π 0 m := ene_eq hd π h1
    have b8 := ene_nonneg hd c 0 m
    have b9 := cub_nonneg hd Z 0 m
    have b10 := cub_nonneg hd π 0 m
    rw [tot_pcst_eq, tot_cst_eq, ← b6, rem, ← fou_zero]
    have c1 : ζ*cub d Z 0 m ≤ ζ*cub d π 0 m := mul_le_mul_of_nonneg_left b5 hζ.le
    have c2 : 16/ζ^2*(m*d/ζ*θ + fou W 0 m/θ + d*ene d c 0 m) ≤ 16/ζ^2*((m*d/ζ+1)*θ +
        fou W 0 m/θ + d*(ene d c 0 m + cub d π 0 m)) := by
      gcongr
      · linarith
      · linarith
    have c3 := mul_nonneg hζ.le b8
    have c4 := mul_nonneg hζ.le b10
    have c5 : 0 ≤ ζ*(m*d) := mul_nonneg hζ.le (by linarith)
    linarith
  have ih := ih (by omega)
  have hiZ : i ∈ Z := knot_mem_zer hi' (by omega)
  have hjZ : j ∈ Z := knot_mem_zer hj hjm
  have hij := wid_pos hd h3
  have e1 := ene_nonneg hd c i j
  have e2 := cub_nonneg hd Z i j
  have e3 : 0 ≤ fou W i j := Finset.sum_nonneg fun _ _ => by positivity
  -- the bin from i to j
  have step : best (cst d W) i j ≤ (1+ζ)*ene d c i j +
      16/ζ^2*(wid d i j/ζ*θ + fou W i j/θ + d*ene d c i j) +
        ((1+6*ζ)*cub d Z i j + 2*ζ*wid d i j) := by
    rcases le_total ζ (wid d i j) with h5 | h5
    · obtain ⟨L, hLZ, hLi, hLj, hLs, hLc⟩ := exists_sep hd hζ hζ1 hiZ hjZ h5
      have b1 := noise_le (W := W) (c := c) hd hζ hζ1 hθ hLs hLi hLj h3.le
        (Itp_knot d W hj).symm fun x hx _ h6 => zer_contact h0 (hLZ hx) (by omega)
      have b2 := best_le_tot (G := cst d W) hLi hLj h3.le
      rw [tot_cst_eq] at b2
      linarith
    · have b1 := noise_short (W := W) (c := c) hd h3 (Itp_knot d W hi').symm
        (Itp_knot d W hj).symm
      have b2 := best_le_step (cst d W) h3
      rw [stepOf_cst hd h3] at b2
      rw [stepOf_nse hd h3] at b1
      have b3 : wid d i j ^ 3 ≤ ζ*wid d i j := by
        have : wid d i j ^ 2 ≤ ζ := by nlinarith
        nlinarith
      have b4 : 0 ≤ 16/ζ^2*(wid d i j/ζ*θ + fou W i j/θ + d*ene d c i j) := by positivity
      have b5 : 0 ≤ (1+6*ζ)*cub d Z i j := by positivity
      have b6 := mul_nonneg hζ.le e1
      have b7 := mul_nonneg hζ.le hij.le
      linarith
  refine (best_add _ h2 h3.le).trans ((add_le_add ih step).trans (le_of_eq ?_))
  rw [ene_add d c h2 h3.le, fou_add W h2 h3.le, cub_add d Z h2 h3.le, ← wid_add d 0 i j]
  ring

end OracleCount.PriceLimit
