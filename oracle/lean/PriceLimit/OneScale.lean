module

public import PriceLimit.Lists
import Mathlib.Tactic

/-! # Lemma B: one scale for all curves

The bad event is the union of the event of `wild_le` and, over the finite set of all lists, of the
events of `one_list`. It is chosen before the curves. Outside it, the blocks in active leaves are
controlled by the list of the curve, and the other blocks have small terms (`rest_le`). -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh Classical

variable {d δ Λ A₀ B : ℝ} {b I M k : ℕ} {g u : ℕ → ℝ} {X : (ℕ → ℝ) → ℝ → ℝ}

/-! ### The blocks that are not in active leaves -/

theorem Local.mean_nonneg (hX : Local d b B X) (z : ℝ) : 0 ≤ ∫ g, X g z ∂gaussLaw :=
  integral_nonneg fun g => hX.nonneg g z

theorem Local.mean_le (hX : Local d b B X) (hB : 0 ≤ B) (z : ℝ) :
    ∫ g, X g z ∂gaussLaw ≤ B*√(b*d) := by
  refine (hX.mean z).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem Local.diff_le (hX : Local d b B X) (hB : 0 ≤ B) (g : ℕ → ℝ) (z : ℝ) :
    |X g z - ∫ g', X g' z ∂gaussLaw| ≤ B*√(b*d) :=
  abs_sub_le_of_nonneg_of_le (hX.nonneg g z) (hX.le g z) (hX.mean_nonneg z) (hX.mean_le hB z)

/-- Far from the level and with a calm path the term is very small. -/
theorem Local.diff_far (hX : Local d b B X) (hd : 0 < d) (hb : 0 < b) (h1 : b*d ≤ 1)
    (hB : 0 ≤ B) (g : ℕ → ℝ) (z : ℝ) (hz : 2*(4*lgt (b*d))*√(b*d) < |z|)
    (hg : ∀ k ≤ b, |path d g k| ≤ 4*lgt (b*d)*√(b*d)) :
    |X g z - ∫ g', X g' z ∂gaussLaw| ≤ B*√(b*d)*Real.exp (-(4*lgt (b*d))) := by
  have hw : 0 < √(b*d) := by positivity
  have hL := one_le_lgt (by positivity : 0 ≤ (b:ℝ)*d) h1
  refine abs_sub_le_of_nonneg_of_le (hX.nonneg g z) (hX.far g z hz hg) (hX.mean_nonneg z)
    ((hX.mean z).trans ?_)
  have h2 : 4*lgt (b*d) ≤ |z|/√(b*d) := by
    rw [le_div_iff₀ hw]
    have : 0 ≤ 4*lgt (b*d)*√(b*d) := by positivity
    linarith
  gcongr

/-- The blocks in wild intervals. -/
def wildB (d : ℝ) (b I M : ℕ) (g : ℕ → ℝ) : Finset ℕ :=
  (Finset.range (M*4^I)).filter fun k => ∃ i ≤ I, Wild d b i g (k/4^i)

theorem wildB_card (d : ℝ) (b I M : ℕ) (g : ℕ → ℝ) : ((wildB d b I M g).card : ℝ) ≤
    ∑ i ∈ Finset.range (I+1),
      (((Finset.range (M*4^(I-i))).filter (Wild d b i g)).card : ℝ)*4^i := by
  have h1 : wildB d b I M g ⊆ (Finset.range (I+1)).biUnion fun i =>
      (Finset.range (M*4^I)).filter fun k => Wild d b i g (k/4^i) := fun k hk => by
    obtain ⟨h1, i, hi, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi),
      Finset.mem_filter.2 ⟨h1, h2⟩⟩
  have h2 : ∀ i ∈ Finset.range (I+1),
      ((Finset.range (M*4^I)).filter fun k => Wild d b i g (k/4^i)).card ≤
        4^i*((Finset.range (M*4^(I-i))).filter (Wild d b i g)).card := fun i hi => by
    have hi' : i ≤ I := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine Finset.card_le_mul_card_image_of_maps_to (f := (· / 4^i)) (fun k hk => ?_) _
      fun c _ => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2
        ⟨Finset.mem_range.2 (div_lt_nodes hi' (Finset.mem_range.1 h1)), h2⟩
    · refine (Finset.card_le_card (t := Finset.Ico (c*4^i) (c*4^i+4^i)) fun k hk => ?_).trans
        (by simp)
      have h3 : k/4^i = c := (Finset.mem_filter.1 hk).2
      have h4 := Nat.div_mul_le_self k (4^i)
      have h5 := Nat.lt_div_mul_add (a := k) (b := 4^i) (by positivity)
      rw [h3] at h4 h5
      exact Finset.mem_Ico.2 ⟨h4, h5⟩
  have h3 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum h2))
  calc ((wildB d b I M g).card : ℝ) ≤ ((∑ i ∈ Finset.range (I+1),
        4^i*((Finset.range (M*4^(I-i))).filter (Wild d b i g)).card : ℕ) : ℝ) := Nat.cast_le.2 h3
    _ = _ := by push_cast; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The term of block k. -/
def trm (d δ : ℝ) (b I : ℕ) (X : (ℕ → ℝ) → ℝ → ℝ) (g u : ℕ → ℝ) (k : ℕ) : ℝ :=
  X (shft (k*b) g) (path d g (k*b) - lev d δ b I (path d g) u k) -
    ∫ g', X g' (path d g (k*b) - lev d δ b I (path d g) u k) ∂gaussLaw

theorem rest_term (hX : Local d b B X) (hd : 0 < d) (hb : 0 < b) (h1 : b*d ≤ 1) (hB : 0 ≤ B)
    (hk : k ∈ leafB d δ b I M u) (hk1 : k ∉ actB d δ b I M g u) (hk2 : k ∉ wildB d b I M g) :
    |trm d δ b I X g u k| ≤ B*√(b*d)*Real.exp (-(4*lgt (b*d))) := by
  have hkn := (Finset.mem_filter.1 hk).1
  have h2 (i : ℕ) (hi : i ≤ I) : ¬ Wild d b i g (k/4^i) := fun h =>
    hk2 (Finset.mem_filter.2 ⟨hkn, i, hi, h⟩)
  refine hX.diff_far hd hb h1 hB _ _ (not_le.1 fun h => hk1 (Finset.mem_filter.2 ⟨hk,
    h2 _ (lvl_le d δ b I u k), k, Finset.mem_range.1 hkn, rfl, h⟩)) fun x hx => ?_
  have h3 := h2 0 (Nat.zero_le I)
  rw [pow_zero, Nat.div_one] at h3
  by_contra h
  refine h3 ⟨k*b+x, by simp, by simp only [pow_zero, one_mul, add_mul]; omega, ?_⟩
  simp only [pow_zero, one_mul]
  rw [path_shft, add_sub_cancel_left]
  exact not_le.1 h

/-- All blocks in leaves that are not active. -/
theorem rest_le (hX : Local d b B X) (hd : 0 < d) (hb : 0 < b) (h1 : b*d ≤ 1) (hB : 0 ≤ B)
    (hw : ((wildB d b I M g).card : ℝ) ≤ (M*4^I*b:ℕ)*d*(b*d)) (u : ℕ → ℝ) :
    ∑ k ∈ leafB d δ b I M u \ actB d δ b I M g u, |trm d δ b I X g u k| ≤
      2*B*(b*d)^(3/2:ℝ)*((M*4^I*b:ℕ)*d) := by
  have hτ : 0 < (b:ℝ)*d := by positivity
  have hs : (b*d:ℝ)^(3/2:ℝ) = b*d*√(b*d) := by
    rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hτ, Real.rpow_one]
  set F := leafB d δ b I M u \ actB d δ b I M g u
  have hF : F ⊆ Finset.range (M*4^I) := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have h2 : ∀ k ∈ F, |trm d δ b I X g u k| ≤
      (if k ∈ wildB d b I M g then B*√(b*d) else 0) +
        B*√(b*d)*Real.exp (-(4*lgt (b*d))) := fun k hk => by
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hk
    split_ifs with h5
    · exact (hX.diff_le hB _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [zero_add]; exact rest_term hX hd hb h1 hB h3 h4 h5
  have h3 : Real.exp (-(4*lgt (b*d))) ≤ (b*d)^2 := by
    rw [show -(4*lgt (b*d)) = -lgt (b*d) + -lgt (b*d) + -lgt (b*d) + -lgt (b*d) by ring,
      Real.exp_add, Real.exp_add, Real.exp_add, exp_neg_lgt hτ]
    have h4 : (b*d)*Real.exp (-1) ≤ b*d :=
      mul_le_of_le_one_right hτ.le (Real.exp_le_one_iff.2 (by norm_num))
    calc _ ≤ (b*d)*(b*d)*(b*d)*(b*d) := by gcongr
      _ ≤ (b*d)*(b*d)*1*1 := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hs]
  have h4 : (((F.filter fun k => k ∈ wildB d b I M g).card : ℕ) : ℝ) ≤
      (M*4^I*b:ℕ)*d*(b*d) := (Nat.cast_le.2 (Finset.card_le_card fun k hk =>
    (Finset.mem_filter.1 hk).2)).trans hw
  have h5 : (F.card : ℝ) ≤ M*4^I := by
    have := Finset.card_le_card hF
    rw [Finset.card_range] at this
    exact_mod_cast this
  calc _ ≤ (M*4^I*b:ℕ)*d*(b*d)*(B*√(b*d)) + M*4^I*(B*√(b*d)*(b*d)^2) := by gcongr
    _ = _ := by push_cast; ring

/-! ### Numbers -/

theorem jj_sqrt {τ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    jj τ δ*√τ = τ^(1/6:ℝ)*δ^(-(2/3):ℝ) := by
  have h1 : (δ^2)^(-(1/3):ℝ) = δ^(-(2/3):ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  rw [jj, Real.mul_rpow (by positivity) hτ.le, h1, Real.sqrt_eq_rpow, mul_assoc,
    ← Real.rpow_add hτ, mul_comm]
  norm_num

theorem rate_sq {τ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    (τ^(1/12:ℝ)*δ^(-(1/3):ℝ))^2 = τ^(1/6:ℝ)*δ^(-(2/3):ℝ) := by
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le,
    ← Real.rpow_mul hδ.le]
  norm_num

/-- The number of levels against exp(4L). -/
theorem levels_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : τ ≤ δ) (hδ1 : δ ≤ 1) :
    (2*(⌊4*(4*lgt τ)/(δ*√τ) + 1/2⌋₊:ℝ)+1)/τ ≤ Real.exp (4*lgt τ) := by
  have hL := one_le_lgt hτ.le hτ1
  have hδ0 : 0 < δ := hτ.trans_le hδ
  have hs1 : √τ ≤ 1 := Real.sqrt_le_one.2 hτ1
  have hs2 : τ ≤ √τ := by
    rw [Real.le_sqrt hτ.le hτ.le]; nlinarith
  have hs0 : 0 < √τ := by positivity
  have h1 := Nat.floor_le (show 0 ≤ 4*(4*lgt τ)/(δ*√τ) + 1/2 by positivity)
  have h2 : 1 ≤ 1/(δ*√τ) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc δ*√τ ≤ 1*1 := by gcongr
      _ = 1 := one_mul 1
  have h3 : 2*(⌊4*(4*lgt τ)/(δ*√τ) + 1/2⌋₊:ℝ)+1 ≤ 48*lgt τ*(1/(δ*√τ)) := by
    have h4 : 4*(4*lgt τ)/(δ*√τ) = 16*lgt τ*(1/(δ*√τ)) := by ring
    rw [h4] at h1 ⊢
    have h5 : 1*1 ≤ lgt τ*(1/(δ*√τ)) := by gcongr
    linarith
  have h4 : 1/(δ*√τ) ≤ 1/(τ*τ) := by gcongr
  have h5 : lgt τ*τ ≤ 1 := by
    have h6 := Real.log_le_sub_one_of_pos (inv_pos.2 hτ)
    rw [Real.log_inv] at h6
    calc _ ≤ τ⁻¹*τ := by gcongr; unfold lgt; linarith
      _ = 1 := inv_mul_cancel₀ hτ.ne'
  have h6 : Real.exp (4*lgt τ) = Real.exp 4/τ^4 := by
    have h7 := exp_neg_lgt hτ
    have h8 : Real.exp (lgt τ) = Real.exp 1/τ := by
      rw [← neg_neg (lgt τ), Real.exp_neg, h7, Real.exp_neg]; field_simp
    rw [show 4*lgt τ = ((4:ℕ):ℝ)*lgt τ by norm_num, Real.exp_natCast_mul, h8, div_pow,
      ← Real.exp_natCast_mul]
    norm_num
  have h7 : 48 ≤ Real.exp 4 := by
    have h8 := Real.exp_one_gt_d9
    have h9 : Real.exp 4 = Real.exp 1^4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h9]
    calc (48:ℝ) ≤ 2.7^4 := by norm_num
      _ ≤ _ := by gcongr; linarith
  rw [h6, div_le_div_iff₀ hτ (by positivity)]
  calc _ ≤ 48*lgt τ*(1/(τ*τ))*τ^4 := by gcongr; exact h3.trans (by gcongr)
    _ = 48*(lgt τ*τ)*τ := by field_simp
    _ ≤ Real.exp 4*1*τ := by gcongr
    _ = _ := by ring

/-! ### The event for the lists -/

/-- The event that B1 fails for the list f. -/
def failS (d δ θ c H : ℝ) (b I M : ℕ) (X : (ℕ → ℝ) → ℝ → ℝ) (f : Finset (ℕ × ℕ × ℤ)) :
    Set (ℕ → ℝ) :=
  {g | θ*c*(∑ k ∈ covB I M f, ∫ g', X g' (hgt d δ b f k g) ∂gaussLaw) + H/θ <
    |∑ k ∈ covB I M f, (X (shft (k*b) g) (hgt d δ b f k g) -
      ∫ g', X g' (hgt d δ b f k g) ∂gaussLaw)|}

theorem failS_measurable (hX : Local d b B X) (θ c H : ℝ) (f : Finset (ℕ × ℕ × ℤ)) :
    MeasurableSet (failS d δ θ c H b I M X f) := by
  have h1 (k : ℕ) : Measurable fun g => ∫ g', X g' (hgt d δ b f k g) ∂gaussLaw :=
    (mean_measurable hX.meas).comp (hgt_measurable d δ b f k)
  have h2 (k : ℕ) := term_measurable (b := b) hX.meas (hgt_measurable d δ b f) k
  refine measurableSet_lt (((Finset.measurable_fun_sum _ fun k _ => h1 k).const_mul _).add_const _)
    (continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun k _ => (h2 k).sub (h1 k)))

theorem failS_prob (hX : Local d b B X) {θ H : ℝ} (hθ : 0 < θ) (hθB : θ*(B*√(b*d)) ≤ 1)
    (hH : 0 < H) (f : Finset (ℕ × ℕ × ℤ)) :
    gaussLaw.real (failS d δ θ (B*√(b*d)) H b I M X f) ≤ 2*Real.exp (-H) :=
  one_list hX.meas hX.dep hX.nonneg hX.le (hgt_measurable d δ b f) (hgt_dep d δ b f) hθ hθB hH _

/-- The sum of the means over the active blocks. -/
theorem mean_sum (hX : Local d b B X) (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (hB : 0 ≤ B) (hA : 0 ≤ A₀) (hu : Curve d Λ (M*4^I*b) u)
    (hT : ∀ u, Curve d Λ (M*4^I*b) u →
      locT d b (M*4^I*b) (fun x => path d g x - u x) ≤ A₀*((M*4^I*b:ℕ)*d)) :
    ∑ k ∈ actB d δ b I M g u,
      ∫ g', X g' (path d g (k*b) - lev d δ b I (path d g) u k) ∂gaussLaw ≤
        185*B*A₀*((M*4^I*b:ℕ)*d) := by
  have hw : 0 < √(b*d) := by positivity
  have hl : 0 ≤ ((M*4^I*b:ℕ):ℝ)*d := by positivity
  have h1 := exp_sum_le (d := d) (A := A₀) (b := b) (m := M*4^I*b)
    (e := fun x => path d g x - u x) hd hb fun y => by
      have h3 := hT (fun x => u x + y) (by
        unfold Curve ene at hu ⊢
        simpa only [add_sub_add_right_eq_sub] using hu)
      simpa only [sub_add_eq_sub_sub] using h3
  rw [Nat.mul_div_cancel _ hb] at h1
  set E : ℕ → ℝ := fun k => Real.exp (-(|path d g (k*b) - u (k*b)|/√(b*d)))
  have h2 : ∀ k ∈ actB d δ b I M g u,
      ∫ g', X g' (path d g (k*b) - lev d δ b I (path d g) u k) ∂gaussLaw ≤
        B*√(b*d)*(Real.exp 1*E k) := fun k hk => by
    refine (hX.mean _).trans ?_
    simp only [E]
    rw [← Real.exp_add]
    gcongr
    have h3 := lev_close hd hb hδ (path d g) (Finset.mem_filter.1 hk).1 le_rfl
      (Nat.mul_le_mul_right b (Nat.le_succ k))
    have h4 : |path d g (k*b) - u (k*b)| ≤
        |path d g (k*b) - lev d δ b I (path d g) u k| + √(b*d) := by
      have h5 := abs_sub_le (path d g (k*b)) (lev d δ b I (path d g) u k) (u (k*b))
      rw [abs_sub_comm (lev d δ b I (path d g) u k)] at h5
      have h6 : 2*δ*√(b*d) ≤ 1*√(b*d) := by gcongr; linarith
      linarith
    have h5 : |path d g (k*b) - u (k*b)|/√(b*d) ≤
        |path d g (k*b) - lev d δ b I (path d g) u k|/√(b*d) + 1 := by
      rw [div_add_one hw.ne']; gcongr
    linarith
  refine (Finset.sum_le_sum h2).trans ?_
  have h3 : ∑ k ∈ actB d δ b I M g u, E k ≤ ∑ k ∈ Finset.range (M*4^I), E k :=
    Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _)) fun _ _ _ => (Real.exp_pos _).le
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc _ ≤ B*√(b*d)*(Real.exp 1*(25*A₀*((M*4^I*b:ℕ)*d)/√(b*d))) := by
        gcongr
        exact h3.trans h1
    _ = Real.exp 1*25*(B*A₀*((M*4^I*b:ℕ)*d)) := by field_simp
    _ ≤ 185*(B*A₀*((M*4^I*b:ℕ)*d)) := by
        gcongr
        linarith [Real.exp_one_lt_d9]
    _ = _ := by ring

/-! ### Lemma B -/

/-- **Lemma B.** -/
theorem lemB {Λ : ℝ} (hΛ : 1 ≤ Λ) : LemB Λ := by
  intro d δ b I M hd hb hM hI hI1 hτδ hδ1 hiii
  have hτ : 0 < (b:ℝ)*d := by positivity
  have hδ : 0 < δ := hτ.trans_le hτδ
  have h4I : (1:ℝ) ≤ 4^I := one_le_pow₀ (by norm_num)
  have hτ1 : (b:ℝ)*d ≤ 1 := by linarith
  have hδ1' : δ ≤ 1 := by linarith
  refine ⟨fun _ u => leafB d δ b I M u, fun W u => lev d δ b I W u, fun W u hu =>
    ⟨Finset.filter_subset _ _, bad_count hd hb hδ hu,
      fun k hk x h1 h2 => lev_close hd hb hδ W hk h1 h2⟩, fun A₀ B X hA hB hX => ?_⟩
  have hL := one_le_lgt hτ.le hτ1
  have hJ1 := one_le_jj hτ hτ1 hδ hδ1'
  have hJY := jj_sqrt hτ hδ
  have hy := rate_sq hτ hδ
  have hZ := levels_le hτ hτ1 hτδ hδ1'
  have hM0 : (0:ℝ) < M := Nat.cast_pos.2 hM
  have hl : 0 < ((M*4^I*b:ℕ):ℝ)*d := by positivity
  have hle : (M:ℝ)*4^I*(b*d) = (M*4^I*b:ℕ)*d := by push_cast; ring
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A₀ := by linarith
  set τ : ℝ := b*d with hτdef
  set L := lgt τ with hLdef
  set J := jj τ δ
  set l : ℝ := (M*4^I*b:ℕ)*d with hldef
  set Y := τ^(1/6:ℝ)*δ^(-(2/3):ℝ) with hY
  set y := τ^(1/12:ℝ)*δ^(-(1/3):ℝ) with hydef
  have hw : 0 < √τ := by positivity
  have hy0 : 0 < y := by positivity
  have hY0 : 0 < Y := by positivity
  have hiii' : 5*Λ*L^3*Y ≤ 1 := by rw [hY, ← mul_assoc]; exact hiii
  -- the numbers
  set r := 112*Λ*A₀*L^2*J*l with hr
  have hr0 : l ≤ r := by
    calc l = 1*1*1*1^2*1*l := by ring
      _ ≤ 112*Λ*A₀*L^2*J*l := by gcongr; norm_num
  set H := 3*l + 4*L*r with hH
  have hH0 : 0 < H := by positivity
  have hH1 : H ≤ 784*Λ*A₀*L^3*J*l := by
    have h1 : 1*l ≤ L*r := by gcongr
    calc H ≤ 7*(L*r) := by rw [hH]; linarith
      _ = _ := by rw [hr]; ring
  set c := B*√τ with hc
  have hc0 : 0 < c := by positivity
  set q := 185*B*A₀*l with hq
  have hq0 : 0 < q := by positivity
  set R := √(H*c*q) with hR
  have hR0 : 0 < R := by positivity
  have hR2 : R^2 = H*c*q := Real.sq_sqrt (by positivity)
  have hHc : H*c ≤ 784*Λ*A₀*L^3*B*Y*l := by
    calc _ ≤ 784*Λ*A₀*L^3*J*l*c := by gcongr
      _ = 784*Λ*A₀*L^3*B*(J*√τ)*l := by rw [hc]; ring
      _ = _ := by rw [hJY]
  have hRq : R ≤ q := by
    refine le_of_sq_le_sq ?_ hq0.le
    rw [hR2, sq]
    refine mul_le_mul_of_nonneg_right (hHc.trans ?_) hq0.le
    calc _ = 784/5*(5*Λ*L^3*Y)*(B*A₀*l) := by ring
      _ ≤ 185*1*(B*A₀*l) := by gcongr; norm_num
      _ = q := by rw [hq]; ring
  have hR3 : 2*R ≤ 800*Λ*A₀*B*L^2*τ^(1/12:ℝ)*δ^(-(1/3):ℝ)*l := by
    have h1 : R ≤ 400*Λ*A₀*B*L^2*y*l := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hR2]
      calc _ ≤ 784*Λ*A₀*L^3*B*Y*l*q := by gcongr
        _ = 145040*(Λ*1)*A₀^2*B^2*(L^3*1)*Y*l^2 := by rw [hq]; ring
        _ ≤ 160000*(Λ*Λ)*A₀^2*B^2*(L^3*L)*Y*l^2 := by gcongr; norm_num
        _ = _ := by rw [← hy]; ring
    calc 2*R ≤ 2*(400*Λ*A₀*B*L^2*y*l) := by gcongr
      _ = _ := by rw [hydef]; ring
  set θ := R/(c*q) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθc : θ*c ≤ 1 := by
    have : θ*c = R/q := by rw [hθ]; field_simp
    rw [this]; exact (div_le_one hq0).2 hRq
  have hθ1 : θ*c*q = R := by rw [hθ]; field_simp
  have hθ2 : H/θ = R := by
    rw [hθ, div_div_eq_mul_div, div_eq_iff hR0.ne', ← mul_assoc, ← hR2, sq]
  -- the lists
  set N := ⌊r⌋₊
  set Z := ⌊4*(4*L)/(δ*√τ) + 1/2⌋₊ with hZdef
  set E₁ : Set (ℕ → ℝ) := {g | l*τ < ∑ i ∈ Finset.range (I+1),
    (((Finset.range (M*4^(I-i))).filter (Wild d b i g)).card : ℝ)*4^i} with hE₁
  have hE₁m : MeasurableSet E₁ := by
    have h1 : E₁ = {g | l*τ < ∑ j ∈ Finset.range M, wildN d b I (shft (j*(4^I*b)) g)} := by
      ext g; simp only [hE₁, mem_ofPred_eq, wild_sum]
    rw [h1]
    exact measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun j _ =>
      (wildN_measurable d b I).comp (shft_measurable _))
  refine ⟨(⋃ f ∈ fam I M Z N, failS d δ θ c H b I M X f) ∪ E₁,
    (Finset.measurableSet_biUnion _ fun f _ => failS_measurable hX θ c H f).union hE₁m,
    (measureReal_union_le _ _).trans (add_le_add ?_ (wild_le hd hb hM hI hI1)),
    fun g hg hT u hu => ?_⟩
  · -- the union bound
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun f _ => failS_prob hX hθ0 hθc hH0 f).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ((fam I M Z N).card : ℝ) ≤ Real.exp (4*L*r)*Real.exp (2*l) := by
      refine (fam_card I M Z N hτ hτ1).trans ?_
      rw [hle]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc _ ≤ Real.exp (4*L)^N := by gcongr
        _ = Real.exp (N*(4*L)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ _ := by
          rw [mul_comm (4*L)]
          gcongr
          exact Nat.floor_le (by positivity)
    calc _ ≤ Real.exp (4*L*r)*Real.exp (2*l)*(2*Real.exp (-H)) := by gcongr
      _ = 2*(Real.exp (4*L*r)*Real.exp (2*l)*Real.exp (-H)) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, hH]; congr 2; ring
  · -- one path and one curve
    have hg1 : g ∉ E₁ := fun h => hg (.inr h)
    have hwild : ((wildB d b I M g).card : ℝ) ≤ l*τ :=
      (wildB_card d b I M g).trans (not_lt.1 hg1)
    have hrest := rest_le (δ := δ) hX hd hb hτ1 hB0.le hwild u
    set f := listOf d δ b I M g u with hf
    have hfc := list_card hd hb hδ hδ1' hΛ hA hI hI1 hu hT
    have hff : f ∈ fam I M Z N :=
      listOf_mem hd hb hδ hδ1' hI1 (Nat.le_floor hfc) (Nat.lt_floor_add_one _)
    have hg2 : g ∉ failS d δ θ c H b I M X f := fun h => hg (.inl (mem_biUnion hff h))
    simp only [failS, mem_ofPred_eq, not_lt] at hg2
    have h1 := hg2
    rw [covB_listOf] at h1
    have h2 : ∑ k ∈ actB d δ b I M g u, ∫ g', X g' (hgt d δ b f k g) ∂gaussLaw ≤ q := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
        (mean_sum hX hd hb hδ hδ1 hB0.le hA0.le hu fun u hu => by
          simpa only [pow_zero, one_mul] using hT u hu 0 (Nat.zero_le I))
      rw [hgt_listOf hk]
    have h3 : |∑ k ∈ actB d δ b I M g u, trm d δ b I X g u k| ≤ 2*R := by
      have e : ∑ k ∈ actB d δ b I M g u, trm d δ b I X g u k =
          ∑ k ∈ actB d δ b I M g u, (X (shft (k*b) g) (hgt d δ b f k g) -
            ∫ g', X g' (hgt d δ b f k g) ∂gaussLaw) :=
        Finset.sum_congr rfl fun k hk => by rw [hgt_listOf hk]; rfl
      rw [e]
      refine h1.trans ?_
      rw [hθ2]
      have : θ*c*(∑ k ∈ actB d δ b I M g u, ∫ g', X g' (hgt d δ b f k g) ∂gaussLaw) ≤ θ*c*q := by
        gcongr
      linarith
    change |∑ k ∈ leafB d δ b I M u, trm d δ b I X g u k| ≤ _
    rw [← Finset.sum_sdiff (Finset.filter_subset _ _ : actB d δ b I M g u ⊆ leafB d δ b I M u)]
    refine (abs_add_le _ _).trans
      ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hrest) (h3.trans hR3)).trans
        (le_of_eq ?_))
    unfold rate
    ring

end OracleCount.PriceLimit
