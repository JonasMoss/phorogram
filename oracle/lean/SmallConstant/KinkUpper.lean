module

public import PhiFinite.ConstPlain
import Mathlib.Tactic

/-! # An upper bound for the kinks

`kinkLim_le`: β ≤ 1. In the plain optimal chain a kink is at most half the length of its two bins,
since the knot could be left out. Every bin has two ends. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.SmallConstant
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (path cst stepOf modelCost_eq)

/-- The bins of a chain have the total length m. -/
theorem prev_len (c : ℕ → ℕ → ℝ) (d : ℝ) (m : ℕ) :
    ∑ k ∈ (pts c m).filter (0 < ·), d * ((k:ℝ) - prev c k) = d*m := by
  induction m using chain_ind c with
  | h0 => rw [pts_zero]; simp [Finset.filter_singleton]
  | hs m hm ih =>
    have h1 : m ∉ (pts c (prev c m)).filter (0 < ·) := fun h =>
      absurd (pts_le (Finset.mem_filter.1 h).1) (not_le.2 (prev_lt c hm))
    rw [pts_pos c hm, Finset.filter_insert, ite_eq_left hm, Finset.sum_insert h1, ih]
    ring

open scoped Classical in
theorem pair_len (c : ℕ → ℕ → ℝ) {d : ℝ} (hd : 0 ≤ d) (R : ℕ → ℕ → Prop) (m : ℕ) :
    ∑ x ∈ (pts c m ×ˢ pts c m).filter fun x => Next (pts c m) x.1 x.2 ∧ R x.1 x.2,
      d * ((x.2:ℝ) - x.1) ≤ d*m := by
  rw [← prev_len c d m]
  have inj : Set.InjOn (fun x : ℕ × ℕ => x.2) ((pts c m ×ˢ pts c m).filter fun x =>
      Next (pts c m) x.1 x.2 ∧ R x.1 x.2) := by
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy h
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, h2, -⟩ := Finset.mem_filter.1 hy
    obtain rfl : j = j' := h
    exact Prod.ext (h1.left_eq h2) rfl
  calc _ = ∑ x ∈ (pts c m ×ˢ pts c m).filter fun x => Next (pts c m) x.1 x.2 ∧ R x.1 x.2,
        d * ((x.2:ℝ) - prev c x.2) := Finset.sum_congr rfl fun x hx => by
          rw [← next_prev (Finset.mem_filter.1 hx).2.1]
    _ = _ := (Finset.sum_image (f := fun k : ℕ => d * ((k:ℝ) - prev c k)) inj).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k hk _ =>
        mul_nonneg hd (len_pos (prev_lt c (Finset.mem_filter.1 hk).2)).le
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
      have h := (Finset.mem_filter.1 hx).2.1
      exact Finset.mem_filter.2 ⟨h.2.1, (Nat.zero_le _).trans_lt h.2.2.1⟩

/-- A knot that is not worth leaving out has a small kink. a and b are the lengths of its bins. -/
theorem kink_half {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : A^2/a + a^3/12 + (B^2/b + b^3/12) ≤ (A+B)^2/(a+b) + (a+b)^3/12) :
    |B/b - A/a| ≤ 1/2*(a + b) := by
  have e : A^2/a + B^2/b - (A+B)^2/(a+b) = a*b/(a+b) * (B/b - A/a)^2 := by field_simp; ring
  have h1 : a*b/(a+b) * (B/b - A/a)^2 ≤ a*b/(a+b) * (1/2*(a+b))^2 := by
    rw [← e]
    have : a*b/(a+b) * (1/2*(a+b))^2 = a*b*(a+b)/4 := by field_simp; norm_num
    rw [this]; linarith
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left h1 (by positivity)) (by positivity)

theorem plain_kink {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) (m : ℕ) :
    kinkSum δ g (plainChain δ m g) (fun _ _ _ => True) ≤ δ*m := by
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hs : √δ^2 = δ := Real.sq_sqrt hδ.le
  refine (kinkSum_le (C := 1/2) (f := fun i j => δ * ((j:ℝ) - i)) (R := fun _ _ => True)
    (by norm_num) (fun i j h => (mul_pos hδ (len_pos h.2.2.1)).le)
    (fun _ _ _ _ => ⟨trivial, trivial⟩) fun i p j h1 h2 _ => ?_).trans ?_
  · have q1 := next_prev h1
    have q2 := next_prev h2
    have h3 := knot_opt (stepOf (cst δ (path δ g))) (m := j) (by have := h2.2.2.1; omega)
      (by rw [← q2]; have := h1.2.2.1; omega)
    rw [← q2, ← q1] at h3
    have a0 := len_pos h1.2.2.1
    have b0 := len_pos h2.2.2.1
    have s (i j : ℕ) (h : i < j) : stepOf (cst δ (path δ g)) i j =
        (√δ*(psum g j - psum g i))^2/(δ*((j:ℝ)-i)) + (δ*((j:ℝ)-i))^3/12 := by
      have := len_pos h
      rw [← modelCost_eq hδ g h, ← base_model hδ g h.le, baseCost, mul_pow √δ, hs, mul_pow δ, hs]
      field_simp; ring
    rw [s _ _ h1.2.2.1, s _ _ h2.2.2.1, s _ _ (h1.2.2.1.trans h2.2.2.1)] at h3
    have h4 := kink_half (a := δ*((p:ℝ)-i)) (b := δ*((j:ℝ)-p)) (A := √δ*(psum g p - psum g i))
      (B := √δ*(psum g j - psum g p)) (by positivity) (by positivity) (by
        refine h3.trans_eq ?_
        ring_nf)
    refine le_trans (le_of_eq ?_) h4
    rw [← abs_of_pos hr, ← abs_div, abs_of_pos hr]
    congr 1
    have e (x n : ℝ) (hn : 0 < n) : x/n/√δ = √δ*x/(δ*n) := by
      have : √δ*x/(δ*n) = √δ*x/(√δ^2*n) := by rw [hs]
      rw [this]; field_simp
    rw [MeshExcess.slope, MeshExcess.slope, sub_div, e _ _ b0, e _ _ a0]
  · have h4 := pair_len (stepOf (cst δ (path δ g))) hδ.le (fun _ _ => True) m
    refine le_trans (mul_le_mul_of_nonneg_left h4 (by norm_num)) ?_
    linarith

/-- **The upper bound for β.** -/
theorem kinkLim_le : kinkLim ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, δ₀, hx, hδ₀, H⟩ := plain_kinks_ge ε hε
  obtain ⟨L, H⟩ := H δ₀ hδ₀ le_rfl
  obtain ⟨k, hk⟩ := exists_nat_gt (L/δ₀)
  rw [div_lt_iff₀ hδ₀] at hk
  have h2 : ((2*(k+1) : ℕ) : ℝ) = 2*(k+1) := by push_cast; ring
  have hl : 0 < δ₀ * ((2*(k+1) : ℕ) : ℝ) := by positivity
  have h1 := H (2*(k+1)) _ (even_two_mul _) (by
    rw [h2]; have : 0 < (k+2)*δ₀ := by positivity
    linarith) (plainChain_near hδ₀ hx.le _)
  have h3 := h1.trans (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (plain_kink hδ₀ g _))
  rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_le_ofReal_iff hl.le] at h3
  have h4 : kinkLim - ε ≤ 1 := le_of_mul_le_mul_right (h3.trans_eq (one_mul _).symm) hl
  linarith

end OracleCount.SmallConstant
