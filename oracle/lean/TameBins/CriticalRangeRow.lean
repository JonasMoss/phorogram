module

public import TameBins.CriticalRangeLight
import Mathlib.Tactic

/-!
# The row of cells on a critical arm

The row starts at `a` and ends at the first cell with `n ψ < Λ`, at the place `rowEnd`. This place
tends to infinity, and it is small against the weight of the row (`Crit.small`). Beyond it there are
at most `4 Λ rowEnd` observations in mean (`tail_stop`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

namespace CritRange
open CritShape

variable {f ψ g : ℝ → ℝ} {e : End} {a b Λ M : ℝ} {n j : ℕ}

/-- What is used of an arm with limit 3/2. Here `g` is the rate in the coordinate `u`. -/
structure Crit (ψ g : ℝ → ℝ) (a : ℝ) : Prop where
  one_le : 1 ≤ a
  pos : ∀ u ∈ Ici a, 0 < ψ u
  anti : AntitoneOn (fun u => u ^ (5 / 4 : ℝ) * ψ u) (Ici a)
  late : ∀ r : ℝ, r < 3 / 2 → ∃ b, AntitoneOn (fun u => u ^ r * ψ u) (Ici b)
  cont : ContinuousOn g (Ici a)
  lower : ∀ u ∈ Ici a, ψ u ^ (2 / 3 : ℝ) / 2 ≤ g u

theorem Crit.antitone (h : Crit ψ g a) : AntitoneOn ψ (Ici a) :=
  antitone_of_rpow (by norm_num) (one_pos.trans_le h.one_le) (fun u hu => (h.pos u hu).le) h.anti

theorem Crit.zero (h : Crit ψ g a) : Tendsto ψ atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => a ^ (5 / 4 : ℝ) * ψ a * u ^ (-(5 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 4 by norm_num)).const_mul
      (a ^ (5 / 4 : ℝ) * ψ a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with u hu using (h.pos u hu).le
  · filter_upwards [eventually_ge_atTop a] with u hu
    have hu0 : 0 < u := one_pos.trans_le (h.one_le.trans hu)
    have h2 : u ^ (5 / 4 : ℝ) * ψ u ≤ a ^ (5 / 4 : ℝ) * ψ a := h.anti self_mem_Ici hu hu
    rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    linarith

theorem Crit.nonneg (h : Crit ψ g a) {u : ℝ} (hu : u ∈ Ici a) : 0 ≤ g u :=
  le_trans (div_nonneg (Real.rpow_nonneg (h.pos u hu).le _) two_pos.le) (h.lower u hu)

theorem Crit.integrable (h : Crit ψ g a) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable g volume x y := by
  refine (h.cont.mono fun u hu => ?_).intervalIntegrable
  rw [uIcc_of_le hxy] at hu; exact hx.trans hu.1

theorem Crit.integral_mono (h : Crit ψ g a) {x y z : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    ∫ u in x..y, g u ≤ ∫ u in a..z, g u := by
  refine intervalIntegral.integral_mono_interval hx hxy hyz ?_
    (h.integrable le_rfl (hx.trans (hxy.trans hyz)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using h.nonneg (le_of_lt hu.1)

/-! ### The row -/

/-- The number of cells: up to the first cell with `n ψ < Λ`. -/
def row (ψ : ℝ → ℝ) (Λ a : ℝ) (n : ℕ) : ℕ := sInf {j : ℕ | n * ψ (a + j * step) < Λ}

/-- The end of the row. -/
def rowEnd (ψ : ℝ → ℝ) (Λ a : ℝ) (n : ℕ) : ℝ := a + row ψ Λ a n * step

theorem le_stop (ψ : ℝ → ℝ) (Λ a : ℝ) (n : ℕ) : a ≤ rowEnd ψ Λ a n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) step_pos.le)

theorem le_of_lt_row (hj : j < row ψ Λ a n) : Λ ≤ n * ψ (a + j * step) :=
  not_lt.1 (Nat.notMem_of_lt_sInf hj)

theorem Crit.stop_lt (h : Crit ψ g a) (hΛ : 0 < Λ) (n : ℕ) : n * ψ (rowEnd ψ Λ a n) < Λ := by
  refine Nat.sInf_mem (s := {j : ℕ | n * ψ (a + j * step) < Λ}) ?_
  have h1 : Tendsto (fun j : ℕ => a + j * step) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const step_pos)
  have h2 := (h.zero.comp h1).const_mul (n : ℝ)
  rw [mul_zero] at h2
  exact (h2.eventually_lt_const hΛ).exists

theorem Crit.stop_top (h : Crit ψ g a) (hΛ : 0 < Λ) : Tendsto (rowEnd ψ Λ a) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hB := h.pos (max a b) (le_max_left a b)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ψ (max a b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hB
  filter_upwards [h1.eventually_ge_atTop Λ] with n hn
  by_contra! hlt
  have h2 := h.antitone (le_stop ψ Λ a n) (le_max_left a b) (hlt.le.trans (le_max_right a b))
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
  linarith [h.stop_lt hΛ n]

/-- Few observations beyond the row. -/
theorem tail_stop (hf : Density f) (h : Crit (e.psi f) g a) (hΛ : 0 < Λ) (n : ℕ) :
    n * ∫ u in Ioi (rowEnd (e.psi f) Λ a n), e.psi f u ≤ 4 * Λ * rowEnd (e.psi f) Λ a n := by
  have h1 := h.stop_lt hΛ n
  have h2 := le_stop (e.psi f) Λ a n
  set U := rowEnd (e.psi f) Λ a n
  have hU : 0 < U := one_pos.trans_le (h.one_le.trans h2)
  have h3 := tail_le (e := e) (c := U ^ (5 / 4 : ℝ) * e.psi f U) hf hU
    (by norm_num : (1 : ℝ) < 5 / 4) fun u hu => by
      have hu0 : 0 < u := hU.trans hu
      rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _),
        mul_comm]
      exact h.anti h2 (h2.trans (le_of_lt hu)) (le_of_lt hu)
  have h4 : U ^ (5 / 4 : ℝ) * U ^ (1 - 5 / 4 : ℝ) = U := by
    rw [← Real.rpow_add hU]; norm_num
  have h5 : U ^ (5 / 4 : ℝ) * e.psi f U * (U ^ (1 - 5 / 4 : ℝ) / (5 / 4 - 1)) =
      4 * (e.psi f U * U) := by linear_combination 4 * e.psi f U * h4
  rw [h5] at h3
  have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

/-- **Lemma 6, part 2.** The end of the row is small against its weight. -/
theorem Crit.small (h : Crit ψ g a) (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) : ∀ᶠ n : ℕ in atTop,
    M * rowEnd ψ Λ a n ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ∫ u in a..rowEnd ψ Λ a n, g u := by
  have hs := step_pos
  have hs1 : step < 1 / 2 := by rw [step]; linarith [Real.log_two_lt_d9]
  set ζ : ℝ := 1 / (16 * (M + 1)) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζ1 : ζ * (16 * (M + 1)) = 1 := by rw [hζ]; field_simp
  obtain ⟨b, hb⟩ := h.late (3 / 2 * (1 - ζ)) (by linarith)
  set c := max a b
  have hac : a ≤ c := le_max_left _ _
  have hc0 : 0 < c := one_pos.trans_le (h.one_le.trans hac)
  have htop := h.stop_top (one_pos.trans_le hΛ)
  have hy : Tendsto (fun n => rowEnd ψ Λ a n - step) atTop atTop :=
    tendsto_atTop_add_const_right _ _ htop
  filter_upwards [hy.eventually_ge_atTop c, htop.eventually_gt_atTop a,
    ((tendsto_rpow_atTop hζ0).comp hy).eventually_ge_atTop (2 * c ^ ζ), eventually_gt_atTop 0]
    with n h1 h2 h3 hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set y := rowEnd ψ Λ a n - step with hy'
  have hy0 : 0 < y := hc0.trans_le h1
  have hay : a ≤ y := hac.trans h1
  -- the last cell of the row
  have h4 : 1 ≤ n * ψ y := by
    have h5 : row ψ Λ a n ≠ 0 := fun h0 => by simp [rowEnd, h0] at h2
    have h6 := le_of_lt_row (Nat.sub_one_lt h5)
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h5), Nat.cast_one] at h6
    have h7 : a + ((row ψ Λ a n : ℝ) - 1) * step = y := by rw [hy', rowEnd]; ring
    rw [h7] at h6
    exact hΛ.trans h6
  -- the lower bound for the rate
  have h5 : ∀ x ∈ Icc c y, y ^ (1 - ζ) / 2 * x ^ (ζ - 1) ≤ (n : ℝ) ^ (2 / 3 : ℝ) * g x := by
    intro x hx
    have hx0 : 0 < x := hc0.trans_le hx.1
    have hax : a ≤ x := hac.trans hx.1
    have h6 : y ^ (3 / 2 * (1 - ζ)) * ψ y ≤ x ^ (3 / 2 * (1 - ζ)) * ψ x :=
      hb ((le_max_right a b).trans hx.1) ((le_max_right a b).trans h1) hx.2
    have h7 : (y / x) ^ (3 / 2 * (1 - ζ)) ≤ n * ψ x := by
      rw [Real.div_rpow hy0.le hx0.le, div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)]
      have k1 := mul_le_mul_of_nonneg_left h6 hn0.le
      have k2 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hy0.le (3 / 2 * (1 - ζ)))
      linarith
    have h8 := Real.rpow_le_rpow (by positivity) h7 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity), show 3 / 2 * (1 - ζ) * (2 / 3) = 1 - ζ by ring,
      Real.mul_rpow hn0.le (h.pos x hax).le, Real.div_rpow hy0.le hx0.le] at h8
    have h9 := mul_le_mul_of_nonneg_left (h.lower x hax)
      (Real.rpow_nonneg hn0.le (2 / 3 : ℝ))
    rw [show ζ - 1 = -(1 - ζ) by ring, Real.rpow_neg hx0.le]
    calc _ = y ^ (1 - ζ) / x ^ (1 - ζ) / 2 := by ring
      _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ψ x ^ (2 / 3 : ℝ) / 2 := by gcongr
      _ ≤ _ := by linarith
  -- its integral
  have h6 : y / (4 * ζ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ∫ u in c..y, g u := by
    have k1 := intervalIntegral.integral_mono_on h1
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ζ - 1)).const_mul _)
      ((h.integrable hac h1).const_mul _) h5
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (.inl (by linarith)), sub_add_cancel] at k1
    refine le_trans ?_ k1
    have k2 : y ^ (1 - ζ) * y ^ ζ = y := by rw [← Real.rpow_add hy0]; simp
    have k3 : y ^ ζ / 2 ≤ y ^ ζ - c ^ ζ := by
      have : 2 * c ^ ζ ≤ y ^ ζ := h3
      linarith
    calc y / (4 * ζ) = y ^ (1 - ζ) / 2 * (y ^ ζ / 2 / ζ) := by
          nth_rewrite 1 [← k2]; field_simp; norm_num
      _ ≤ _ := by
          have := Real.rpow_nonneg hy0.le (1 - ζ)
          gcongr
  have h7 := mul_le_mul_of_nonneg_left (h.integral_mono hac h1 (sub_le_self _ hs.le))
    (Real.rpow_nonneg hn0.le (2 / 3 : ℝ))
  refine le_trans ?_ (h6.trans h7)
  have h8 : rowEnd ψ Λ a n ≤ 2 * y := by
    have := h.one_le
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hM (by positivity : 0 ≤ 4 * ζ))
  nlinarith [mul_pos hζ0 hy0]

/-- **Lemma 6, part 1.** At a heavy end the weight divided by `n^(2/3)` tends to infinity. -/
theorem Crit.heavy (h : Crit ψ g a) (hΛ : 0 < Λ) (hg : ¬IntegrableOn g (Ioi a)) :
    Tendsto (fun n => ∫ u in a..rowEnd ψ Λ a n, g u) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨x, hx, h1⟩ : ∃ x, a ≤ x ∧ B < ∫ u in a..x, g u := by
    by_contra! hn
    refine hg (integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := fun x => x) B a
      (fun x => ?_) tendsto_id ?_)
    · rcases le_total a x with h2 | h2
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).1 (h.integrable le_rfl h2)
      · simp [Ioc_eq_empty (not_lt.2 h2)]
    · filter_upwards [eventually_ge_atTop a] with x hx
      refine (le_of_eq (intervalIntegral.integral_congr fun u hu => ?_)).trans (hn x hx)
      rw [uIcc_of_le hx] at hu
      exact Real.norm_of_nonneg (h.nonneg hu.1)
  filter_upwards [(h.stop_top hΛ).eventually_ge_atTop x] with n hn
  exact h1.le.trans (h.integral_mono le_rfl hx hn)

/-- An arm with limit 3/2 has these properties. -/
theorem exists_crit (hf : Shape f) (h : Live f e) (hL : HasLim f e ((3 / 2 : ℝ) : EReal)) :
    ∀ᶠ a in atTop, Crit (e.psi f) (e.psi (TameBins.rate f)) a := by
  obtain ⟨-, a, ha, hn, hs⟩ := id h
  have lo : ∀ r : ℝ, r < 3 / 2 → ((r : ℝ) : EReal) < ((3 / 2 : ℝ) : EReal) := fun r hr =>
    EReal.coe_lt_coe_iff.2 hr
  obtain ⟨b, h2⟩ := eventually_atTop.1
    (cell_near hf.density.integrable h hL (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [rpow_antitone hn hs hL (lo (5 / 4) (by norm_num)), eventually_gt_atTop a,
    eventually_ge_atTop b] with c h3 h4 h5
  refine ⟨ha.trans h4.le, fun u hu => psi_pos hn (h4.trans_le hu), h3,
    fun r hr => (rpow_antitone hn hs hL (lo r hr)).exists,
    (continuousOn_psi (continuousOn_rate hn)).mono fun u hu => h4.trans_le hu, fun u hu => ?_⟩
  have hau : a < u := h4.trans_le hu
  rw [psi_rate hn hau, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (psi_pos hn hau).le _)
  have h6 := (abs_le.1 (h2 u (h5.trans hu) u ⟨le_rfl, by linarith [step_pos]⟩).2.2).1
  calc (2 : ℝ)⁻¹ ≤ (2⁻¹ : ℝ) ^ (1 / 3 : ℝ) :=
        Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)

end CritRange
end TameBins.Profile.Tails
