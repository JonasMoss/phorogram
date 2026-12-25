module

public import TameBins.TotalLow
import Mathlib.Tactic

/-!
# Which places matter for the formula at index 3/2

`top f n` is `n^(2/3) (f |f'|)^(1/3)` where `n d f ≥ 1`, and `low f n Λ` is `n f θ^(1/3)` where
`n d f < Λ`. The integral of `top` has a larger order than `n^(2/3)` and than the integral of `low`,
and it is, in first order, the weight of the rows of cells of `CriticalRangeRow` (`critical_size`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open TameBins.Profile.Tails.CritShape TameBins.Profile.Tails.CritRange
open TameBins.Exhaust (Nice)

variable {f F : ℝ → ℝ} {e : End} {n : ℕ} {a u x Λ : ℝ} {G : Finset End}

/-- The integrand of the number of bins where there are at least about one observation per bin. -/
def top (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if 1 ≤ level f n x then (n : ℝ) ^ (2 / 3 : ℝ) * rate f x else 0

/-- `n f θ^(1/3)` where `n d f` is less than `Λ`. -/
def low (f : ℝ → ℝ) (n : ℕ) (Λ : ℝ) (x : ℝ) : ℝ :=
  if level f n x < Λ then n * (f x * order f (gap f) x ^ (1 / 3 : ℝ)) else 0

theorem base_nonneg (hf : Density f) (n : ℕ) (x : ℝ) :
    0 ≤ n * (f x * order f (gap f) x ^ (1 / 3 : ℝ)) :=
  mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (hf.nonneg x) (Real.rpow_nonneg (order_nonneg hf x) _))

theorem top_nonneg (hf : Density f) (n : ℕ) (x : ℝ) : 0 ≤ top f n x := by
  rw [top]; split_ifs
  exacts [mul_nonneg (by positivity) (rate_nonneg hf x), le_rfl]

theorem top_le (hf : Density f) (n : ℕ) (x : ℝ) : top f n x ≤ (n : ℝ) ^ (2 / 3 : ℝ) * rate f x := by
  rw [top]; split_ifs
  exacts [le_rfl, mul_nonneg (by positivity) (rate_nonneg hf x)]

theorem top_le_base (hf : Density f) (n : ℕ) (x : ℝ) :
    top f n x ≤ n * (f x * order f (gap f) x ^ (1 / 3 : ℝ)) := by
  rw [top]; split_ifs with h
  · rw [base_eq hf]
    exact le_mul_of_one_le_right (mul_nonneg (by positivity) (rate_nonneg hf x))
      (Real.one_le_rpow h (by norm_num))
  · exact base_nonneg hf n x

theorem low_nonneg (hf : Density f) (n : ℕ) (Λ x : ℝ) : 0 ≤ low f n Λ x := by
  rw [low]; split_ifs
  exacts [base_nonneg hf n x, le_rfl]

theorem low_le (hf : Density f) (n : ℕ) (hΛ : 0 ≤ Λ) (x : ℝ) :
    low f n Λ x ≤ Λ ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * rate f x) := by
  have h0 := mul_nonneg (show 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) by positivity) (rate_nonneg hf x)
  rw [low]; split_ifs with h
  · rw [base_eq hf, mul_comm (Λ ^ _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (level_nonneg hf n x) h.le (by norm_num)) h0
  · positivity

theorem measurable_base (hf : Density f) (n : ℕ) :
    Measurable fun x => n * (f x * order f (gap f) x ^ (1 / 3 : ℝ)) := by
  simp only [base_eq hf]
  exact ((measurable_rate hf).const_mul _).mul ((measurable_level hf n).pow_const _)

theorem measurable_top (hf : Density f) (n : ℕ) : Measurable (top f n) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_level hf n))
    ((measurable_rate hf).const_mul _) measurable_const

theorem measurable_low (hf : Density f) (n : ℕ) (Λ : ℝ) : Measurable (low f n Λ) :=
  Measurable.ite (measurableSet_lt (measurable_level hf n) measurable_const)
    (measurable_base hf n) measurable_const

theorem measurable_psi (hF : Measurable F) (e : End) : Measurable (e.psi F) := by
  have h1 : Measurable fun u => Real.exp (e.ρ * u) := by fun_prop
  exact h1.mul (hF.comp e.continuous_pt.measurable)

/-- The integral over the line, from the arms and the rest. -/
theorem arms_integral (hd : ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a))
    (hQ : IntegrableOn F (⋃ e ∈ G, e.arm a)ᶜ) (h : ∀ e ∈ G, IntegrableOn (e.psi F) (Ioi a)) :
    Integrable F ∧ ∫ x, F x = ∑ e ∈ G, (∫ u in Ioi a, e.psi F u) +
      ∫ x in (⋃ e ∈ G, e.arm a)ᶜ, F x := by
  have hm : MeasurableSet (⋃ e ∈ G, e.arm a) := Finset.measurableSet_biUnion _ fun e _ =>
    (e.isOpen_arm a).measurableSet
  have h3 : ∀ e ∈ G, IntegrableOn F (e.arm a) := fun e he =>
    (e.integrableOn_slice measurableSet_Ioi).2 (h e he)
  have h4 : Integrable F := by
    rw [← integrableOn_univ, ← union_compl_self (⋃ e ∈ G, e.arm a)]
    exact (integrableOn_finset_iUnion.2 h3).union hQ
  refine ⟨h4, ?_⟩
  rw [← integral_add_compl hm h4, integral_biUnion_finset G
    (fun e _ => (e.isOpen_arm a).measurableSet) (fun e he e' he' hne => hd e he e' he' hne) h3]
  congr 1
  exact Finset.sum_congr rfl fun e _ => e.setIntegral_slice measurableSet_Ioi _

/-! ### On an arm -/

/-- What is used of an arm at index 3/2. -/
structure Crit' (f : ℝ → ℝ) (e : End) (a : ℝ) : Prop where
  crit : Crit (e.psi f) (e.psi (rate f)) a
  bend : ∀ u ∈ Ici a, 1 / 2 ≤ bend f e u
  theta : ∀ u ∈ Ici a, theta f e u ^ (1 / 3 : ℝ) ≤ 2
  upper : ∀ u ∈ Ici a, e.psi (rate f) u ≤ 2 * e.psi f u ^ (2 / 3 : ℝ)

theorem exists_crit' (hf : Shape f) (h : Leads f (3 / 2) e) : ∀ᶠ a in atTop, Crit' f e a := by
  obtain ⟨h, hL⟩ := h
  have h1 := (bend_lim hf h.1).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  have h2 := (theta_lim hf h hL).eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
  have h3 := cell_near hf.density.integrable h hL one_pos
  obtain ⟨-, a₀, -, hn, -⟩ := id h
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (eventually_gt_atTop a₀))))
  have two : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → y ^ (1 / 3 : ℝ) ≤ 2 := fun y h0 hy =>
    (Real.rpow_le_rpow h0 hy (by norm_num)).trans
      (Real.rpow_le_self_of_one_le one_le_two (by norm_num))
  filter_upwards [exists_crit hf h hL, eventually_ge_atTop b] with a h4 h5
  refine ⟨h4, fun u hu => (hb u (h5.trans hu)).1.le, fun u hu => two _
    (order_nonneg hf.density _) (hb u (h5.trans hu)).2.1.le, fun u hu => ?_⟩
  obtain ⟨-, -, h6, h7⟩ := hb u (h5.trans hu)
  have h8 := (h6 u ⟨le_rfl, by linarith [step_pos]⟩).2.2
  rw [psi_rate hn h7, mul_comm 2]
  refine mul_le_mul_of_nonneg_left (two _ ?_ (by linarith [(abs_le.1 h8).2]))
    (Real.rpow_nonneg (psi_nonneg hf.density e u) _)
  exact div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf.density.nonneg _)

theorem psi_base_le (hf : Density f) (h : Crit' f e a) (hu : u ∈ Ici a) (n : ℕ) :
    e.psi (fun x => n * (f x * order f (gap f) x ^ (1 / 3 : ℝ))) u ≤ 2 * (n * e.psi f u) := by
  have h1 := mul_le_mul_of_nonneg_left (h.theta u hu)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (psi_nonneg hf e u))
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (mul_comm _ _)))
  rw [End.psi, End.psi, Total.theta]; ring

/-- Before the last cell of the row there are at least `Λ` observations per unit of `u`. -/
theorem in_row (h : Crit' f e a) (hu : a ≤ u) (hu' : u ≤ rowEnd (e.psi f) Λ a n - step) :
    Λ ≤ n * e.psi f u := by
  have h0 := step_pos
  have h1 : row (e.psi f) Λ a n ≠ 0 := fun h1 => by
    rw [rowEnd, h1, Nat.cast_zero, zero_mul, add_zero] at hu'; linarith
  have h2 := le_of_lt_row (Nat.sub_one_lt h1)
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h1), Nat.cast_one,
    show a + ((row (e.psi f) Λ a n : ℝ) - 1) * step = rowEnd (e.psi f) Λ a n - step by
      rw [rowEnd]; ring] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (h.crit.antitone hu (hu.trans hu') hu')
    (Nat.cast_nonneg n))

/-- An integral over the row, if the integrand is at most `c` in the last cell and 0 before it. -/
theorem last_cell {g : ℝ → ℝ} {S c : ℝ} (hS : 1 ≤ S) (hc : 0 ≤ c)
    (hg : IntegrableOn g (Ioc a S)) (h : ∀ u ∈ Ioc a S, u ≤ S - step → g u ≤ 0)
    (h' : ∀ u ∈ Ioc a S, g u ≤ c) : ∫ u in Ioc a S, g u ≤ c * S := by
  have h0 := step_pos
  have h1 : step ≤ 1 := by rw [step]; linarith [Real.log_two_lt_d9]
  have hi : Integrable ((Ioc (S - step) S).indicator fun _ => c) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp) (by simp))
  calc _ ≤ ∫ u in Ioc a S, (Ioc (S - step) S).indicator (fun _ => c) u := by
        refine setIntegral_mono_on hg hi.integrableOn measurableSet_Ioc fun u hu => ?_
        by_cases h2 : u ≤ S - step
        · exact (h u hu h2).trans (indicator_nonneg (fun _ _ => hc) _)
        · rw [indicator_of_mem (show u ∈ Ioc (S - step) S from ⟨not_le.1 h2, hu.2⟩)]; exact h' u hu
    _ ≤ ∫ u, (Ioc (S - step) S).indicator (fun _ => c) u :=
        setIntegral_le_integral hi (.of_forall fun u => indicator_nonneg (fun _ _ => hc) _)
    _ = step * c := by
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le
          (by linarith), smul_eq_mul]; ring
    _ ≤ c * S := by nlinarith

theorem split_row (hS : a ≤ x) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi a)) :
    ∫ u in Ioi a, g u = (∫ u in Ioc a x, g u) + ∫ u in Ioi x, g u := by
  rw [← Ioc_union_Ioi_eq_Ioi hS, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi hS))]

theorem base_beyond (hf : Density f) (h : Crit' f e a) (hΛ : 0 < Λ) (n : ℕ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi a)) (hle : ∀ u ∈ Ici a, g u ≤ 2 * (n * e.psi f u)) :
    ∫ u in Ioi (rowEnd (e.psi f) Λ a n), g u ≤ 8 * Λ * rowEnd (e.psi f) Λ a n := by
  have h1 := le_stop (e.psi f) Λ a n
  have hi := integrableOn_psi hf.integrable e (measurableSet_Ioi (a := rowEnd (e.psi f) Λ a n))
  refine (setIntegral_mono_on (hg.mono_set (Ioi_subset_Ioi h1)) ((hi.const_mul _).const_mul 2)
    measurableSet_Ioi fun u hu => hle u (h1.trans (le_of_lt hu))).trans ?_
  rw [integral_const_mul, integral_const_mul]
  linarith [tail_stop hf h.crit hΛ n]

theorem psi_integrable (hf : Density f) (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    (hle : ∀ u ∈ Ici a, e.psi F u ≤ 2 * (n * e.psi f u)) : IntegrableOn (e.psi F) (Ioi a) := by
  refine (((integrableOn_psi hf.integrable e measurableSet_Ioi).const_mul (n : ℝ)).const_mul
    2).mono' (measurable_psi hF e).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h1 : 0 ≤ e.psi F u := mul_nonneg (Real.exp_pos _).le (h0 _)
  rw [Real.norm_of_nonneg h1]
  exact hle u (le_of_lt hu)

theorem psi_mono {F' : ℝ → ℝ} (e : End) (h : ∀ x, F x ≤ F' x) (u : ℝ) : e.psi F u ≤ e.psi F' u :=
  mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le

/-- `low` on an arm. -/
theorem low_arm (hf : Density f) (h : Crit' f e a) (hΛ : 1 ≤ Λ) (n : ℕ) :
    IntegrableOn (e.psi (low f n Λ)) (Ioi a) ∧
      ∫ u in Ioi a, e.psi (low f n Λ) u ≤ 20 * Λ * rowEnd (e.psi f) (2 * Λ) a n := by
  have hle : ∀ u ∈ Ici a, e.psi (low f n Λ) u ≤ 2 * (n * e.psi f u) := fun u hu =>
    (psi_mono e (fun x => by
      rw [low]; split_ifs
      exacts [le_rfl, base_nonneg hf n x]) u).trans (psi_base_le hf h hu n)
  have hi := psi_integrable hf (measurable_low hf n Λ) (low_nonneg hf n Λ) hle
  refine ⟨hi, ?_⟩
  have h1 := le_stop (e.psi f) (2 * Λ) a n
  have hS : 1 ≤ rowEnd (e.psi f) (2 * Λ) a n := h.crit.one_le.trans h1
  rw [split_row h1 hi]
  have h2 := base_beyond hf h (Λ := 2 * Λ) (by linarith) n hi hle
  have key : ∀ u ∈ Ici a, 2 * Λ ≤ n * e.psi f u → e.psi (low f n Λ) u = 0 := fun u hu h3 => by
    rw [End.psi, low, ite_eq_right, mul_zero]
    rw [not_lt, level_pt]
    have h4 := mul_le_mul_of_nonneg_right (h.bend u hu) (show 0 ≤ n * e.psi f u by linarith)
    linarith
  have h3 := last_cell hS (show 0 ≤ 4 * Λ by linarith) (hi.mono_set Ioc_subset_Ioi_self)
    (fun u hu h4 => (key u hu.1.le (in_row h hu.1.le h4)).le) fun u hu => by
      rcases le_or_gt (2 * Λ) (n * e.psi f u) with h4 | h4
      · rw [key u hu.1.le h4]; linarith
      · exact (hle u hu.1.le).trans (by linarith)
  linarith

/-- `top` on an arm, compared with the row. -/
theorem top_arm (hf : Density f) (h : Crit' f e a) (hΛ : 2 ≤ Λ) (n : ℕ) :
    IntegrableOn (e.psi (top f n)) (Ioi a) ∧
      ∫ u in Ioi a, e.psi (top f n) u ≤ (n : ℝ) ^ (2 / 3 : ℝ) *
        (∫ u in a..rowEnd (e.psi f) Λ a n, e.psi (rate f) u) + 8 * Λ * rowEnd (e.psi f) Λ a n ∧
      (n : ℝ) ^ (2 / 3 : ℝ) * (∫ u in a..rowEnd (e.psi f) Λ a n, e.psi (rate f) u) ≤
        (∫ u in Ioi a, e.psi (top f n) u) + 4 * rowEnd (e.psi f) Λ a n := by
  have hle : ∀ u ∈ Ici a, e.psi (top f n) u ≤ 2 * (n * e.psi f u) := fun u hu =>
    (psi_mono e (top_le_base hf n) u).trans (psi_base_le hf h hu n)
  have hi := psi_integrable hf (measurable_top hf n) (top_nonneg hf n) hle
  have h1 := le_stop (e.psi f) Λ a n
  have hS : 1 ≤ rowEnd (e.psi f) Λ a n := h.crit.one_le.trans h1
  have h2 := base_beyond hf h (Λ := Λ) (by linarith) n hi hle
  set S := rowEnd (e.psi f) Λ a n with hSdef
  have hr : IntegrableOn (fun u => (n : ℝ) ^ (2 / 3 : ℝ) * e.psi (rate f) u) (Ioc a S) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 (h.crit.integrable le_rfl h1)).const_mul _
  have hi' := hi.mono_set (show Ioc a S ⊆ Ioi a from Ioc_subset_Ioi_self)
  have e1 : ∀ u, e.psi (fun x => (n : ℝ) ^ (2 / 3 : ℝ) * rate f x) u =
      (n : ℝ) ^ (2 / 3 : ℝ) * e.psi (rate f) u := fun u => by simp only [End.psi]; ring
  rw [split_row h1 hi, intervalIntegral.integral_of_le h1, ← integral_const_mul]
  refine ⟨hi, add_le_add (setIntegral_mono_on hi' hr measurableSet_Ioc fun u _ => ?_) h2, ?_⟩
  · rw [← e1]; exact psi_mono e (top_le hf n) u
  have h3 : 0 ≤ ∫ u in Ioi S, e.psi (top f n) u :=
    integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (top_nonneg hf n _)
  have key : ∀ u ∈ Ici a, 2 ≤ n * e.psi f u →
      (n : ℝ) ^ (2 / 3 : ℝ) * e.psi (rate f) u - e.psi (top f n) u = 0 := fun u hu h3 => by
    rw [← e1, End.psi, End.psi, top, ite_eq_left, sub_self]
    rw [level_pt]
    have h4 := mul_le_mul_of_nonneg_right (h.bend u hu) (show 0 ≤ n * e.psi f u by linarith)
    linarith
  have h4 := last_cell hS (show (0 : ℝ) ≤ 4 by norm_num) (hr.sub hi')
    (fun u hu h4 => (key u hu.1.le (hΛ.trans (in_row h hu.1.le h4))).le) fun u hu => by
      simp only [Pi.sub_apply]
      rcases le_or_gt 2 (n * e.psi f u) with h4 | h4
      · rw [key u hu.1.le h4]; norm_num
      · have h5 : 0 ≤ e.psi (top f n) u := mul_nonneg (Real.exp_pos _).le (top_nonneg hf n _)
        have h6 := psi_nonneg hf e u
        have h7 : (n * e.psi f u) ^ (2 / 3 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow (by positivity) h4.le (by norm_num)).trans
            (Real.rpow_le_self_of_one_le one_le_two (by norm_num))
        have h8 := mul_le_mul_of_nonneg_left (h.upper u hu.1.le)
          (show 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) by positivity)
        rw [Real.mul_rpow (Nat.cast_nonneg n) h6] at h7
        linarith
  rw [integral_sub' hr hi'] at h4
  linarith

/-! ### The whole line -/

/-- The weight of the rows on the arms. -/
def rows (f : ℝ → ℝ) (G : Finset End) (Λ a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2 / 3 : ℝ) * ∑ e ∈ G, ∫ u in a..rowEnd (e.psi f) Λ a n, e.psi (rate f) u

/-- What is used of the arms with limit 3/2. -/
structure Arms (f : ℝ → ℝ) (G : Finset End) (a : ℝ) : Prop where
  crit : ∀ e ∈ G, Crit' f e a
  dis : ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a)
  rest : IntegrableOn (rate f) (⋃ e ∈ G, e.arm a)ᶜ
  heavy : ∃ e ∈ G, ¬IntegrableOn (e.psi (rate f)) (Ioi a)

theorem exists_arms (hf : Shape f) (hl : LogShape f) (hidx : index f = 3 / 2)
    (hr : ¬Integrable (rate f)) : ∃ G : Finset End, (∀ e, e ∈ G ↔ Leads f (3 / 2) e) ∧
      ∀ᶠ a in atTop, Arms f G a := by
  obtain ⟨G, hG, hsplit⟩ := exists_split hf hl
  have hG' : ∀ e, e ∈ G ↔ Leads f (3 / 2) e := fun e => by
    rw [hG]
    refine ⟨fun ⟨h, p, _, h2, hL⟩ => ⟨h, ?_⟩, fun h => ⟨h.1, _, by norm_num, le_rfl, h.2⟩⟩
    have h3 := EReal.coe_le_coe_iff.1 (three_halves_le hf hidx h hL)
    rwa [show p = 3 / 2 by linarith] at hL
  obtain ⟨e₀, he₀, hL₀, h0⟩ := exists_heavy hf hl hidx hr
  refine ⟨G, hG', ?_⟩
  filter_upwards [hsplit, (Finset.eventually_all G).2 fun e he => exists_crit' hf ((hG' e).1 he)]
    with a h1 h2
  exact ⟨h2, h1.2.1, h1.2.2, e₀, (hG' e₀).2 ⟨he₀, hL₀⟩, fun h =>
    h0 a ((e₀.integrableOn_slice measurableSet_Ioi).2 h)⟩

theorem Arms.top_bounds (h : Arms f G a) (hf : Density f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    Integrable (top f n) ∧ ∀ Λ : ℝ, 2 ≤ Λ → |(∫ x, top f n x) - rows f G Λ a n| ≤
      C * (n : ℝ) ^ (2 / 3 : ℝ) + ∑ e ∈ G, 8 * Λ * rowEnd (e.psi f) Λ a n := by
  refine ⟨∫ x in (⋃ e ∈ G, e.arm a)ᶜ, rate f x, integral_nonneg (rate_nonneg hf), fun n => ?_⟩
  have h0 : IntegrableOn (top f n) (⋃ e ∈ G, e.arm a)ᶜ :=
    (h.rest.const_mul ((n : ℝ) ^ (2 / 3 : ℝ))).mono' (measurable_top hf n).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (top_nonneg hf n x)]; exact top_le hf n x)
  obtain ⟨h1, h2⟩ := arms_integral h.dis h0 fun e he =>
    (top_arm hf (h.crit e he) le_rfl n).1
  refine ⟨h1, fun Λ hΛ => ?_⟩
  have h3 : ∫ x in (⋃ e ∈ G, e.arm a)ᶜ, top f n x ≤
      (∫ x in (⋃ e ∈ G, e.arm a)ᶜ, rate f x) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    refine (integral_mono h0 (h.rest.const_mul _) (top_le hf n)).trans (le_of_eq ?_)
    rw [integral_const_mul, mul_comm]
  have h4 : 0 ≤ ∫ x in (⋃ e ∈ G, e.arm a)ᶜ, top f n x := integral_nonneg (top_nonneg hf n)
  have h5 := Finset.sum_le_sum fun e he => (top_arm hf (h.crit e he) hΛ n).2.1
  have h6 := Finset.sum_le_sum fun e he => (top_arm hf (h.crit e he) hΛ n).2.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h5 h6
  have h7 : ∑ e ∈ G, 4 * rowEnd (e.psi f) Λ a n ≤ ∑ e ∈ G, 8 * Λ * rowEnd (e.psi f) Λ a n := by
    refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (by linarith) ?_
    linarith [(h.crit e he).crit.one_le, le_stop (e.psi f) Λ a n]
  rw [h2, rows, abs_le]
  constructor <;> linarith

theorem Arms.low_bound (h : Arms f G a) (hf : Density f) (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    Integrable (low f n Λ) ∧ ∫ x, low f n Λ x ≤
      C * (n : ℝ) ^ (2 / 3 : ℝ) + ∑ e ∈ G, 20 * Λ * rowEnd (e.psi f) (2 * Λ) a n := by
  have hΛ0 : 0 ≤ Λ := by linarith
  refine ⟨Λ ^ (1 / 3 : ℝ) * ∫ x in (⋃ e ∈ G, e.arm a)ᶜ, rate f x,
    mul_nonneg (by positivity) (integral_nonneg (rate_nonneg hf)), fun n => ?_⟩
  have h0 : IntegrableOn (low f n Λ) (⋃ e ∈ G, e.arm a)ᶜ :=
    ((h.rest.const_mul ((n : ℝ) ^ (2 / 3 : ℝ))).const_mul (Λ ^ (1 / 3 : ℝ))).mono'
      (measurable_low hf n Λ).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (low_nonneg hf n Λ x)]; exact low_le hf n hΛ0 x)
  obtain ⟨h1, h2⟩ := arms_integral h.dis h0 fun e he => (low_arm hf (h.crit e he) hΛ n).1
  refine ⟨h1, ?_⟩
  rw [h2, add_comm]
  refine add_le_add ((integral_mono h0 ((h.rest.const_mul _).const_mul _)
    (low_le hf n hΛ0)).trans (le_of_eq ?_))
    (Finset.sum_le_sum fun e he => (low_arm hf (h.crit e he) hΛ n).2)
  rw [integral_const_mul, integral_const_mul]; ring

/-- The rows have a larger order than `n^(2/3)` and than their ends. -/
theorem Arms.rows_large (h : Arms f G a) (hΛ : 2 ≤ Λ) (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, M * (n : ℝ) ^ (2 / 3 : ℝ) ≤ rows f G Λ a n ∧
      ∀ e ∈ G, M * rowEnd (e.psi f) Λ a n ≤ rows f G Λ a n := by
  obtain ⟨e₀, he₀, h0⟩ := h.heavy
  have hpos : ∀ n : ℕ, ∀ e ∈ G, 0 ≤ ∫ u in a..rowEnd (e.psi f) Λ a n, e.psi (rate f) u :=
    fun n e he => intervalIntegral.integral_nonneg (le_stop (e.psi f) Λ a n)
      fun u hu => (h.crit e he).crit.nonneg hu.1
  filter_upwards [((h.crit e₀ he₀).crit.heavy (by linarith : 0 < Λ) h0).eventually_ge_atTop M,
    (Finset.eventually_all G).2 fun e he => (h.crit e he).crit.small (by linarith : 1 ≤ Λ) hM]
    with n h1 h2
  have h3 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have h4 := fun (e : End) (he : e ∈ G) => mul_le_mul_of_nonneg_left (Finset.single_le_sum (hpos n) he) h3
  refine ⟨?_, fun e he => (h2 e he).trans (h4 e he)⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h1 h3).trans (h4 e₀ he₀)

/-- **The scale at index 3/2.** -/
theorem Arms.size (h : Arms f G a) (hf : Density f) (hΛ : 2 ≤ Λ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 0 < ∫ x, top f n x ∧ (n : ℝ) ^ (2 / 3 : ℝ) ≤ c * ∫ x, top f n x ∧
      (∀ e ∈ G, rowEnd (e.psi f) Λ a n ≤ c * ∫ x, top f n x) ∧
      |(∫ x, top f n x) - rows f G Λ a n| ≤ c * ∫ x, top f n x := by
  obtain ⟨C, hC, h1⟩ := h.top_bounds hf
  set K := C + G.card * (8 * Λ) with hK
  have hK0 : 0 ≤ K := by positivity
  set M := (2 / c + 2) * (K + 1) with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [h.rows_large hΛ M hM0.le, eventually_gt_atTop 0] with n h2 hn
  have hn1 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  have h3 := (h1 n).2 Λ hΛ
  set T := ∫ x, top f n x
  set W := rows f G Λ a n
  have hW : 0 < W := (mul_pos hM0 hn1).trans_le h2.1
  have h4 : ∑ e ∈ G, 8 * Λ * rowEnd (e.psi f) Λ a n ≤ ∑ e ∈ G, 8 * Λ * (W / M) :=
    Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hM0).2 (by linarith [h2.2 e he])) (by linarith)
  have h5 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ W / M := (le_div_iff₀ hM0).2 (by linarith [h2.1])
  have hWM : 0 < W / M := by positivity
  have h6 : (K + 1) * (W / M) = W / (2 / c + 2) := by rw [hM]; field_simp
  have h7 : |T - W| ≤ W / (2 / c + 2) := by
    rw [← h6]
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have h8 := mul_le_mul_of_nonneg_left h5 hC
    refine h3.trans ((add_le_add h8 h4).trans ?_)
    rw [hK]; linarith
  have h8 : W / (2 / c + 2) ≤ W / 2 := div_le_div_of_nonneg_left hW.le two_pos
    (by linarith [show 0 < 2 / c by positivity])
  have h9 : W / 2 ≤ T := by linarith [(abs_le.1 h7).1]
  have h10 : W / (2 / c + 2) ≤ c * T := by
    have : W / (2 / c + 2) ≤ W / (2 / c) := div_le_div_of_nonneg_left hW.le (by positivity)
      (by linarith)
    refine this.trans ?_
    rw [div_div_eq_mul_div]
    linarith [mul_le_mul_of_nonneg_left h9 hc.le]
  have h11 : W / M ≤ c * T := by
    refine le_trans ?_ h10
    rw [← h6]
    exact le_mul_of_one_le_left hWM.le (by linarith)
  refine ⟨by linarith, h5.trans h11, fun e he => ?_, h7.trans h10⟩
  exact ((le_div_iff₀ hM0).2 (by linarith [h2.2 e he])).trans h11

/-- **The low places have few bins.** -/
theorem Arms.low_small (h : Arms f G a) (hf : Density f) (hΛ : 1 ≤ Λ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∫ x, low f n Λ x ≤ c * ∫ x, top f n x := by
  obtain ⟨C, hC, h1⟩ := h.low_bound hf hΛ
  set K := C + G.card * (20 * Λ) + 1 with hK
  have hK0 : 0 < K := by positivity
  filter_upwards [h.size hf (Λ := 2 * Λ) (by linarith) (div_pos hc hK0)] with n hn
  obtain ⟨h2, h3, h4, -⟩ := hn
  have h5 : ∑ e ∈ G, 20 * Λ * rowEnd (e.psi f) (2 * Λ) a n ≤
      ∑ e ∈ G, 20 * Λ * (c / K * ∫ x, top f n x) :=
    Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (h4 e he) (by linarith)
  rw [Finset.sum_const, nsmul_eq_mul] at h5
  refine (h1 n).2.trans ((add_le_add (mul_le_mul_of_nonneg_left h3 hC) h5).trans ?_)
  have h6 : 0 < c / K * ∫ x, top f n x := by positivity
  calc _ = (C + G.card * (20 * Λ)) * (c / K * ∫ x, top f n x) := by ring
    _ ≤ K * (c / K * ∫ x, top f n x) := mul_le_mul_of_nonneg_right (by linarith) h6.le
    _ = _ := by field_simp

end TameBins.Total
