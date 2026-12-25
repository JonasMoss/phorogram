module

public import TameBins.CriticalRangeRow
import Mathlib.Tactic

/-!
# Which range matters at index 3/2

`range_goal`: the rows of cells with at least `Λ` observations per unit of `u`, on the ends with
limit 3/2, have more than `n^(2/3)` bins, and few bins meet the complement of these rows.
-/

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

namespace CritRange
open CritShape

variable {f : ℝ → ℝ} {e : End} {D : Set ℝ}

/-- The live ends with limit 3/2, and a bound for the bins outside of their arms. -/
theorem exists_ends (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hidx : index f = 3 / 2) : ∃ G : Finset End,
      (∀ e, e ∈ G ↔ Live f e ∧ HasLim f e ((3 / 2 : ℝ) : EReal)) ∧
      ∀ᶠ a in atTop, (∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
          MeetD D f n (⋃ e ∈ G, e.arm a)ᶜ (C * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  classical
  obtain ⟨H, hH, hcov⟩ := exists_cover hf hl hD
  set G := (finite_ends hf).toFinset.filter fun e =>
    Live f e ∧ HasLim f e ((3 / 2 : ℝ) : EReal) with hGdef
  have hG : ∀ e, e ∈ G ↔ Live f e ∧ HasLim f e ((3 / 2 : ℝ) : EReal) := fun e => by
    rw [hGdef, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => (finite_ends hf).mem_toFinset.2 h.1.1
  refine ⟨G, hG, ?_⟩
  have h1 : ∀ᶠ a in atTop, ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a) :=
    (Finset.eventually_all G).2 fun e _ => (Finset.eventually_all G).2 fun e' _ => by
      by_cases h : e = e'
      · exact .of_forall fun b h' => (h' h).elim
      · exact (arms_disjoint h).mono fun b hb _ => hb
  have h2 : ∀ᶠ a in atTop, ∀ e ∈ H \ G, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, MeetD D f n (e.arm a) (C * (n : ℝ) ^ (2 / 3 : ℝ)) :=
    (Finset.eventually_all (H \ G)).2 fun e he => by
      obtain ⟨he, heG⟩ := Finset.mem_sdiff.1 he
      obtain ⟨L, hL⟩ := exists_drop_lim hl e
      refine light_few hf hl hD (hH e he) hL ((three_halves_le hf hidx (hH e he) hL).lt_of_ne
        fun h => heG ((hG e).2 ⟨hH e he, ?_⟩))
      rw [h]; exact hL
  filter_upwards [h1, h2, hcov] with a h3 h4 ⟨_, _, ⟨C, hC, _, h5⟩, _⟩
  refine ⟨h3, ?_⟩
  choose! c hc h6 using h4
  refine ⟨C + ∑ e ∈ H \ G, c e, add_nonneg hC (Finset.sum_nonneg hc), fun n => ?_⟩
  have h7 := (h5 n).union (MeetD.sum hf.density (H \ G) fun e he => h6 e he n)
  refine h7.mono (fun x hx => ?_) (by rw [add_mul, Finset.sum_mul])
  by_cases h8 : x ∈ ⋃ e ∈ H, e.arm a
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 h8
    refine .inr (mem_iUnion₂.2 ⟨e, Finset.mem_sdiff.2 ⟨he, fun heG => ?_⟩, hxe⟩)
    exact hx (mem_iUnion₂.2 ⟨e, heG, hxe⟩)
  · exact .inl h8

end CritRange

open CritShape CritRange

theorem range_goal : RangeGoal := by
  intro f D hf hl hD hidx hr
  obtain ⟨G, hG, hcov⟩ := exists_ends hf hl hD hidx
  obtain ⟨e₀, he₀, hL₀, hheavy⟩ := exists_heavy hf hl hidx hr
  have he₀G : e₀ ∈ G := (hG e₀).2 ⟨he₀, hL₀⟩
  refine ⟨G, fun e he => (hG e).1 he, fun Λ hΛ => ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hcrit : ∀ᶠ a in atTop, ∀ e ∈ G, Crit (e.psi f) (e.psi (TameBins.rate f)) a :=
    (Finset.eventually_all G).2 fun e he => exists_crit hf ((hG e).1 he).1 ((hG e).1 he).2
  obtain ⟨a₀, h0⟩ := eventually_atTop.1 (hcov.and hcrit)
  filter_upwards [eventually_ge_atTop a₀] with a ha
  refine ⟨(h0 a ha).1.1, fun a' ha' => ?_⟩
  obtain ⟨⟨-, C, hC, hrest⟩, hc⟩ := h0 a' (ha.trans ha'.le)
  -- the rows, their weights, and the bins outside
  set S : ℕ → End → ℝ := fun n e => rowEnd (e.psi f) Λ a' n
  have hint : ∀ n, ∀ e ∈ G, ∫ x in strip e a' (a' + (row (e.psi f) Λ a' n : ℝ) * step),
      TameBins.rate f x = ∫ u in a'..S n e, e.psi (TameBins.rate f) u := fun n e _ =>
    integral_strip e _ (le_stop (e.psi f) Λ a' n)
  have hpos : ∀ n, ∀ e ∈ G, 0 ≤ ∫ u in a'..S n e, e.psi (TameBins.rate f) u := fun n e he =>
    intervalIntegral.integral_nonneg (le_stop (e.psi f) Λ a' n) fun u hu => (hc e he).nonneg hu.1
  have hw : (fun n => ∑ e ∈ G, weightOf f n (strip e a' (a' + (row (e.psi f) Λ a' n : ℝ) * step))) =
      fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
        ∑ e ∈ G, ∫ u in a'..S n e, e.psi (TameBins.rate f) u := by
    funext n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← hint n e he]; rfl
  have htop : Tendsto (fun n => ∑ e ∈ G, ∫ u in a'..S n e, e.psi (TameBins.rate f) u)
      atTop atTop := by
    refine tendsto_atTop_mono (fun n => Finset.single_le_sum (hpos n) he₀G)
      ((hc e₀ he₀G).heavy hΛ0 fun h => hheavy a' ?_)
    exact (e₀.integrableOn_slice measurableSet_Ioi).2 h
  refine ⟨fun n e => row (e.psi f) Λ a' n,
    fun n => C * (n : ℝ) ^ (2 / 3 : ℝ) + ∑ e ∈ G, 4 * Λ * S n e,
    fun n e _ j hj => le_of_lt_row hj, ?_, ?_, fun n => ?_⟩
  · refine htop.congr fun n => (Finset.sum_congr rfl (hint n)).symm
  · rw [hw]
    refine IsLittleO.add ?_ (IsLittleO.fun_sum fun e he => ?_)
    · refine isLittleO_iff.2 fun c hc => ?_
      filter_upwards [htop.eventually_ge_atTop (C / c)] with n hn
      have h1 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      have h2 : 0 ≤ C / c := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg hC h1), Real.norm_of_nonneg
        (mul_nonneg h1 (h2.trans hn))]
      rw [div_le_iff₀ hc] at hn
      nlinarith [mul_le_mul_of_nonneg_right hn h1]
    · refine isLittleO_iff.2 fun c hc' => ?_
      filter_upwards [(hc e he).small hΛ (by positivity : 0 ≤ 4 * Λ / c)] with n hn
      have h1 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      have h2 : 0 ≤ S n e := (zero_le_one.trans (hc e he).one_le).trans (le_stop _ _ _ _)
      have h3 := mul_le_mul_of_nonneg_left (Finset.single_le_sum (hpos n) he) h1
      have h4 := hn.trans h3
      rw [Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (mul_nonneg h1 (Finset.sum_nonneg (hpos n)))]
      rw [div_mul_eq_mul_div, div_le_iff₀ hc'] at h4
      linarith
  · refine ((hrest n).union (MeetD.sum hf.density G fun e he =>
      (meet_tail hf.density D e n (S n e)).mono subset_rfl
        (tail_stop hf.density (hc e he) hΛ0 n))).mono (fun x hx => ?_) le_rfl
    by_cases h1 : x ∈ ⋃ e ∈ G, e.arm a'
    · obtain ⟨e, he, u, hu, rfl⟩ := mem_iUnion₂.1 h1
      refine .inr (mem_iUnion₂.2 ⟨e, he, mem_image_of_mem _ (not_lt.1 fun h2 => hx ?_)⟩)
      exact mem_iUnion₂.2 ⟨e, he, mem_image_of_mem _ ⟨le_of_lt hu, h2⟩⟩
    · exact .inl h1

end TameBins.Profile.Tails
