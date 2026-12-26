module

public import TwoNormal.TieZone
import Mathlib.Tactic

/-!
# The greatest gain near the bump

`relief` is measurable, lies between 0 and 1 (`relief_mem`), and depends only on the sample in the
zone. Scaled, this dependence is the same for all `p` (`relief_zone`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins
open OracleCount (iidLaw inside sub mem_inside)
open FreeCuts (below)

variable {n m : ℕ} {p : ℝ}

theorem measurable_below_at (t : ℝ) : Measurable fun Y : Fin m → ℝ => below Y t := by
  classical
  simp only [below, Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const measurable_const

/-! ### Bounds -/

theorem sq_int_le {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ} (h : u < v) :
    (∫ t in u..v, f t) ^ 2 ≤ (v - u) * ∫ t in u..v, f t ^ 2 := by
  have g := sub_pos.2 h
  set c := (∫ t in u..v, f t) / (v - u)
  have hc : c * (v - u) = ∫ t in u..v, f t := div_mul_cancel₀ _ g.ne'
  have i (F : ℝ → ℝ) (hF : Continuous F) : IntervalIntegrable F volume u v :=
    hF.intervalIntegrable _ _
  have h1 : 0 ≤ ∫ t in u..v, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg h.le fun t _ => sq_nonneg _
  have e : ∫ t in u..v, (f t - c) ^ 2 = (∫ t in u..v, f t ^ 2) - c ^ 2 * (v - u) := by
    have : (fun t => (f t - c) ^ 2) = fun t => (f t ^ 2 - 2 * c * f t) + c ^ 2 := by
      funext t; ring
    rw [this, intervalIntegral.integral_add (i _ (by fun_prop)) (i _ (by fun_prop)),
      intervalIntegral.integral_sub (i _ (by fun_prop)) (i _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hc, smul_eq_mul]
    ring
  rw [e] at h1
  rw [← hc]; nlinarith [mul_le_mul_of_nonneg_left h1 g.le]

theorem bumpSq_int : Integrable fun t => Bumps.bump t ^ 2 := by
  refine (Bumps.bump_smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := Icc 0 1) isCompact_Icc fun x hx => ?_)
  rw [Pi.pow_apply, Bumps.bump_zero fun h => hx (Ioo_subset_Icc_self h)]; simp

theorem bumpSq_le (u : ℝ) : ∫ t in Ioi u, Bumps.bump t ^ 2 ≤ 1 := by
  refine (setIntegral_le_integral bumpSq_int (.of_forall fun t => sq_nonneg _)).trans ?_
  have e : ∫ t, Bumps.bump t ^ 2 = ∫ t in Ioo (0 : ℝ) 1, Bumps.bump t ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [Bumps.bump_zero ht]; simp).symm
  rw [e]
  refine (setIntegral_mono_on bumpSq_int.integrableOn (g := fun _ => 1) (by simp) measurableSet_Ioo
    fun t _ => ?_).trans_eq (by simp)
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (bump_abs t)

theorem step_le (Y : Fin m → ℝ) {u v : ℚ} (h : u < v) :
    step n p Y u v ≤ ∫ t in (u : ℝ)..v, Bumps.bump t ^ 2 := by
  have h' : (u : ℝ) < v := by exact_mod_cast h
  have g := sub_pos.2 h'
  have hθ : 0 ≤ θ n := one_div_nonneg.2 (Real.log_natCast_nonneg n)
  have hM : 0 ≤ n * θ n := by positivity
  have h0 : 0 ≤ ∫ t in (u : ℝ)..v, Bumps.bump t ^ 2 :=
    intervalIntegral.integral_nonneg h'.le fun t _ => sq_nonneg _
  have hs := sq_int_le Bumps.bump_smooth.continuous h'
  unfold step
  simp only
  set y : ℝ := (below Y (1 / 2 + v * θ n / p) : ℝ) - below Y (1 / 2 + u * θ n / p) -
    n * θ n * (v - u)
  set b := ∫ t in (u : ℝ)..v, Bumps.bump t
  rcases hM.eq_or_lt with h1 | h1
  · rw [← h1]; simpa using h0
  · rw [div_le_iff₀ (by positivity)]
    have h2 := Real.mul_self_sqrt hM
    nlinarith [sq_nonneg (y - √(n * θ n) * b), mul_le_mul_of_nonneg_left hs hM]

theorem gain_le (Y : Fin m → ℝ) : ∀ l : List ℚ, l.Pairwise (· < ·) → gain n p Y l ≤ 1
  | [], _ => zero_le_one
  | u :: l, hl => by
    refine le_trans ?_ (bumpSq_le u)
    induction l generalizing u with
    | nil => exact setIntegral_nonneg measurableSet_Ioi fun t _ => sq_nonneg _
    | cons v l ih =>
      rw [List.pairwise_cons] at hl
      have h : u < v := hl.1 v (by simp)
      have h' : (u : ℝ) ≤ v := by exact_mod_cast h.le
      have e := intervalIntegral.integral_Ioi_sub_Ioi (f := fun t => Bumps.bump t ^ 2)
        bumpSq_int.integrableOn h'
      have := ih v hl.2
      have := step_le (n := n) (p := p) Y h
      rw [gain]; linarith

theorem gain_bdd (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) :
    BddAbove (range fun l : Rows n => gain n p Y l) :=
  ⟨1, by rintro _ ⟨l, rfl⟩; exact gain_le Y l l.2.1⟩

theorem gain_le_relief (Y : Fin m → ℝ) {l : List ℚ} (hl : l ∈ Rows n) :
    gain n p Y l ≤ relief n p Y := le_ciSup (gain_bdd n p Y) ⟨l, hl⟩

theorem relief_mem (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) : relief n p Y ∈ Icc (0 : ℝ) 1 := by
  have h : ([] : List ℚ) ∈ Rows n := ⟨List.Pairwise.nil, by simp⟩
  have : Nonempty (Rows n) := ⟨⟨_, h⟩⟩
  exact ⟨gain_le_relief Y h, ciSup_le fun l => gain_le Y l l.2.1⟩

/-! ### Measurability -/

theorem measurable_relief (n : ℕ) (p : ℝ) : Measurable (relief n p : (Fin m → ℝ) → ℝ) := by
  have hc (t : ℝ) : Measurable fun Y : Fin m → ℝ => (below Y t : ℝ) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (measurable_below_at t)
  have hs (u v : ℚ) : Measurable fun Y : Fin m → ℝ => step n p Y u v := by
    unfold step
    have h := ((hc (1 / 2 + v * θ n / p)).sub (hc (1 / 2 + u * θ n / p))).sub_const
      (n * θ n * (v - u))
    exact (h.mul (h.const_sub _)).div_const _
  have hg (l : List ℚ) : Measurable fun Y : Fin m → ℝ => gain n p Y l := by
    induction l with
    | nil => exact measurable_const
    | cons u l ih =>
      cases l with
      | nil => exact measurable_const
      | cons v l => exact (hs u v).add ih
  have : Countable (Rows n) := (Set.to_countable _).to_subtype
  exact Measurable.iSup fun l : Rows n => hg l

/-! ### The zone -/

/-- Counts in a scaled part of the sample. -/
theorem below_sub {a w : ℝ} (hw : 0 < w) (A : Finset (Fin m)) (Y : Fin m → ℝ) (t : ℝ) :
    below (sub a w A Y) t = (A.filter fun i => Y i < a + w * t).card := by
  classical
  have e : A.filter (fun i => Y i < a + w * t) = (Finset.univ.filter
      fun j => sub a w A Y j < t).map (A.orderEmbOfFin rfl).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, sub,
      div_lt_iff₀ hw]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ : i ∈ range (A.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      exact ⟨j, by linarith, rfl⟩
    · rintro ⟨j, h1, rfl⟩
      exact ⟨A.orderEmbOfFin_mem rfl j, by simp only [RelEmbedding.coe_toEmbedding]; linarith⟩
  rw [e, Finset.card_map]; rfl

/-- Counts between two places in an interval. -/
theorem below_inside {a b t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) (Y : Fin m → ℝ) :
    below Y t = below Y a + ((inside Y (Ico a b)).filter fun i => Y i < t).card := by
  classical
  rw [below, below, ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_inside, mem_Ico]
    constructor
    · intro h
      rcases lt_or_ge (Y i) a with h3 | h3
      · exact .inl h3
      · exact .inr ⟨⟨h3, h.trans_le h2⟩, h⟩
    · rintro (h | h)
      · exact h.trans_le h1
      · exact h.2
  · refine Finset.disjoint_left.2 fun i h3 h4 => ?_
    have h5 := (mem_inside.1 (Finset.mem_filter.1 h4).1).1
    exact h5.not_gt (Finset.mem_filter.1 h3).2

theorem step_zone (h : Zoned n p) (Y : Fin m → ℝ) {u : ℚ} (hu : |(u : ℝ)| ≤ θ n ^ (-(3 / 4) : ℝ)) :
    below Y (1 / 2 + u * θ n / p) = below Y (1 / 2 - reach n p) +
      below (sub (foot p) (1 / p) (inside Y (zone n p)) Y) (1 / 2 + u * θ n / 1) := by
  have hp := h.pos
  have h1 : |(u : ℝ) * θ n / p| ≤ reach n p := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos h.width, reach]
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hu h.width.le).trans_eq ?_) hp.le
    nth_rw 2 [← Real.rpow_one (θ n)]
    rw [← Real.rpow_add h.width]; norm_num
  rw [abs_le] at h1
  rw [below_inside (a := 1 / 2 - reach n p) (b := 1 / 2 + reach n p) (by linarith) (by linarith) Y,
    below_sub (one_div_pos.2 hp)]
  have e : foot p + 1 / p * (1 / 2 + (u : ℝ) * θ n / 1) = 1 / 2 + u * θ n / p := by
    unfold foot; field_simp; ring
  rw [e]; rfl

/-- **Only the data in the zone matter.** -/
theorem relief_zone (h : Zoned n p) (Y : Fin m → ℝ) :
    relief n p Y = relief n 1 (sub (foot p) (1 / p) (inside Y (zone n p)) Y) := by
  have key (l : List ℚ) (hl : ∀ u ∈ l, |(u : ℝ)| ≤ θ n ^ (-(3 / 4) : ℝ)) :
      gain n p Y l = gain n 1 (sub (foot p) (1 / p) (inside Y (zone n p)) Y) l := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      cases l with
      | nil => rfl
      | cons v l =>
        rw [gain, gain, ih fun w hw => hl w (List.mem_cons_of_mem _ hw)]
        congr 1
        unfold step
        rw [step_zone h Y (hl u (by simp)), step_zone h Y (hl v (by simp))]
        simp only [Nat.cast_add, add_sub_add_left_eq_sub]
  unfold relief
  exact iSup_congr fun l => key l l.2.2

end TwoNormal
