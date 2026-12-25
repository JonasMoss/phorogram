module

public import TameBins.EdgeEnvelope
public import TameBins.NormalPieces
import Mathlib.Tactic

/-!
# An interval with a bounded mass

`smallCell`: here the number of observations in the interval is a bound for all counts, and no good
event is needed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge
open OracleCount (Batch draw poissonSample countIn)
open OracleCount.CLT (countField countIn_field countField_le winLo winHi winCounts IsWin)
open FreeCuts (Knot bins)
open Rest (inside)

variable {f : ℝ → ℝ} {I : Set ℝ} {n m : ℕ} {X : Fin m → ℝ} {c d : ℝ}

/-- `f` is continuous where `t f(t)` varies slowly. -/
theorem Slow.continuousOn (h : Slow f I) (hsub : Icc c d ⊆ I) (hc : 0 < c) :
    ContinuousOn f (Icc c d) := by
  intro x hx
  have x0 : 0 < x := hc.trans_le hx.1
  let g (r y : ℝ) : ℝ := f x * (x / y) ^ r
  have hg (r : ℝ) : ContinuousAt (g r) x :=
    ((continuousAt_const.div continuousAt_id x0.ne').rpow_const
      (.inl (by simp [x0.ne']))).const_mul _
  have g1 (r : ℝ) : g r x = f x := by simp [g, div_self x0.ne']
  have key {r y : ℝ} (y0 : 0 < y) : g r y * y ^ r = f x * x ^ r := by
    simp only [g]
    rw [mul_assoc, ← Real.mul_rpow (by positivity) y0.le, div_mul_cancel₀ _ y0.ne']
  have L : Tendsto (fun y => min (g (7 / 8) y) (g (9 / 8) y)) (𝓝[Icc c d] x) (𝓝 (f x)) := by
    have := (Tendsto.min (hg (7 / 8)) (hg (9 / 8))).mono_left (nhdsWithin_le_nhds (s := Icc c d))
    simpa only [g1, min_self] using this
  have U : Tendsto (fun y => max (g (7 / 8) y) (g (9 / 8) y)) (𝓝[Icc c d] x) (𝓝 (f x)) := by
    have := (Tendsto.max (hg (7 / 8)) (hg (9 / 8))).mono_left (nhdsWithin_le_nhds (s := Icc c d))
    simpa only [g1, max_self] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L U ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with y hy
  all_goals
    have y0 : 0 < y := hc.trans_le hy.1
    have p1 : 0 < y ^ (7 / 8 : ℝ) := by positivity
    have p2 : 0 < y ^ (9 / 8 : ℝ) := by positivity
    rcases le_total x y with hxy | hxy
  · exact (min_le_right _ _).trans (le_of_mul_le_mul_right
      ((key y0).trans_le (h.rise x (hsub hx) y (hsub hy) x0 hxy)) p2)
  · exact (min_le_left _ _).trans (le_of_mul_le_mul_right
      ((key y0).trans_le (h.fall y (hsub hy) x (hsub hx) y0 hxy)) p1)
  · exact le_trans (le_of_mul_le_mul_right
      ((h.fall x (hsub hx) y (hsub hy) x0 hxy).trans_eq (key y0).symm) p1) (le_max_left _ _)
  · exact le_trans (le_of_mul_le_mul_right
      ((h.rise y (hsub hy) x (hsub hx) y0 hxy).trans_eq (key y0).symm) p2) (le_max_right _ _)

/-- Each occupied bin has an observation. -/
theorem bins_add_le : ∀ (s : List Knot) (p q : Knot), Steps (p :: (s ++ [q])) →
    bins (p :: (s ++ [q])) + p.2 ≤ q.2
  | [], p, q, h => by
    have h1 := (List.isChain_cons_cons.1 h).1.2
    simp only [List.nil_append, bins]; split_ifs <;> omega
  | r :: s, p, q, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    have h3 := bins_add_le s r q h2
    have h4 := h1.2
    simp only [List.cons_append, bins] at h3 ⊢; split_ifs <;> omega

theorem inside_le_count {p : Knot} {e : Option Knot} {s : List Knot}
    (hs : IsPart I X p e s) : inside (Icc c d) s ≤ countIn (Icc c d) (draw m X) := by
  rcases Envelope.inside_eq (a := c) (b := d) hs.chain with h0 | ⟨u, x, l, y, v, rfl, h1, h2, h3⟩
  · rw [h0]; exact Nat.zero_le _
  have h4 := bins_add_le l x y (Gap.middle_steps hs.chain)
  rw [h3, contents_length]
  have hx := (hs.mem x (by simp)).2.1
  have hy := (hs.mem y (by simp)).2.2
  have h5 : countIn (Iic d) (draw m X) =
      countIn (Iio c) (draw m X) + countIn (Icc c d) (draw m X) :=
    OracleCount.CLT.count_split _
      (Iio_union_Icc_eq_Iic (h1.trans ((Gap.places hs.chain).1.le.trans h2))).symm
      (disjoint_left.2 fun z h6 h7 => absurd h6 (not_lt.2 h7.1))
  rw [below_count, upto_count] at h5
  have := FreeCuts.below_mono X h1
  have h6 : FreeCuts.upto X y.1 ≤ FreeCuts.upto X d := by
    rw [← upto_count, ← upto_count]; exact OracleCount.CLT.countIn_mono (Iic_subset_Iic.2 h2) _
  omega

/-- The counts of a window are at most the number of observations. -/
theorem win_le {win} (hw : IsWin win) (f : ℝ → ℝ) (n : ℕ) (w : Batch) :
    0 ≤ win f n c d w ∧ win f n c d w ≤ countIn (Icc c d) w := by
  have h (k) (hk : k ∈ winCounts f n c d w) : k ≤ countIn (Icc c d) w := by
    obtain ⟨P, h1, -, rfl⟩ := hk 1 one_pos
    exact Envelope.card_window h1 le_rfl le_rfl Ico_subset_Icc_self w
  rcases hw with rfl | rfl
  · refine ⟨Nat.cast_nonneg _, Nat.cast_le.2 ?_⟩
    rcases (winCounts f n c d w).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · exact h _ (Nat.sInf_mem h0)
  · refine ⟨Nat.cast_nonneg _, Nat.cast_le.2 ?_⟩
    rcases (winCounts f n c d w).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · exact csSup_le h0 h

theorem mass_real (hf : Density f) (n : ℕ) (h : c ≤ d) :
    n * (law f).real (Icc c d) = mass f n d - mass f n c := by
  rw [mass_sub hf, intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
  exact congrArg _ (hf.real_eq measurableSet_Icc)

/-- **An interval with a bounded mass.** -/
theorem smallCell : SmallCell := by
  intro M₀
  obtain ⟨A, hA, h⟩ := Envelope.count_moments (abs_nonneg M₀)
  have a1 := hA 1
  have a2 := hA 2
  have m0 := abs_nonneg M₀
  refine ⟨1 + |M₀| * (A 1 + A 2), by positivity, fun f I n c d hf hs hn hc hd c0 hcd hm => ?_⟩
  have := hf.prob
  set r := mass f n d - mass f n c with hr
  have hsub : Icc c d ⊆ I := hs.interval.out hc hd
  have r0 : 0 ≤ r := sub_nonneg.2 (mass_mono hf n hcd.le)
  have r1 : r ≤ |M₀| := hm.trans (le_abs_self _)
  have H := h (law f) (Icc c d) n r measurableSet_Icc (mass_real hf n hcd.le).le r1
  refine ⟨fun w => countIn (Icc c d) w, ?_⟩
  refine ⟨?_, H.nonneg, memLp_of_moments H 3 (by norm_num), (H.le 3).trans ?_, fun win hw => ?_, ?_⟩
  · have h1 : Measurable (fun k : ℕ => (k : ℝ)) := measurable_of_countable _
    exact h1.comp (countIn_field measurableSet_Icc hsub)
  · have h1 : 1 ≤ (1 + r) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : r * A 2 ≤ 1 + |M₀| * (A 1 + A 2) := by nlinarith [mul_nonneg m0 a1]
    simpa using h2.trans (le_mul_of_one_le_right (by positivity) h1)
  · obtain ⟨F, hF, hfF⟩ := Envelope.exists_ext hcd (hs.continuousOn hsub c0)
    have e : win f n c d = win F n c d := by
      have h1 (w) := TameBins.winCounts_congr (f := f) (g := F) (a := c) (b := d)
        (.of_forall fun x hx => hfF x (Ioo_subset_Icc_self hx)) n w
      rcases hw with rfl | rfl <;> funext w <;> simp only [winLo, winHi, h1]
    have hm : Measurable (win f n c d) := by
      rw [e]; exact (hw.measurable hF hn hcd).mono (countField_le _) le_rfl
    refine (variance_le_expectation_sq hm.aestronglyMeasurable).trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun w => sq_nonneg _) (H.int 2)
      (.of_forall fun w => pow_le_pow_left₀ (win_le hw f n w).1 (win_le hw f n w).2 2)).trans
      ((H.le 2).trans ?_)
    have h2 : r * A 1 ≤ 1 + |M₀| * (A 1 + A 2) := by nlinarith [mul_nonneg m0 a2]
    simpa using h2.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · exact .of_forall fun w => ⟨fun h => absurd h (notMem_empty w), fun _ p e s hs =>
      Nat.cast_le.2 (inside_le_count hs.1)⟩

end TameBins.Edge
