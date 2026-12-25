module

public import TameBins.ProfileStableLocal
public import TameBins.ProfileStablePoints
import Mathlib.Tactic

/-!
# The finite problem: stability for the points of exponential gaps

`stable_of`: if there are no ties for almost all points, then for each `lam` in `[ε, M]` there is an
event with a small probability, off which the best list between two points in `(0, L]` is the same
for all scales that are `κ`-close to the model. `κ` does not depend on `lam`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile
namespace Steady
open Greedy Gaps

variable {κ κ' lam lam₀ L : ℝ} {I J : Set ℝ} {S S' T : ℝ → ℝ} {N : ℕ}

theorem close_mono (hκ : κ ≤ κ') (hS : StrictMono S) (hJ : J ⊆ I) (h : Close κ I S S') :
    Close κ' J S S' := by
  obtain ⟨A, hA, H⟩ := h
  refine ⟨A, hA, fun s hs t ht hst => ?_⟩
  obtain ⟨h1, h2⟩ := H s (hJ hs) t (hJ ht) hst
  have h0 : 0 ≤ A * (S t - S s) := mul_nonneg hA.le (sub_nonneg.2 (hS hst).le)
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hκ)) h0).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hκ) h0)⟩

theorem close_trans (h : Close κ I S S') (h' : Close κ' I S' T) : Close (κ + κ') I S T := by
  obtain ⟨A, hA, H⟩ := h
  obtain ⟨B, hB, H'⟩ := h'
  refine ⟨B * A, by positivity, fun s hs t ht hst => ?_⟩
  obtain ⟨h1, h2⟩ := H s hs t ht hst
  obtain ⟨h3, h4⟩ := H' s hs t ht hst
  constructor
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hB.le)
      (Real.exp_pos (-κ')).le).trans h3)
    rw [neg_add, Real.exp_add]; ring
  · refine (h4.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hB.le)
      (Real.exp_pos κ').le)).trans (le_of_eq ?_)
    rw [Real.exp_add]; ring

theorem model_strictMono (hl : 0 < lam) : StrictMono (model lam) := fun _ _ h => Move.model_lt hl h

/-- The models for two near values of `lam` are close. -/
theorem close_model (h0 : 0 < lam₀) (hl : 0 < lam) (h : L * |1 / lam - 1 / lam₀| ≤ κ) :
    Close κ (Ioc 0 L) (model lam₀) (model lam) := by
  refine ⟨lam₀ / lam, by positivity, fun s hs t ht hst => ?_⟩
  have hd : ∀ {m : ℝ} x, HasDerivAt (model m) (Real.exp (x / m) * (1 / m)) x := fun x =>
    ((hasDerivAt_id x).div_const _).exp
  obtain ⟨c, hc, h1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (model lam) _ hst
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x) (model lam₀) _
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have h2 : model lam t - model lam s =
      Real.exp (c * (1 / lam - 1 / lam₀)) * (lam₀ / lam * (model lam₀ t - model lam₀ s)) := by
    have e : Real.exp (c / lam) = Real.exp (c * (1 / lam - 1 / lam₀)) * Real.exp (c / lam₀) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e] at h1
    have h3 := Real.exp_pos (c / lam₀)
    refine mul_right_cancel₀ (mul_pos h3 (one_div_pos.2 h0)).ne' ?_
    rw [← h1]; field_simp
  have h4 : |c * (1 / lam - 1 / lam₀)| ≤ κ := by
    have hc0 : 0 < c := hs.1.trans hc.1
    rw [abs_mul, abs_of_pos hc0]
    exact (mul_le_mul_of_nonneg_right (hc.2.le.trans ht.2) (abs_nonneg _)).trans h
  have h5 : 0 ≤ lam₀ / lam * (model lam₀ t - model lam₀ s) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (model_strictMono h0 hst).le)
  rw [h2]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 h4).1) h5,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 h4).2) h5⟩

/-- For all scales that are `κ`-close to the model, all pairs of points have a best list. -/
def Fine (κ L lam : ℝ) (w : ℕ → ℝ) : Prop := ∀ σ ∈ points w ∩ Ioc 0 L, ∀ σ' ∈ points w ∩ Ioc 0 L,
  σ < σ' → ∃ cs, ∀ S, Close κ (Ioc 0 L) (model lam) S → Between S (points w) σ σ' cs

theorem Fine.near {w : ℕ → ℝ} (h : Fine (κ + κ') L lam₀ w)
    (hc : Close κ (Ioc 0 L) (model lam₀) (model lam)) : Fine κ' L lam w :=
  fun σ hσ σ' hσ' hlt => (h σ hσ σ' hσ' hlt).imp fun _ H S hS => H S (close_trans hc hS)

theorem measure_fine_le (h : ∀ w, Fine κ' L lam₀ w → Fine κ L lam w) :
    gapLaw {w | ¬Fine κ L lam w} ≤ gapLaw {w | ¬Fine κ' L lam₀ w} :=
  measure_mono fun w (hw : ¬_) hf => hw (h w hf)

theorem Fine.mono {w : ℕ → ℝ} (h : Fine κ' L lam w) (hκ : κ ≤ κ') (hl : 0 < lam) :
    Fine κ L lam w :=
  fun σ hσ σ' hσ' hlt => (h σ hσ σ' hσ' hlt).imp fun _ H S hS =>
    H S (close_mono hκ (model_strictMono hl) subset_rfl hS)

/-- The vectors that have one best list for all scales that are `κ`-close to the model, also if they
move a little. -/
def Stab (κ lam : ℝ) (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  interior {x | ∃ cs, ∀ S, Close κ (Icc (x 0) (x (Fin.last N))) (model lam) S →
    OnlyBest S (pad x) N cs}

theorem stab_mono (hκ : κ ≤ κ') (hl : 0 < lam) : Stab κ' lam N ⊆ Stab κ lam N :=
  interior_mono fun _ ⟨cs, H⟩ => ⟨cs, fun S hS =>
    H S (close_mono hκ (model_strictMono hl) subset_rfl hS)⟩

theorem exists_stab (hl : 0 < lam) (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {cs : List ℕ} (h : OnlyBest (model lam) (pad x) N cs) : ∃ κ, 0 < κ ∧ x ∈ Stab κ lam N := by
  obtain ⟨κ, hκ, H⟩ := local_goal lam hl N cs hN x hx h
  exact ⟨κ, hκ, mem_interior_iff_mem_nhds.2 (H.mono fun _ h => ⟨cs, h⟩)⟩

/-- The points number `a`, ..., `a + N` are the points between the first and the last of them. -/
theorem points_part {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (a N : ℕ) :
    Points (points w) (time w (a + 1)) (time w (a + N + 1)) N (pad (part a N w)) := by
  have hm := time_strictMono hw
  have hp : ∀ k ≤ N, pad (part a N w) k = time w (a + k + 1) := fun k hk => Move.pad_eq _ hk
  refine ⟨fun i hi j hj hij => ?_, ?_, hp 0 (Nat.zero_le _), hp N le_rfl⟩
  · rw [hp i hi, hp j hj]; exact hm (by omega)
  · ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k ≤ N := hk
      rw [hp k hk]
      exact ⟨⟨a + k, rfl⟩, hm.monotone (by omega), hm.monotone (by omega)⟩
    · rintro ⟨⟨i, rfl⟩, h1, h2⟩
      have h1 := hm.le_iff_le.1 h1
      have h2 := hm.le_iff_le.1 h2
      refine ⟨i - a, show i - a ≤ N by omega, ?_⟩
      rw [hp _ (by omega)]
      change _ = time w (i + 1)
      congr 1; omega

/-- The event that a block of points in `(0, L]` is not stable. -/
def bad (κ L lam : ℝ) : Set (ℕ → ℝ) :=
  ⋃ a, ⋃ N, {w | 1 ≤ N ∧ time w (a + N + 1) ≤ L ∧ part a N w ∉ Stab κ lam N}

theorem measurableSet_bad (κ L lam : ℝ) : MeasurableSet (bad κ L lam) := by
  refine .iUnion fun a => .iUnion fun N => ?_
  exact (MeasurableSet.const _).inter ((measurableSet_le (measurable_time _) measurable_const).inter
    (measurable_part a N isOpen_interior.measurableSet).compl)

theorem fine_of_notMem_bad {w : ℕ → ℝ} (hl : 0 < lam) (hw : ∀ n, 0 < w n) (h : w ∉ bad κ L lam) :
    Fine κ L lam w := by
  have hm := time_strictMono hw
  rintro _ ⟨⟨i, rfl⟩, hi⟩ _ ⟨⟨j, rfl⟩, hj⟩ hlt
  have hij : i < j := by simpa using hm.lt_iff_lt.1 hlt
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have h1 : part i N w ∈ Stab κ lam N := by
    by_contra H
    exact h (mem_iUnion₂.2 ⟨i, N, by omega, hj.2, H⟩)
  obtain ⟨cs, H⟩ := interior_subset h1
  refine ⟨cs, fun S hS => ⟨N, _, by omega, points_part hw i N, H S ?_⟩⟩
  refine close_mono le_rfl (model_strictMono hl) ?_ hS
  exact fun y hy => ⟨hi.1.trans_le hy.1, hy.2.trans hj.2⟩

/-- One value of `lam`. -/
theorem one_lam (h : NoTieGoal) (hl : 0 < lam) (hL : 0 < L) {η : ℝ} (hη : 0 < η) :
    ∃ κ, 0 < κ ∧ gapLaw {w | ¬Fine κ L lam w} ≤ ENNReal.ofReal η := by
  let B (k : ℕ) : Set (ℕ → ℝ) := bad (1 / (k + 1)) L lam
  have hanti : Antitone B := fun i j hij w hw => by
    obtain ⟨a, N, h1, h2, h3⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨a, N, h1, h2, fun H => h3 (stab_mono (Nat.one_div_le_one_div hij) hl H)⟩
  have h0 : gapLaw (⋂ k, B k) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have h1 := ae_part (L := L) hL.le (p := fun N x => StrictMono x →
      ∃ cs, OnlyBest (model lam) (pad x) N cs) fun N hN => h lam hl N hN
    filter_upwards [h1, ae_good] with w hw hg hmem
    have hm := time_strictMono hg.1
    obtain ⟨n, hn⟩ := exists_chain hg L
    -- each block has its own `k`, and there are finitely many blocks
    have h2 : ∀ a N, ∃ k : ℕ, 1 ≤ N → time w (a + N + 1) ≤ L →
        part a N w ∈ Stab (1 / (k + 1)) lam N := fun a N => by
      by_cases h3 : 1 ≤ N ∧ time w (a + N + 1) ≤ L
      · obtain ⟨cs, hcs⟩ := hw a N h3.1 h3.2 fun i j hij => hm (by
          have : (i : ℕ) < j := hij
          omega)
        obtain ⟨κ, hκ, hs⟩ := exists_stab hl h3.1 (fun i j hij => hm (by
          have : (i : ℕ) < j := hij
          omega)) hcs
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hκ
        exact ⟨k, fun _ _ => stab_mono hk.le hl hs⟩
      · exact ⟨0, fun h4 h5 => absurd ⟨h4, h5⟩ h3⟩
    choose k hk using h2
    obtain ⟨a, N, h3, h4, h5⟩ := mem_iUnion₂.1 (mem_iInter.1 hmem
      ((Finset.range n ×ˢ Finset.range n).sup fun p => k p.1 p.2))
    have h6 : a + N < n := by
      have h7 := hn.2
      rw [zero_add] at h7
      have := hm.lt_iff_lt.1 (h4.trans_lt h7)
      omega
    refine h5 (stab_mono (Nat.one_div_le_one_div ?_) hl (hk a N h3 h4))
    exact Finset.le_sup (f := fun p : ℕ × ℕ => k p.1 p.2)
      (Finset.mk_mem_product (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)))
  have ht := tendsto_measure_iInter_atTop (μ := gapLaw)
    (fun k => (measurableSet_bad (1 / ((k : ℕ) + 1)) L lam).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const (ENNReal.ofReal_pos.2 hη)).exists
  refine ⟨1 / (k + 1), by positivity, le_trans (measure_mono_ae ?_) hk.le⟩
  filter_upwards [ae_pos_gapLaw] with w hw hf
  by_contra H
  exact hf (fine_of_notMem_bad hl hw H)

end Steady

open Steady

/-- **Stability.** It follows from `NoTieGoal`. -/
theorem stable_of (h : NoTieGoal) : StableGoal := by
  intro ε M L η hε hεM hL hη
  have key : ∃ κ : ℝ, 0 < κ ∧ ∀ lam ∈ Icc ε M,
      Greedy.gapLaw {w | ¬Fine κ L lam w} ≤ ENNReal.ofReal η := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ κ : ℝ, 0 < κ ∧ ∀ lam ∈ s ∩ Icc ε M,
      Greedy.gapLaw {w | ¬Fine κ L lam w} ≤ ENNReal.ofReal η) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_ |>.imp
      fun κ H => ⟨H.1, fun lam hlam => H.2 lam ⟨hlam, hlam⟩⟩
    · rintro s t hst ⟨κ, hκ, H⟩
      exact ⟨κ, hκ, fun lam hlam => H lam ⟨hst hlam.1, hlam.2⟩⟩
    · rintro s t ⟨κ, hκ, H⟩ ⟨κ', hκ', H'⟩
      refine ⟨min κ κ', lt_min hκ hκ', fun lam hlam => ?_⟩
      have hl : 0 < lam := hε.trans_le hlam.2.1
      rcases hlam.1 with h1 | h1
      · exact (measure_fine_le fun w hf => hf.mono (min_le_left _ _) hl).trans
          (H lam ⟨h1, hlam.2⟩)
      · exact (measure_fine_le fun w hf => hf.mono (min_le_right _ _) hl).trans
          (H' lam ⟨h1, hlam.2⟩)
    · intro lam₀ hlam₀
      have h0 : 0 < lam₀ := hε.trans_le hlam₀.1
      obtain ⟨κ, hκ, H⟩ := one_lam h h0 hL hη
      have hc : ContinuousAt (fun lam : ℝ => L * |1 / lam - 1 / lam₀|) lam₀ := by
        have : lam₀ ≠ 0 := h0.ne'
        exact continuousAt_const.mul (ContinuousAt.abs (by fun_prop (disch := assumption)))
      have hn : ∀ᶠ lam in 𝓝 lam₀, L * |1 / lam - 1 / lam₀| < κ / 2 :=
        hc.eventually_lt continuousAt_const (by simpa using hκ)
      refine ⟨_, nhdsWithin_le_nhds hn, κ / 2, half_pos hκ, fun lam hlam => ?_⟩
      refine (measure_fine_le fun w hf => ?_).trans H
      rw [← add_halves κ] at hf
      exact hf.near (close_model h0 (hε.trans_le hlam.2.1) (le_of_lt hlam.1))
  exact key

end TameBins.Profile
