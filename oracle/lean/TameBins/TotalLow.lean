module

public import TameBins.TotalArm
import Mathlib.Tactic

/-!
# The formula for an index between 1 and 3/2

At an end with limit `p` in `(1, 3/2)` let `A n` be the place with `n ψ (A n) = 1`. The formula gives
`A n * weight ρ p k / p` bins on the arm (`arm_low`), by the substitution `u = A n w` and dominated
convergence. The ends with a greater limit have a smaller order. So the formula is known for all
densities with index in `(1, 3/2)` (`low_mean`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {e : End} {k : ℕ} {a p : ℝ} {A : ℕ → ℝ}

/-- Sums over ends: the leading ends `H` have the scales `S`, all others are small. -/
theorem sum_lim {ι : Type*} [DecidableEq ι] {G H : Finset ι} (hHG : H ⊆ G) (hne : H.Nonempty)
    {I S : ι → ℕ → ℝ} {M r : ℕ → ℝ} {w : ℝ} (hS : ∀ e ∈ H, ∀ᶠ n in atTop, 0 < S e n)
    (hI : ∀ e ∈ H, Tendsto (fun n => I e n / S e n) atTop (𝓝 w))
    (hO : ∀ e ∈ G \ H, Tendsto (fun n => I e n / ∑ e ∈ H, S e n) atTop (𝓝 0))
    (hr : Tendsto (fun n => r n / ∑ e ∈ H, S e n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∑ e ∈ G, I e n ≤ M n ∧ M n ≤ ∑ e ∈ G, I e n + r n) :
    Tendsto (fun n => M n / ∑ e ∈ H, S e n) atTop (𝓝 w) := by
  have hS' : ∀ᶠ n in atTop, ∀ e ∈ H, 0 < S e n := (Finset.eventually_all H).2 hS
  have h1 : ∀ e ∈ H, Tendsto (fun n => (I e n / S e n - w) * (S e n / ∑ e ∈ H, S e n)) atTop
      (𝓝 0) := fun e he => by
    have h2 : Tendsto (fun n => |I e n / S e n - w|) atTop (𝓝 0) := by
      have := ((hI e he).sub (tendsto_const_nhds (x := w))).abs
      rwa [sub_self, abs_zero] at this
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hS'] with n hn
    have h3 := Finset.single_le_sum (f := fun e => S e n) (fun e he => (hn e he).le) he
    have h4 : 0 < ∑ e ∈ H, S e n := (hn e he).trans_le h3
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hn e he).le h4.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one h4).2 h3)
  have h2 : Tendsto (fun n => (∑ e ∈ G, I e n) / ∑ e ∈ H, S e n) atTop (𝓝 w) := by
    have h3 := ((tendsto_finsetSum H h1).add (tendsto_finsetSum (G \ H) hO)).add_const w
    simp only [Finset.sum_const_zero, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [hS'] with n hn
    have h4 : 0 < ∑ e ∈ H, S e n := Finset.sum_pos hn hne
    rw [← Finset.sum_sdiff hHG, add_div, ← Finset.sum_div, add_comm (∑ e ∈ H, _), add_assoc]
    congr 1
    have h5 : ∀ e ∈ H, (I e n / S e n - w) * (S e n / ∑ e ∈ H, S e n) =
        I e n / (∑ e ∈ H, S e n) - w * (S e n / ∑ e ∈ H, S e n) := fun e he => by
      have := (hn e he).ne'
      field_simp
    rw [Finset.sum_congr rfl h5, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, div_self h4.ne']
    ring
  have h3 := h2.add hr
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h3 ?_ ?_
  all_goals
    filter_upwards [hS', h] with n hn h4
    have h5 : 0 < ∑ e ∈ H, S e n := Finset.sum_pos hn hne
  · exact div_le_div_of_nonneg_right h4.1 h5.le
  · rw [← add_div]; exact div_le_div_of_nonneg_right h4.2 h5.le

/-- `A n` is the place on the arm with `n ψ = 1`. -/
def Level (f : ℝ → ℝ) (e : End) (A : ℕ → ℝ) : Prop :=
  Tendsto A atTop atTop ∧ ∀ᶠ n : ℕ in atTop, n * e.psi f (A n) = 1

theorem Level.isLevel (h : Level f e A) (a : ℝ) : IsLevel (e.psi f) a A :=
  (h.1.eventually_ge_atTop a).and h.2

/-- **One end.** -/
theorem arm_low (hρ : IsProfile ρ) (hf : Shape f) (h : Live f e) (hL : HasLim f e (p : EReal))
    (h1 : 1 < p) (h2 : p < 3 / 2) (hA : Level f e A) (k : ℕ) : ∀ᶠ a in atTop,
      Tendsto (fun n => (∫ u in Ioi a, e.psi (dens ρ f n k) u) / A n) atTop
        (𝓝 (weight ρ p k / p)) := by
  obtain ⟨C, hC, hb⟩ := arm_bounds hρ hf
  filter_upwards [hb e ⟨h, p, h1.le, h2.le, hL⟩, h.power hf hL h1 h2] with a hb hP
  have hA' := hA.isLevel a
  have ha : 0 < a := hP.a_pos
  set s := 2 / 3 * (p / 2 + 3 / 4) with hs
  have hs1 : s < 1 := by linarith
  rw [weight, ← Assembly.subst (by linarith) (ρ k)]
  let B : ℝ → ℝ := fun w => (Ioc (0 : ℝ) 1).indicator (fun w => C * w ^ (-s)) w +
    (Ioi (1 : ℝ)).indicator (fun w => 2 * w ^ (-((p + 1) / 2))) w
  have hB : Integrable B := by
    refine Integrable.add ((integrable_indicator_iff measurableSet_Ioc).2 ?_)
      ((integrable_indicator_iff measurableSet_Ioi).2 ?_)
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C
    · exact (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 2
  have key : Tendsto (fun n => ∫ w in Ioi (0 : ℝ), (Ioi (a / A n)).indicator
      (fun w => e.psi (dens ρ f n k) (A n * w)) w) atTop
      (𝓝 (∫ w in Ioi (0 : ℝ), ρ k (w ^ (-p)) * w ^ (-p))) := by
    refine tendsto_integral_filter_of_dominated_convergence B (.of_forall fun n => ?_) ?_
      hB.integrableOn ?_
    · exact (((measurable_psi_dens hρ hf.density e n k).comp (measurable_const_mul _)).indicator
        measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [hA'] with n hn
      have h0 : 0 < A n := ha.trans_le hn.1
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw : 0 < w := hw
      have hB0 : 0 ≤ B w := add_nonneg (indicator_nonneg (fun w hw => by
        have := hw.1; positivity) _) (indicator_nonneg (fun w hw => by
        have : 0 < w := one_pos.trans hw
        positivity) _)
      by_cases h3 : a / A n < w
      swap
      · rw [indicator_of_notMem (by simpa using h3), norm_zero]; exact hB0
      rw [indicator_of_mem (by simpa using h3), Real.norm_of_nonneg
        (psi_dens_nonneg hρ hf.density e n k _)]
      have h4 : a ≤ A n * w := by rw [div_lt_iff₀ h0] at h3; linarith
      obtain ⟨h5, h6⟩ := hb _ h4
      obtain ⟨h6, h7⟩ := h6 n k
      have e1 : ∀ t : ℝ, (n : ℝ) * ((A n * w) ^ t * e.psi f (A n * w)) =
          A n ^ t * (w ^ t * (n * e.psi f (A n * w))) := fun t => by
        rw [Real.mul_rpow h0.le hw.le]; ring
      have e2 : ∀ t : ℝ, (n : ℝ) * (A n ^ t * e.psi f (A n)) = A n ^ t * 1 := fun t => by
        rw [← hn.2]; ring
      have e3 : ∀ t : ℝ, w ^ t * (n * e.psi f (A n * w)) ≤ 1 →
          n * e.psi f (A n * w) ≤ w ^ (-t) := fun t ht => by
        rw [Real.rpow_neg hw.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hw _)]; linarith
      rcases le_or_gt w 1 with h8 | h8
      · have h9 : w ∉ Ioi (1 : ℝ) := not_lt.2 h8
        simp only [B, indicator_of_notMem h9, add_zero, indicator_of_mem (show w ∈ Ioc 0 1 from
          ⟨hw, h8⟩)]
        refine h7.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
        have h10 := mul_le_mul_of_nonneg_left (hP.mono h4 hn.1 (mul_le_of_le_one_right h0.le h8))
          (Nat.cast_nonneg (α := ℝ) n)
        simp only [e1, e2] at h10
        have h11 := e3 _ (le_of_mul_le_mul_left h10 (Real.rpow_pos_of_pos h0 _))
        refine (Real.rpow_le_rpow (by positivity) h11 (by norm_num)).trans (le_of_eq ?_)
        rw [← Real.rpow_mul hw.le, hs]; ring_nf
      · have h9 : w ∉ Ioc (0 : ℝ) 1 := fun h => h8.not_ge h.2
        simp only [B, indicator_of_notMem h9, zero_add, indicator_of_mem (show w ∈ Ioi 1 from h8)]
        refine h6.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
        have h10 := mul_le_mul_of_nonneg_left (hP.anti hn.1 h4 (le_mul_of_one_le_right h0.le h8.le))
          (Nat.cast_nonneg (α := ℝ) n)
        simp only [e1, e2] at h10
        exact e3 _ (le_of_mul_le_mul_left h10 (Real.rpow_pos_of_pos h0 _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw : 0 < w := hw
      have hAw : Tendsto (fun n => A n * w) atTop atTop := hA.1.atTop_mul_const hw
      have h3 := hP.scaled hA' hw
      have hwp : 0 < w ^ (-p) := Real.rpow_pos_of_pos hw _
      have h4 := (bend_lim hf h.1).comp hAw
      have h5 := (theta_lim hf h hL).comp hAw
      have h6 : Tendsto (fun n : ℕ => n * (bend f e (A n * w) * e.psi f (A n * w))) atTop
          (𝓝 (w ^ (-p))) := by
        have := h4.mul h3
        rw [one_mul] at this
        exact this.congr fun n => by simp only [Function.comp]; ring
      have h7 := ((hρ.cont k).continuousAt (Ioi_mem_nhds hwp)).tendsto.comp h6
      have h8 := (h3.mul h7).mul (h5.rpow_const (p := 1 / 3) (.inl one_ne_zero))
      rw [Real.one_rpow, mul_one, mul_comm (w ^ (-p))] at h8
      refine h8.congr' ?_
      filter_upwards [hAw.eventually_gt_atTop a, hA.1.eventually_gt_atTop 0] with n h9 h10
      rw [indicator_of_mem (by rw [mem_Ioi, div_lt_iff₀ h10]; linarith), psi_dens]
      rfl
  refine key.congr' ?_
  filter_upwards [hA.1.eventually_gt_atTop 0] with n h0
  have h3 : 0 ≤ a / A n := by positivity
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi h3),
    integral_comp_mul_left_Ioi _ _ h0, mul_div_cancel₀ _ h0.ne', smul_eq_mul, inv_mul_eq_div]

/-! ### All ends -/

/-- The index is at most the limit at each end. -/
theorem index_le_lim (hf : Shape f) (h : Live f e) {q : ℝ} (hL : HasLim f e (q : EReal)) :
    index f ≤ ENNReal.ofReal q := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  rcases eq_or_ne b ⊤ with rfl | hb'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hb'] at hb ⊢
  refine index_le hf h hL (EReal.coe_lt_coe_iff.2 ?_)
  by_contra! h1
  exact hb.not_ge (ENNReal.ofReal_le_ofReal h1)

/-- A leading end: its limit is `p`. -/
def Leads (f : ℝ → ℝ) (p : ℝ) (e : End) : Prop := Live f e ∧ HasLim f e (p : EReal)

/-- **The formula for index in `(1, 3/2)`.** `H` are the ends with limit `index f`, and `A e` are the
places with `n ψ = 1` there. -/
theorem low_mean (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (h1 : 1 < index f)
    (h2 : index f < 3 / 2) {H : Finset End} (hH : ∀ e, e ∈ H ↔ Leads f (index f).toReal e)
    (hne : H.Nonempty) {A : End → ℕ → ℝ} (hA : ∀ e ∈ H, Level f e (A e)) :
    (∀ n k, Integrable (dens ρ f n k)) ∧ ∀ k, Tendsto (fun n => mean ρ f n k / ∑ e ∈ H, A e n)
      atTop (𝓝 (weight ρ (index f).toReal k / (index f).toReal)) := by
  classical
  have hd := hf.density
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  have hidx : ENNReal.ofReal (index f).toReal = index f := ENNReal.ofReal_toReal h2.ne_top
  set p := (index f).toReal
  obtain ⟨G, hG, hsplit⟩ := exists_split hf hl
  obtain ⟨C, -, hb⟩ := arm_bounds hρ hf
  have hHG : H ⊆ G := fun e he =>
    (hG e).2 ⟨((hH e).1 he).1, p, hp1.le, hp2.le, ((hH e).1 he).2⟩
  -- the other ends have a smaller order
  have hother : ∀ e ∈ G \ H, ∃ r : ℝ, p < r ∧ ∀ᶠ a in atTop, ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n : ℕ in atTop, ∀ k, ∫ u in Ioi a, e.psi (dens ρ f n k) u ≤ K * (n : ℝ) ^ (1 / r) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
    obtain ⟨hv, q, -, hq, hL⟩ := (hG e).1 he1
    have h3 : p < q := by
      refine lt_of_le_of_ne ?_ fun h => he2 ((hH e).2 ⟨hv, by rw [h]; exact hL⟩)
      have h4 := index_le_lim hf hv hL
      rw [← hidx] at h4
      by_contra! h5
      exact h4.not_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h5)
    obtain ⟨r, h4, h5⟩ := exists_between h3
    exact ⟨r, h4, arm_power hρ hf ((hG e).1 he1) hL (hp1.trans h4) (h5.trans_le hq)
      (EReal.coe_lt_coe_iff.2 h5)⟩
  choose! r hr hr' using hother
  obtain ⟨e₀, he₀⟩ := hne
  have hsmall : ∀ s : ℝ, s * p < 1 → ∀ K : ℝ,
      Tendsto (fun n : ℕ => K * (n : ℝ) ^ s / ∑ e ∈ H, A e n) atTop (𝓝 0) := by
    intro s hs K
    obtain ⟨a, hP⟩ := (((hH e₀).1 he₀).1.power hf ((hH e₀).1 he₀).2 hp1 hp2).exists
    obtain ⟨t, h3, h4⟩ := exists_between ((lt_div_iff₀ (by linarith)).2 hs)
    have h5 : Tendsto (fun n : ℕ => |K| * (n : ℝ) ^ (-(t - s))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (sub_pos.2 h3)).comp
        tendsto_natCast_atTop_atTop).const_mul |K|
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [hP.level_pow ((hA e₀ he₀).isLevel a) ((lt_div_iff₀ (by linarith)).1 h4),
      (Finset.eventually_all H).2 fun e he => (hA e he).1.eventually_ge_atTop 0,
      eventually_gt_atTop 0] with n h6 h7 h8
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 h8
    have h9 : (n : ℝ) ^ t ≤ ∑ e ∈ H, A e n :=
      h6.trans (Finset.single_le_sum (f := fun e => A e n) h7 he₀)
    have h10 : 0 < (n : ℝ) ^ t := Real.rpow_pos_of_pos hn _
    rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (h10.le.trans h9), div_le_iff₀ (h10.trans_le h9), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    calc (n : ℝ) ^ s = (n : ℝ) ^ (-(t - s)) * (n : ℝ) ^ t := by
          rw [← Real.rpow_add hn]; ring_nf
      _ ≤ _ := by gcongr
  have core : ∀ k, (∀ n k, Integrable (dens ρ f n k)) ∧
      Tendsto (fun n => mean ρ f n k / ∑ e ∈ H, A e n) atTop (𝓝 (weight ρ p k / p)) := by
    intro k
    obtain ⟨a, ⟨-, h4, h5⟩, h6, h7, h8⟩ := (hsplit.and (((Finset.eventually_all G).2 fun e he =>
      hb e ((hG e).1 he)).and (((Finset.eventually_all H).2 fun e he => arm_low hρ hf
        ((hH e).1 he).1 ((hH e).1 he).2 hp1 hp2 (hA e he) k).and
          ((Finset.eventually_all (G \ H)).2 fun e he => hr' e he)))).exists
    obtain ⟨h9, C', -, h10⟩ := mean_split hρ hd h4 h5 fun e he n k =>
      arm_integrable hρ hd (fun u hu n k => ((h6 e he u hu).2 n k).1) n k
    refine ⟨h9, sum_lim hHG ⟨e₀, he₀⟩ (I := fun e n => ∫ u in Ioi a, e.psi (dens ρ f n k) u)
      (r := fun n => C' * (n : ℝ) ^ (2 / 3 : ℝ))
      (fun e he => (hA e he).1.eventually_gt_atTop 0) h7 (fun e he => ?_)
      (hsmall _ (by linarith) C') (.of_forall fun n => h10 n k)⟩
    obtain ⟨K, -, hK⟩ := h8 e he
    have hre := hr e he
    refine squeeze_zero' ?_ ?_ (hsmall (1 / r e)
      (by rw [one_div_mul_eq_div, div_lt_one (by linarith)]; exact hre) K)
    all_goals
      filter_upwards [(Finset.eventually_all H).2 fun e he => (hA e he).1.eventually_ge_atTop 0, hK]
        with n h11 h12
      have h13 := Finset.sum_nonneg h11
    · exact div_nonneg (integral_nonneg fun u => psi_dens_nonneg hρ hd e n k u) h13
    · exact div_le_div_of_nonneg_right (h12 k) h13
  exact ⟨(core 0).1, fun k => (core k).2⟩

end TameBins.Total
