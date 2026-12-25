module

public import TameBins.ZoneInterface
public import TameBins.ExhaustEnds
public import TameBins.MomentEnds
import Mathlib.Tactic

/-!
# Powers that bound a function near an end

`g` is a function of the distance `t`, near `0` or near `∞`. If `t |g'| / g` has a limit and `g` is
integrable, then `g ≤ C t^(-γ)` with `γ < 1` near `0`, and with `γ > 1` near `∞`. The exceptions are
a pole at `0` with the limit 1, and the limit 1 at `∞`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Zone.Calc
open Exhaust (Nice)

variable {g : ℝ → ℝ} {T : Set ℝ} {b c γ : ℝ} {l : Filter ℝ} {L : EReal}

theorem hasDerivAt_pow (h : Nice g T) (hT : IsOpen T) (h0 : ∀ x ∈ T, 0 < x) {x : ℝ} (hx : x ∈ T) :
    HasDerivAt (fun x => g x * x ^ γ) ((x * deriv g x + γ * g x) * x ^ (γ - 1)) x := by
  have h1 := h0 x hx
  refine ((h.differentiableAt hT hx).hasDerivAt.mul
    (Real.hasDerivAt_rpow_const (p := γ) (.inl h1.ne'))).congr_deriv ?_
  have e : x ^ γ = x * x ^ (γ - 1) := by rw [Real.rpow_sub_one h1.ne']; field_simp
  rw [e]; ring

/-- An order of at most `γ`: the function `g t^γ` increases. -/
theorem mono_pow (h : Nice g T) (hT : IsOpen T) (hc : T.OrdConnected) (h0 : ∀ x ∈ T, 0 < x)
    (hθ : ∀ x ∈ T, x * |deriv g x| / g x ≤ γ) : MonotoneOn (fun x => g x * x ^ γ) T := by
  have hd := fun x hx => hasDerivAt_pow (γ := γ) h hT h0 (x := x) hx
  refine monotoneOn_of_deriv_nonneg hc.convex
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
  have hx := interior_subset hx
  have h1 := h0 x hx
  have h2 := hθ x hx
  rw [div_le_iff₀ (h.pos x hx)] at h2
  rw [(hd x hx).deriv]
  refine mul_nonneg ?_ (Real.rpow_nonneg h1.le _)
  nlinarith [neg_abs_le (deriv g x)]

/-- If `g` falls with an order of at least `γ`, then `g t^γ` decreases. -/
theorem anti_pow (h : Nice g T) (hT : IsOpen T) (hc : T.OrdConnected) (h0 : ∀ x ∈ T, 0 < x)
    (hs : ∀ x ∈ T, deriv g x < 0) (hθ : ∀ x ∈ T, γ ≤ x * |deriv g x| / g x) :
    AntitoneOn (fun x => g x * x ^ γ) T := by
  have hd := fun x hx => hasDerivAt_pow (γ := γ) h hT h0 (x := x) hx
  refine antitoneOn_of_deriv_nonpos hc.convex
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
  have hx := interior_subset hx
  have h1 := h0 x hx
  have h2 := hθ x hx
  rw [le_div_iff₀ (h.pos x hx), abs_of_neg (hs x hx)] at h2
  rw [(hd x hx).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg h1.le _)

theorem not_int (hl : l = atTop ∨ l = 𝓝[>] 0) (hc : 0 < c) (h : ∀ᶠ x in l, 0 < x ∧ c ≤ x * g x) :
    ¬IntegrableAtFilter g l := by
  have key (t : ℝ → ℝ) (ht : ∀ x, 0 < x → t x = x) (he : IsEnd l t) : ¬IntegrableAtFilter g l := by
    refine he.not_integrable hc (h.mono fun x hx => ?_)
    rw [ht x hx.1]
    exact hx.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hx.1.le)
  rcases hl with rfl | rfl
  · exact key _ (fun x hx => abs_of_pos hx) (.inl ⟨.inl rfl, rfl⟩)
  · exact key (fun x => |x - 0|) (fun x hx => by simp [abs_of_pos hx]) (.inr ⟨0, .inl rfl, rfl⟩)

/-- Near a point. -/
theorem pow_zero_end (h : Nice g (Ioo 0 b)) (hb : 0 < b) (hi : IntegrableAtFilter g (𝓝[>] 0))
    (hL : Tendsto (fun x => ((x * |deriv g x| / g x : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L))
    (hc : ¬(L = 1 ∧ Tendsto g (𝓝[>] 0) atTop)) :
    ∃ C γ : ℝ, γ < 1 ∧ ∀ᶠ x in 𝓝[>] 0, g x ≤ C * x ^ (-γ) := by
  have bdd {M : ℝ} (hM : ∀ᶠ x in 𝓝[>] 0, g x ≤ M) :
      ∃ C γ : ℝ, γ < 1 ∧ ∀ᶠ x in 𝓝[>] 0, g x ≤ C * x ^ (-γ) :=
    ⟨M, 0, one_pos, by simpa using hM⟩
  have hb2 : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
  rcases h.sign isOpen_Ioo ordConnected_Ioo with hs | hs
  · have hm : MonotoneOn g (Ioo 0 b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) h.smooth.continuousOn
        (by rw [interior_Ioo]; exact h.smooth.differentiableOn one_ne_zero) fun x hx => ?_
      exact (hs x (interior_subset hx)).le
    refine bdd (M := g (b / 2)) ?_
    filter_upwards [Ioo_mem_nhdsGT hb2.1] with x hx
    exact hm ⟨hx.1, hx.2.trans hb2.2⟩ hb2 hx.2.le
  have hm : AntitoneOn g (Ioo 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) h.smooth.continuousOn
      (by rw [interior_Ioo]; exact h.smooth.differentiableOn one_ne_zero) fun x hx => ?_
    exact (hs x (interior_subset hx)).le
  rcases lt_or_ge L 1 with h1 | h1
  · obtain ⟨γ, h2, h3⟩ := EReal.lt_iff_exists_real_btwn.1 h1
    obtain ⟨d, hd, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hL.eventually_lt_const h2).and
      (Ioo_mem_nhdsGT hb))
    have hd0 : (0 : ℝ) < d := hd
    have hm := mono_pow (h.mono fun x hx => (h4 hx).2) isOpen_Ioo ordConnected_Ioo
      (fun x hx => hx.1) fun x hx => (EReal.coe_lt_coe_iff.1 (h4 hx).1).le
    have hd2 : d / 2 ∈ Ioo 0 d := ⟨by linarith, by linarith⟩
    refine ⟨g (d / 2) * (d / 2) ^ γ, γ, by exact_mod_cast h3, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hd2.1] with x hx
    rw [Real.rpow_neg hx.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx.1 _)]
    exact hm ⟨hx.1, hx.2.trans hd2.2⟩ hd2 hx.2.le
  by_cases hM : ∃ M, ∀ x ∈ Ioo 0 b, g x ≤ M
  · obtain ⟨M, hM⟩ := hM
    exact bdd (M := M) (by filter_upwards [Ioo_mem_nhdsGT hb] with x hx using hM x hx)
  push Not at hM
  have ht : Tendsto g (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨y, hy, hy'⟩ := hM M
    filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
    exact hy'.le.trans (hm ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2.le)
  have h2 : 1 < L := lt_of_le_of_ne h1 fun e => hc ⟨e.symm, ht⟩
  exfalso
  obtain ⟨d, hd, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hL.eventually_const_lt h2).and
    (Ioo_mem_nhdsGT hb))
  have hd0 : (0 : ℝ) < d := hd
  have hm := anti_pow (γ := 1) (h.mono fun x hx => (h4 hx).2) isOpen_Ioo ordConnected_Ioo
    (fun x hx => hx.1) (fun x hx => hs x (h4 hx).2) fun x hx => by
      have := (h4 hx).1
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at this
      exact this.le
  have hd2 : d / 2 ∈ Ioo 0 d := ⟨by linarith, by linarith⟩
  refine not_int (.inr rfl) (mul_pos hd2.1 (h.pos _ (h4 hd2).2)) ?_ hi
  filter_upwards [Ioo_mem_nhdsGT hd2.1] with x hx
  have := hm ⟨hx.1, hx.2.trans hd2.2⟩ hd2 hx.2.le
  simp only [Real.rpow_one] at this
  exact ⟨hx.1, by linarith⟩

/-- Near infinity. -/
theorem pow_top_end (h : Nice g (Ioi b)) (hb : 0 ≤ b) (hi : IntegrableAtFilter g atTop)
    (hL : Tendsto (fun x => ((x * |deriv g x| / g x : ℝ) : EReal)) atTop (𝓝 L)) (hc : L ≠ 1) :
    ∃ C γ : ℝ, 1 < γ ∧ ∀ᶠ x in atTop, g x ≤ C * x ^ (-γ) := by
  -- `t g ≥ c` is impossible
  have no (hm : ∃ d, b < d ∧ MonotoneOn (fun x => x * g x) (Ici d)) : False := by
    obtain ⟨d, hd, hm⟩ := hm
    refine not_int (.inl rfl) (mul_pos (hb.trans_lt hd) (h.pos d hd)) ?_ hi
    filter_upwards [eventually_ge_atTop d] with x hx
    exact ⟨(hb.trans_lt hd).trans_le hx, hm self_mem_Ici hx hx⟩
  rcases h.sign isOpen_Ioi ordConnected_Ioi with hs | hs
  · have hm : MonotoneOn g (Ioi b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi _) h.smooth.continuousOn
        (by rw [interior_Ioi]; exact h.smooth.differentiableOn one_ne_zero) fun x hx => ?_
      exact (hs x (interior_subset hx)).le
    refine (no ⟨b + 1, by linarith, fun x hx y hy hxy => ?_⟩).elim
    have hx' : b < x := by linarith [mem_Ici.1 hx]
    exact mul_le_mul hxy (hm hx' (hx'.trans_le hxy) hxy) (h.pos x hx').le (hb.trans (hx'.le.trans hxy))
  rcases lt_or_ge L 1 with h1 | h1
  · obtain ⟨d, h2⟩ := eventually_atTop.1 (hL.eventually_lt_const h1)
    have hsub : Ioi (max b d) ⊆ Ioi b := Ioi_subset_Ioi (le_max_left _ _)
    have hm := mono_pow (γ := 1) (h.mono hsub) isOpen_Ioi ordConnected_Ioi
      (fun x hx => hb.trans_lt (hsub hx)) fun x hx => by
        have := h2 x ((le_max_right _ _).trans (le_of_lt hx))
        rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at this
        exact this.le
    refine (no ⟨max b d + 1, by linarith [le_max_left b d], fun x hx y hy hxy => ?_⟩).elim
    have hx' : max b d < x := by linarith [mem_Ici.1 hx]
    have := hm hx' (hx'.trans_le hxy) hxy
    simp only [Real.rpow_one] at this
    simp only; linarith
  obtain ⟨γ, h2, h3⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_of_le_of_ne h1 hc.symm)
  obtain ⟨d, h4⟩ := eventually_atTop.1 (hL.eventually_const_lt h3)
  have hsub : Ioi (max b d) ⊆ Ioi b := Ioi_subset_Ioi (le_max_left _ _)
  have hm := anti_pow (h.mono hsub) isOpen_Ioi ordConnected_Ioi
    (fun x hx => hb.trans_lt (hsub hx)) (fun x hx => hs x (hsub hx)) fun x hx =>
      (EReal.coe_lt_coe_iff.1 (h4 x ((le_max_right _ _).trans (le_of_lt hx)))).le
  have hd : max b d + 1 ∈ Ioi (max b d) := by simp
  refine ⟨g (max b d + 1) * (max b d + 1) ^ γ, γ, by exact_mod_cast h2, ?_⟩
  filter_upwards [eventually_ge_atTop (max b d + 1)] with x hx
  have hx1 : max b d < x := hd.trans_le hx
  have hx0 : 0 < x := hb.trans_lt (hsub hx1)
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)]
  exact hm hd hx1 hx

end TameBins.Zone.Calc
