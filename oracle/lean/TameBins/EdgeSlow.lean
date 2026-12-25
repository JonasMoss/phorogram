module

public import TameBins.EdgeMove
public import TameBins.ArmThin
import Mathlib.Tactic

/-!
# Critical ends in the coordinate `t`

`slowEnd : SlowEnd`: near a critical end `f` falls in the distance `t`, and its order is in
`[7/8, 9/8]`, so `t^(7/8) f` falls and `t^(9/8) f` rises. `tipExists : TipExists`: `f` falls, so the
mass between 0 and `t` is at most doubled if `t` is doubled, and it passes `(B log n)²` in steps
of a factor of at most 2.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge
open Rest (End CurvedEnd arm_small)
open Zone (Critical deep pt)
open Zone.Calc (base side near pt_eq abs_side near_cases near_pos tendsto_near eventually_times
  mono_pow anti_pow not_int nice_near)
open Exhaust (Nice)

variable {f g : ℝ → ℝ} {e : End} {J : ℤ} {k : Kind} {x y : ℝ} {n : ℕ}

namespace Ends

theorem exists_open {l : Filter ℝ} (hl : l = atTop ∨ l = 𝓝[>] 0) {P : ℝ → Prop} (h : ∀ᶠ t in l, P t) :
    ∃ W, IsOpen W ∧ W.OrdConnected ∧ W ∈ l ∧ ∀ t ∈ W, P t := by
  rcases hl with rfl | rfl
  · obtain ⟨b, hb⟩ := eventually_atTop.1 h
    exact ⟨Ioi b, isOpen_Ioi, ordConnected_Ioi, Ioi_mem_atTop b, fun t ht => hb t (le_of_lt ht)⟩
  · obtain ⟨b, hb, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    exact ⟨Ioo 0 b, isOpen_Ioo, ordConnected_Ioo, Ioo_mem_nhdsGT hb, fun t ht => h1 ht⟩

/-- A function that is integrable or that tends to infinity at 0 does not rise in `t`. -/
theorem falls {l : Filter ℝ} {W : Set ℝ} (hW : W ∈ l) (hp : ∀ t ∈ W, 0 < g t)
    (hm : MonotoneOn g W) (h : l = atTop ∧ Integrable g ∨ l = 𝓝[>] 0 ∧ Tendsto g l atTop) : False := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hW
    refine not_int (.inl rfl) (hp a ha) ?_ (h.integrableAtFilter atTop)
    filter_upwards [hW, eventually_ge_atTop a, eventually_ge_atTop 1] with x h1 h2 h3
    have := hm ha h1 h2
    exact ⟨by linarith, by nlinarith [hp x h1]⟩
  · obtain ⟨a, ha, ha0⟩ := Filter.nonempty_of_mem ((inter_mem hW self_mem_nhdsWithin))
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := (((h.eventually_gt_atTop (g a)).and hW).and
      (Ioo_mem_nhdsGT ha0)).exists
    exact absurd (hm h2 ha h3.2.le) (not_le.2 h1)

end Ends
open Ends

/-- **The density in the coordinate `t`.** -/
theorem slowEnd : SlowEnd := by
  intro f e hf he hc ε hε
  set g : ℝ → ℝ := fun t => f (pt t e)
  have hgv : g = Exhaust.view f (base e) (side e) := funext fun t => by
    simp only [g, Exhaust.view, pt_eq]
  have hg : Density g := (armMove f univ e 0 0 hf
    ⟨isClosed_univ, ordConnected_univ, fun _ h => (h trivial).elim⟩).1
  obtain ⟨U, hU, -, -, hn, -⟩ := nice_near he
  have hL := EReal.tendsto_coe.2 hc.1
  rw [Zone.Calc.dist_eq] at hL
  have hv := EReal.tendsto_coe.1
    (Exhaust.order_view (tendsto_near e) (near_pos e) (abs_side e) hL)
  have hnv := hn.view (z := base e) (abs_side e)
  rw [← hgv] at hv hnv
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_open (near_cases e) (((near_pos e).and
    ((tendsto_near e).eventually hU)).and (hv.eventually (Icc_mem_nhds (a := 7 / 8) (b := 9 / 8)
      (by norm_num) (by norm_num))))
  have hN : Nice g W := hnv.mono fun t ht => (w4 t ht).1.2
  have h0 : ∀ t ∈ W, 0 < t := fun t ht => (w4 t ht).1.1
  have hs : ∀ t ∈ W, deriv g t < 0 := by
    refine (hN.sign w1 w2).resolve_left fun h => falls w3 hN.pos ?_ ?_
    · refine monotoneOn_of_deriv_nonneg w2.convex hN.smooth.continuousOn
        (by rw [w1.interior_eq]; exact hN.smooth.differentiableOn one_ne_zero) fun x hx => ?_
      exact (h x (interior_subset hx)).le
    · have h2 := hc.2
      have h3 := tendsto_near e
      cases e with
      | top => exact .inl ⟨rfl, hg.integrable⟩
      | bot => exact .inl ⟨rfl, hg.integrable⟩
      | right z => exact .inr ⟨rfl, by rw [hgv]; exact h2.comp h3⟩
      | left z => exact .inr ⟨rfl, by rw [hgv]; exact h2.comp h3⟩
  have r1 := mono_pow (γ := 9 / 8) hN w1 w2 h0 fun t ht => (w4 t ht).2.2
  have r2 := anti_pow (γ := 7 / 8) hN w1 w2 h0 hs fun t ht => (w4 t ht).2.1
  have hsm : ∀ᶠ J in deep e, (law g).real ((kind e).arm J) ≤ ε := by
    have k1 := (Zone.tendsto_pt .top).eventually (arm_small hg .top hε)
    have k2 := (Zone.tendsto_pt (.right 0)).eventually (arm_small hg (.right 0) hε)
    simp only [pt, End.arm, zero_add] at k1 k2
    cases e
    exacts [k1, k1, k2, k2]
  filter_upwards [eventually_times e (show ∀ᶠ t in near e, t ∈ W from w3), hsm] with J hJ h4
  refine ⟨?_, h4⟩
  have key : ∀ x ∈ (kind e).arm J, 0 < x → x ∈ W := fun x hx hx0 => hJ x (by
    cases e
    exacts [hx, hx, ⟨hx0, hx.2⟩, ⟨hx0, hx.2⟩])
  have p (J : ℤ) : (0 : ℝ) < 2 ^ J := by positivity
  refine ⟨fun x hx => ?_, ?_, fun x hx hx0 => hN.pos x (key x hx hx0), fun x hx y hy hx0 hxy => ?_,
    fun x hx y hy hx0 hxy => ?_⟩
  · cases e
    exacts [(p J).le.trans hx, (p J).le.trans hx, hx.1, hx.1]
  · cases e
    exacts [ordConnected_Ici, ordConnected_Ici, ordConnected_Icc, ordConnected_Icc]
  · exact r2 (key x hx hx0) (key y hy (hx0.trans_le hxy)) hxy
  · exact r1 (key x hx hx0) (key y hy (hx0.trans_le hxy)) hxy

/-! ### The tip -/

theorem Slow.anti {I : Set ℝ} (h : Slow f I) (hx : x ∈ I) (hy : y ∈ I) (h0 : 0 < x) (hxy : x ≤ y) :
    f y ≤ f x := by
  have h1 := h.fall x hx y hy h0 hxy
  have h2 : x ^ (7 / 8 : ℝ) ≤ y ^ (7 / 8 : ℝ) := Real.rpow_le_rpow h0.le hxy (by norm_num)
  have h3 : 0 < x ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos h0 _
  have h4 := h.pos y hy (h0.trans_le hxy)
  by_contra! h5
  nlinarith

/-- The mass is at most doubled if `t` is doubled. -/
theorem mass_double (hf : Density f) {b : ℝ} (hs : Slow f (Icc 0 b)) (hx : 0 ≤ x) (hb : 2 * x ≤ b)
    (n : ℕ) : mass f n (2 * x) ≤ 2 * mass f n x := by
  have h1 : ∫ t in (0:ℝ)..2 * x, f t = 2 * ∫ t in (0:ℝ)..x, f (2 * t) := by
    rw [intervalIntegral.integral_comp_mul_left _ two_ne_zero, smul_eq_mul]; simp
  have h2 : ∫ t in (0:ℝ)..x, f (2 * t) ≤ ∫ t in (0:ℝ)..x, f t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hx
      ((hf.integrable.comp_mul_left' two_ne_zero).intervalIntegrable)
      hf.integrable.intervalIntegrable fun t ht => ?_
    exact hs.anti ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
      (by linarith [ht.1])
  unfold mass
  rw [h1]
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **There is a place for the cut.** -/
theorem tipExists : TipExists := by
  intro B k J f hB hf hs
  have p (J : ℤ) : (0 : ℝ) < 2 ^ J := by positivity
  cases k with
  | tail =>
    refine Eventually.of_forall fun n => ?_
    have hη : (0:ℝ) < 4 / (n + 1) := by positivity
    obtain ⟨i, h1, h2⟩ := (((Zone.tendsto_pt .top).eventually (arm_small hf .top hη)).and
      (eventually_gt_atTop J)).exists
    refine ⟨i, h2, ?_⟩
    have := hf.prob
    have h3 : (law f).real (Ioi (2 ^ i)) ≤ 4 / (n + 1) :=
      (measureReal_mono Ioi_subset_Ici_self).trans h1
    calc n * (law f).real (Ioi (2 ^ i)) ≤ n * (4 / (n + 1)) := by gcongr
      _ ≤ 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  | pole =>
    set c := ∫ t in (0:ℝ)..2 ^ (J - 2), f t
    have hle : (2:ℝ) ^ (J - 2) ≤ 2 ^ J := zpow_le_zpow_right₀ one_le_two (by omega)
    have hc : 0 < c := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
        (fun t ht => ?_) (p _)
      exact hs.pos t ⟨ht.1.le, ht.2.le.trans hle⟩ ht.1
    have hlim : Tendsto (fun n : ℕ => (B * Real.log n) ^ 2 / n) atTop (𝓝 0) := by
      have h1 := ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (B ^ 2)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      simp only [Function.comp, id]; ring
    filter_upwards [hlim.eventually_lt_const hc, eventually_gt_atTop 1] with n h1 hn
    have hn0 : (0:ℝ) < n := by positivity
    set Λ := (B * Real.log n) ^ 2
    have hΛ : 0 < Λ := by
      have := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
      positivity
    rw [div_lt_iff₀ hn0] at h1
    -- the last power of 2 below the level
    have hex : ∃ i : ℤ, mass f n (2 ^ i) < Λ := by
      have h2 : Tendsto (fun J : ℤ => (2 : ℝ) ^ J) atBot (𝓝 0) := by
        have := Zone.tendsto_pt (.right 0)
        simp only [pt, zero_add] at this
        exact this.mono_right nhdsWithin_le_nhds
      have h3 : Continuous (mass f n) :=
        continuous_const.mul (intervalIntegral.continuous_primitive
          (fun _ _ => hf.integrable.intervalIntegrable) 0)
      have h4 := (h3.tendsto 0).comp h2
      have h5 : mass f n 0 = 0 := by simp [mass]
      rw [h5] at h4
      exact (h4.eventually_lt_const hΛ).exists
    have hbd : ∀ i : ℤ, mass f n (2 ^ i) < Λ → i ≤ J - 3 := by
      intro i hi
      by_contra! h
      have h2 : mass f n (2 ^ (J - 2)) ≤ mass f n (2 ^ i) := by
        unfold mass
        refine mul_le_mul_of_nonneg_left ?_ hn0.le
        refine intervalIntegral.integral_mono_interval le_rfl (p _).le
          (zpow_le_zpow_right₀ one_le_two (by omega)) (ae_of_all _ hf.nonneg)
          hf.integrable.intervalIntegrable
      have h3 : mass f n (2 ^ (J - 2)) = c * n := by simp only [mass, c]; ring
      linarith
    obtain ⟨i, h2, h3⟩ := Int.exists_greatest_of_bdd ⟨J - 3, hbd⟩ hex
    have h4 := hbd i h2
    have h5 : (2:ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [zpow_add₀ two_ne_zero]; ring
    have h6 : (2:ℝ) ^ (i + 2) = 2 * 2 ^ (i + 1) := by
      rw [show i + 2 = i + 1 + 1 by ring, zpow_add₀ two_ne_zero]; ring
    have h7 : (2:ℝ) ^ (i + 2) ≤ 2 ^ J := zpow_le_zpow_right₀ one_le_two (by omega)
    refine ⟨i + 2, by omega, ?_, ?_⟩
    · rw [show i + 2 - 1 = i + 1 by ring]
      by_contra! h
      have := h3 _ h
      omega
    · have a1 := mass_double hf hs (p (i + 1)).le (h6 ▸ h7) n
      have a2 := mass_double hf hs (p i).le (by linarith [p (i + 1)]) n
      rw [h6]; rw [h5] at a1 ⊢
      linarith

end TameBins.Edge
