module

public import TameBins.TotalNear
import Mathlib.Tactic

/-!
# The formula on an arm of index one

`arm_sparse`: with `n ψ (v n) = 1`, the formula gives `near k * n ∫_{v n}^∞ ψ` bins on the arm, in
first order. The proof is an integration by parts, see `TotalNear`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {e : End} {k n : ℕ} {a c t u V ε η δ : ℝ} {v : ℕ → ℝ}

theorem near_nonneg (hρ : IsProfile ρ) (k : ℕ) : 0 ≤ near k := by
  by_contra! h
  obtain ⟨δ, hδ, h1⟩ := mean_near hρ k (show 0 < -near k / 2 by linarith)
  have h2 := (abs_le.1 (h1 δ ⟨hδ, le_rfl⟩)).2
  have h3 := prim_nonneg hρ k hδ.le
  nlinarith

/-- `- u H' / ψ` for `H = bend * ψ`. -/
theorem exists_slope (hf : Shape f) (h : Live f e) (hL : HasLim f e ((1 : ℝ) : EReal)) :
    ∃ q : ℝ → ℝ, Tendsto q atTop (𝓝 1) ∧ (∀ᶠ b in atTop, ContinuousOn q (Ici b)) ∧
      ∀ᶠ u in atTop, HasDerivAt (fun u => bend f e u * e.psi f u) (-(e.psi f u * q u / u)) u := by
  obtain ⟨c, hc, hgap⟩ := exists_gap hf h.1
  obtain ⟨-, a, ha, hn, hs⟩ := id h
  have hbend : ∀ᶠ u in atTop, bend f e u = 1 - c * Real.exp (-u) := by
    filter_upwards [hgap] with u hu
    rw [bend, hu, sub_div, div_self (Real.exp_pos _).ne']
    rcases e.rho with h2 | h2
    · rw [h2, one_mul, Real.exp_neg, div_eq_mul_inv]
    · rw [hc h2]; simp
  have hdrop : Tendsto (drop f e) atTop (𝓝 1) := EReal.tendsto_coe.1 hL
  refine ⟨fun u => (1 - c * Real.exp (-u)) * drop f e u - c * (u * Real.exp (-u)), ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun u : ℝ => 1 - c * Real.exp (-u)) atTop (𝓝 1) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c).const_sub 1
    have h2 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using (h1.mul hdrop).sub (h2.const_mul c)
  · filter_upwards [eventually_gt_atTop a] with b hb
    have h3 : ContinuousOn (deriv f) (e.arm a) := hn.continuousOn_deriv (e.isOpen_arm a)
    have h4 : MapsTo e.pt (Ici b) (e.arm a) := fun u hu => mem_image_of_mem _ (hb.trans_le hu)
    have h5 : ContinuousOn (fun u => f (e.pt u)) (Ici b) :=
      hn.smooth.continuousOn.comp e.continuous_pt.continuousOn h4
    have h6 : ContinuousOn (drop f e) (Ici b) := by
      change ContinuousOn (fun u => e.ρ * ((|e.pt u - e.z| * |deriv f (e.pt u)| / f (e.pt u) - 1) *
        u)) (Ici b)
      have h7 : ContinuousOn (fun u => |deriv f (e.pt u)|) (Ici b) :=
        (h3.comp e.continuous_pt.continuousOn h4).abs
      have h8 : ContinuousOn (fun u => |e.pt u - e.z|) (Ici b) :=
        (e.continuous_pt.sub continuous_const).abs.continuousOn
      exact continuousOn_const.mul ((((h8.mul h7).div h5 fun u hu =>
        (hn.pos _ (h4 hu)).ne').sub continuousOn_const).mul continuousOn_id)
    exact ((by fun_prop : Continuous fun u : ℝ => 1 - c * Real.exp (-u)).continuousOn.mul h6).sub
      (by fun_prop)
  · obtain ⟨b, hb⟩ := eventually_atTop.1 hbend
    have hbend' : ∀ᶠ u in atTop, ∀ᶠ w in 𝓝 u, bend f e w = 1 - c * Real.exp (-w) := by
      filter_upwards [eventually_gt_atTop b] with u hu
      filter_upwards [Ioi_mem_nhds hu] with w hw using hb w (le_of_lt hw)
    filter_upwards [hbend', eventually_gt_atTop a, eventually_gt_atTop 0]
      with u h1 h2 h3
    have h4 : HasDerivAt (fun u : ℝ => 1 - c * Real.exp (-u)) (c * Real.exp (-u)) u := by
      have := (((hasDerivAt_neg u).exp).const_mul c).const_sub 1
      exact this.congr_deriv (by ring)
    have h5 := h4.mul (hasDerivAt_psi hn hs h3 h2)
    refine (h5.congr_of_eventuallyEq ?_).congr_deriv (by field_simp; ring)
    filter_upwards [h1] with w hw
    simp only [Pi.mul_apply, hw]

/-- **The integral beyond a place**, for one `n`. -/
theorem beyond_near (hρ : IsProfile ρ) (hf : Density f) {q : ℝ → ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hV : 0 < V) (h0 : ∀ u ∈ Ici V, 0 < e.psi f u)
    (hq : ∀ u ∈ Ici V, HasDerivAt (fun u => bend f e u * e.psi f u) (-(e.psi f u * q u / u)) u)
    (hqc : ContinuousOn q (Ici V)) (hq1 : ∀ u ∈ Ici V, |q u - 1| ≤ η)
    (hb : ∀ u ∈ Ici V, |bend f e u - 1| ≤ η ∧ 1 / 2 ≤ bend f e u ∧ bend f e u ≤ 2)
    (hθ : ∀ u ∈ Ici V, |theta f e u ^ (1 / 3 : ℝ) - 1| ≤ η)
    (hP : ∀ u ∈ Ici V, |prim ρ k (n * (bend f e u * e.psi f u)) -
      near k * (n * (bend f e u * e.psi f u))| ≤ η * (n * (bend f e u * e.psi f u)))
    (hlim : Tendsto (fun u => u * e.psi f u) atTop (𝓝 0)) (hn : 0 < n)
    (hint : IntegrableOn (e.psi (dens ρ f n k)) (Ioi V)) :
    |(∫ u in Ioi V, e.psi (dens ρ f n k) u) - near k * (n * ∫ u in Ioi V, e.psi f u)| ≤
      (4 + near k) * η * (n * ∫ u in Ioi V, e.psi f u) + 2 * (V * (n * e.psi f V)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc0 := near_nonneg hρ k
  set c := near k
  set ψ := e.psi f
  set H : ℝ → ℝ := fun u => bend f e u * ψ u with hH
  have hHp : ∀ u ∈ Ici V, 0 < n * H u ∧ n * H u ≤ 2 * (n * ψ u) := fun u hu => by
    obtain ⟨-, h1, h2⟩ := hb u hu
    have h3 := h0 u hu
    refine ⟨mul_pos hn0 (mul_pos (by linarith) h3), ?_⟩
    have := mul_le_mul_of_nonneg_right h2 (mul_pos hn0 h3).le
    rw [hH]; linarith
  let g : ℝ → ℝ := fun u => prim ρ k (n * H u) - n * ψ u * q u * ρ k (n * H u)
  have hG : ∀ u ∈ Ici V, HasDerivAt (fun u => u * prim ρ k (n * H u)) (g u) u := fun u hu => by
    have hu0 : u ≠ 0 := (hV.trans_le hu).ne'
    have h1 := (hasDerivAt_prim hρ k (hHp u hu).1).comp u ((hq u hu).const_mul (n : ℝ))
    refine ((hasDerivAt_id u).mul h1).congr_deriv ?_
    simp only [g, id, Function.comp]; field_simp; ring
  have hψi : IntegrableOn ψ (Ioi V) := integrableOn_psi hf.integrable e measurableSet_Ioi
  have hψi' : IntegrableOn (fun u => n * ψ u) (Ioi V) := hψi.const_mul _
  have hHc : ContinuousOn H (Ici V) := fun u hu => (hq u hu).continuousAt.continuousWithinAt
  have hPc : ContinuousOn (fun u => prim ρ k (n * H u)) (Ici V) := fun u hu =>
    ((hasDerivAt_prim hρ k (hHp u hu).1).continuousAt.comp (f := fun u => n * H u)
      ((hq u hu).const_mul (n : ℝ)).continuousAt).continuousWithinAt
  have i1 : IntegrableOn (fun u => prim ρ k (n * H u)) (Ioi V) := by
    refine (hψi'.const_mul 2).mono' ((hPc.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h1 := hHp u (le_of_lt hu)
    rw [Real.norm_of_nonneg (prim_nonneg hρ k h1.1.le)]
    exact (prim_le hρ k h1.1.le).trans h1.2
  have hψm : Measurable ψ := by
    have h1 : Measurable fun u => Real.exp (e.ρ * u) := by fun_prop
    exact h1.mul (hf.meas.comp e.continuous_pt.measurable)
  have i2 : IntegrableOn (fun u => n * ψ u * q u * ρ k (n * H u)) (Ioi V) := by
    refine (hψi'.const_mul 2).mono' ?_ ?_
    · refine ((hψm.const_mul (n : ℝ)).aestronglyMeasurable.mul
        ((hqc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)).mul ?_
      exact ((hρ.cont k).comp ((continuousOn_const.mul hHc).mono Ioi_subset_Ici_self)
        fun u hu => (hHp u (le_of_lt hu)).1).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have h1 := hHp u (le_of_lt hu)
      have h2 := abs_le.1 (hq1 u (le_of_lt hu))
      have h3 := hρ.mem k _ h1.1
      have h4 := mul_pos hn0 (h0 u (le_of_lt hu))
      have h5 : 0 ≤ q u := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h4.le h5) h3.1)]
      calc _ ≤ n * ψ u * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h4.le)
            h3.2 h3.1 (by positivity)
        _ = _ := by ring
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto (hG V self_mem_Ici).continuousAt.continuousWithinAt
    (fun u hu => hG u (le_of_lt hu)) (i1.sub i2) (m := 0) (by
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun u => 2 * (n * (u * ψ u))) atTop (𝓝 0) by
        simpa using (hlim.const_mul (n : ℝ)).const_mul 2)
      all_goals
        filter_upwards [eventually_ge_atTop V] with u hu
        have h1 := hHp u hu
        have h2 := hV.trans_le hu
      · exact mul_nonneg h2.le (prim_nonneg hρ k h1.1.le)
      · have := mul_le_mul_of_nonneg_left ((prim_le hρ k h1.1.le).trans h1.2) h2.le
        linarith)
  have ftc' : (∫ u in Ioi V, prim ρ k (n * H u)) - ∫ u in Ioi V, n * ψ u * q u * ρ k (n * H u) =
      0 - V * prim ρ k (n * H V) := by rw [← integral_sub i1 i2]; exact ftc
  have hVp : 0 ≤ V * prim ρ k (n * H V) ∧ V * prim ρ k (n * H V) ≤ 2 * (V * (n * ψ V)) := by
    have h1 := hHp V self_mem_Ici
    refine ⟨mul_nonneg hV.le (prim_nonneg hρ k h1.1.le), ?_⟩
    have := mul_le_mul_of_nonneg_left ((prim_le hρ k h1.1.le).trans h1.2) hV.le
    linarith
  -- the two pointwise errors
  have e1 : |(∫ u in Ioi V, e.psi (dens ρ f n k) u) -
      ∫ u in Ioi V, n * ψ u * q u * ρ k (n * H u)| ≤ 2 * η * (n * ∫ u in Ioi V, ψ u) := by
    rw [← integral_sub hint i2, ← integral_const_mul, ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hψi'.const_mul (2 * η)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : u ∈ Ici V := le_of_lt hu
    have h1 := hρ.mem k _ (hHp u hu').1
    have h2 := mul_pos hn0 (h0 u hu')
    rw [psi_dens, Real.norm_eq_abs, show n * e.psi f u * ρ k (n * (bend f e u * e.psi f u)) *
      theta f e u ^ (1 / 3 : ℝ) - n * ψ u * q u * ρ k (n * H u) =
        n * ψ u * ρ k (n * H u) * ((theta f e u ^ (1 / 3 : ℝ) - 1) - (q u - 1)) by
          simp only [hH, ψ]; ring, abs_mul, abs_of_nonneg (mul_nonneg h2.le h1.1)]
    have h3 := (abs_sub (theta f e u ^ (1 / 3 : ℝ) - 1) (q u - 1)).trans
      (add_le_add (hθ u hu') (hq1 u hu'))
    calc _ ≤ n * ψ u * 1 * (η + η) := by gcongr; exact h1.2
      _ = _ := by ring
  have e2 : |(∫ u in Ioi V, prim ρ k (n * H u)) - c * (n * ∫ u in Ioi V, ψ u)| ≤
      (2 + c) * η * (n * ∫ u in Ioi V, ψ u) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub i1 (hψi'.const_mul c), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hψi'.const_mul ((2 + c) * η)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : u ∈ Ici V := le_of_lt hu
    have h2 := mul_pos hn0 (h0 u hu')
    have h3 := (hP u hu').trans (mul_le_mul_of_nonneg_left (hHp u hu').2 hη.le)
    have h4 : |c * (n * H u) - c * (n * ψ u)| ≤ c * η * (n * ψ u) := by
      rw [show c * (n * H u) - c * (n * ψ u) = c * (n * ψ u) * (bend f e u - 1) by
        simp only [hH]; ring, abs_mul, abs_of_nonneg (mul_nonneg hc0 h2.le)]
      calc _ ≤ c * (n * ψ u) * η := mul_le_mul_of_nonneg_left (hb u hu').1
            (mul_nonneg hc0 h2.le)
        _ = _ := by ring
    refine (abs_sub_le _ (c * (n * H u)) _).trans ((add_le_add h3 h4).trans (le_of_eq ?_))
    ring
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hVp.1, hVp.2]

/-- An end with limit one is slow. -/
theorem slow_of_lim (hf : Density f) (h : Live f e) (hL : HasLim f e ((1 : ℝ) : EReal)) :
    ∀ᶠ b in atTop, Slow (e.psi f) b := by
  obtain ⟨-, a, ha, hn, hs⟩ := h
  have hβ : ∀ β : ℝ, 1 < β → ((1 : ℝ) : EReal) < (β : EReal) := fun β => EReal.coe_lt_coe_iff.2
  have h2 : ((1 / 2 : ℝ) : EReal) < ((1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by norm_num)
  filter_upwards [rpow_antitone hn hs hL h2, rpow_monotone hn hs hL (hβ (5 / 4) (by norm_num)),
    eventually_gt_atTop a] with b h4 h5 h6
  refine ⟨ha.trans h6.le, fun u hu => mul_pos (Real.exp_pos _)
    (hn.pos _ (mem_image_of_mem _ (h6.trans_le hu))), fun u hu => ?_,
    integrableOn_psi hf.integrable e measurableSet_Ioi, h4, h5,
    fun β h8 => (rpow_monotone hn hs hL (hβ β h8)).exists⟩
  exact (hasDerivAt_psi hn hs (by linarith [show b ≤ u from hu])
    (h6.trans_le hu)).continuousAt.continuousWithinAt

theorem Slow.mul_lim {ψ : ℝ → ℝ} (h : Slow ψ a) : Tendsto (fun u => u * ψ u) atTop (𝓝 0) := by
  have h1 := Exhaust.tail_top ((integrable_indicator_iff measurableSet_Ioi).2 h.int)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop a] with u hu
    exact mul_nonneg (by linarith [h.one_le]) (h.pos u hu).le
  · filter_upwards [h.mass_ge one_pos, eventually_ge_atTop a] with u hu h2
    rw [div_one] at hu
    refine hu.trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_))
    exact (indicator_of_mem (h2.trans_lt hw) _).symm

/-- The integral of the formula up to a place `V` is at most a multiple of `V`. -/
theorem middle_le {C : ℝ} (hC : 0 ≤ C) (hs : Slow (e.psi f) a) (hV : a ≤ V)
    (h1 : n * e.psi f V ≤ 1)
    (hb : ∀ u ∈ Ici a, e.psi (dens ρ f n k) u ≤ C * (n * e.psi f u) ^ (2 / 3 : ℝ))
    (hint : IntegrableOn (e.psi (dens ρ f n k)) (Ioi a)) :
    ∫ u in Ioc a V, e.psi (dens ρ f n k) u ≤ 6 * C * V := by
  have ha : 0 < a := one_pos.trans_le hs.one_le
  have hV0 : 0 < V := ha.trans_le hV
  have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(5 / 6) : ℝ)) volume a V :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : ∫ u in Ioc a V, e.psi (dens ρ f n k) u ≤
      ∫ u in Ioc a V, C * V ^ (5 / 6 : ℝ) * u ^ (-(5 / 6) : ℝ) := by
    refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hV).1 hi).const_mul _) measurableSet_Ioc
      fun u hu => ?_
    have hu0 : 0 < u := ha.trans hu.1
    refine (hb u hu.1.le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h3 := mul_le_mul_of_nonneg_left (hs.mono (show u ∈ Ici a from hu.1.le) hV hu.2)
      (Nat.cast_nonneg (α := ℝ) n)
    have h4 : n * e.psi f u ≤ (V / u) ^ (5 / 4 : ℝ) := by
      rw [Real.div_rpow hV0.le hu0.le, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
      have h5 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hV0.le (5 / 4 : ℝ))
      simp only at h3
      linarith
    have h5 : 0 ≤ n * e.psi f u := mul_nonneg (Nat.cast_nonneg _) (hs.pos u hu.1.le).le
    refine (Real.rpow_le_rpow h5 h4 (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul (by positivity), Real.div_rpow hV0.le hu0.le, Real.rpow_neg hu0.le,
      div_eq_mul_inv]
    norm_num
  refine h2.trans ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hV, integral_rpow (.inl (by norm_num))]
  have h3 : V ^ (5 / 6 : ℝ) * V ^ (1 / 6 : ℝ) = V := by
    rw [← Real.rpow_add hV0]; norm_num
  have h4 : 0 ≤ a ^ (1 / 6 : ℝ) := by positivity
  rw [show (-(5 / 6) + 1 : ℝ) = 1 / 6 by norm_num]
  calc _ ≤ C * V ^ (5 / 6 : ℝ) * (V ^ (1 / 6 : ℝ) / (1 / 6)) := by gcongr; linarith
    _ = 6 * C * (V ^ (5 / 6 : ℝ) * V ^ (1 / 6 : ℝ)) := by ring
    _ = _ := by rw [h3]

/-- The places with `n ψ = δ` and `n ψ = 1` have about the same mass beyond them. -/
theorem beyond_swap {ψ : ℝ → ℝ} (hs : Slow ψ a) {v V : ℝ} (hv : a ≤ v) (hV : a ≤ V)
    (h1 : n * ψ v = 1) (h2 : n * ψ V = δ) (hδ : δ < 1) :
    0 ≤ (n * ∫ u in Ioi v, ψ u) - n * ∫ u in Ioi V, ψ u ∧
      (n * ∫ u in Ioi v, ψ u) - n * (∫ u in Ioi V, ψ u) ≤ V := by
  have hvV : v ≤ V := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (hs.antitone hV hv h.le) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hi : IntegrableOn ψ (Ioi v) := hs.int.mono_set (Ioi_subset_Ioi hv)
  rw [← Ioc_union_Ioi_eq_Ioi hvV, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hvV)), mul_add,
    add_sub_cancel_right]
  have hi' := hi.mono_set (show Ioc v V ⊆ Ioi v from Ioc_subset_Ioi_self)
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg measurableSet_Ioc fun u hu =>
      (hs.pos u (hv.trans hu.1.le)).le)
  · rw [← integral_const_mul]
    have h3 : ∫ u in Ioc v V, n * ψ u ≤ ∫ u in Ioc v V, (1 : ℝ) := by
      refine setIntegral_mono_on (hi'.const_mul _) (integrableOn_const (by simp) (by simp))
        measurableSet_Ioc fun u hu => ?_
      rw [← h1]
      exact mul_le_mul_of_nonneg_left (hs.antitone hv (hv.trans hu.1.le) hu.1.le)
        (Nat.cast_nonneg n)
    refine h3.trans ?_
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
      Real.volume_real_Ioc, smul_eq_mul, mul_one]
    exact max_le (by linarith [hs.one_le]) (by linarith [hs.one_le])

/-- **One end of index one.** -/
theorem arm_sparse (hρ : IsProfile ρ) (hf : Shape f) (h : Live f e)
    (hL : HasLim f e ((1 : ℝ) : EReal)) (hv : Level f e v) (k : ℕ) : ∀ᶠ a in atTop,
      Tendsto (fun n => (∫ u in Ioi a, e.psi (dens ρ f n k) u) / beyond (e.psi f) v n) atTop
        (𝓝 (near k)) := by
  have hd := hf.density
  obtain ⟨C, hC, hb⟩ := arm_bounds hρ hf
  obtain ⟨q, hq1, hqc, hqd⟩ := exists_slope hf h hL
  filter_upwards [hb e ⟨h, 1, le_rfl, by norm_num, hL⟩, slow_of_lim hd h hL, hqc] with a hb hs hqc
  have ha : 0 < a := one_pos.trans_le hs.one_le
  have hc0 := near_nonneg hρ k
  set c := near k
  have hv' : ∀ᶠ n : ℕ in atTop, a ≤ v n ∧ n * e.psi f (v n) = 1 := hv.isLevel a
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧
      (4 + c) * η + (2 + 6 * C + c) * η < ε := by
    have h1 : Tendsto (fun η : ℝ => (4 + c) * η + (2 + 6 * C + c) * η) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => (4 + c) * η + (2 + 6 * C + c) * η := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨η, h2, h3⟩ := ((h1.eventually_lt_const hε).and
      (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
    exact ⟨η, h3.1, h3.2, h2⟩
  obtain ⟨δ₀, hδ₀, hP⟩ := mean_near hρ k hη
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2 * δ ≤ δ₀ :=
    ⟨min (1 / 2) (δ₀ / 2), by positivity, (min_le_left _ _).trans_lt (by norm_num),
      by linarith [min_le_right (1 / 2) (δ₀ / 2)]⟩
  obtain ⟨V, hV⟩ := hs.exists_level hδ
  have near1 : ∀ {g : ℝ → ℝ}, Tendsto g atTop (𝓝 1) → ∀ᶠ u in atTop, |g u - 1| ≤ η := fun hg => by
    simpa [Real.dist_eq] using hg.eventually (Metric.closedBall_mem_nhds _ hη)
  have hθ1 : Tendsto (fun u => theta f e u ^ (1 / 3 : ℝ)) atTop (𝓝 1) := by
    simpa using (theta_lim hf h hL).rpow_const (p := 1 / 3) (.inl one_ne_zero)
  obtain ⟨b, hbb⟩ := eventually_atTop.1 ((near1 hq1).and ((near1 (bend_lim hf h.1)).and
    ((near1 hθ1).and hqd)))
  refine eventually_atTop.1 ?_ |>.imp fun N hN n hn => hN n hn.le
  filter_upwards [hv', hV, (hs.level_top hV).eventually_ge_atTop b, eventually_gt_atTop 0,
    hs.beyond_ge hV hδ hη] with n h1 h2 h3 h4 h5
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h4
  have hV0 : 0 < V n := ha.trans_le h2.1
  have hint := arm_integrable hρ hd (fun u hu n k => ((hb u hu).2 n k).1) n k
  have hsub : ∀ u ∈ Ici (V n), a ≤ u ∧ b ≤ u := fun u hu => ⟨h2.1.trans hu, h3.trans hu⟩
  have m1 := beyond_near hρ hd (V := V n) hη (by linarith) hV0
    (fun u hu => hs.pos u (hsub u hu).1) (fun u hu => (hbb u (hsub u hu).2).2.2.2)
    (hqc.mono (Ici_subset_Ici.2 h2.1)) (fun u hu => (hbb u (hsub u hu).2).1)
    (fun u hu => by
      have h6 := (hbb u (hsub u hu).2).2.1
      have h7 := abs_le.1 h6
      exact ⟨h6, by linarith, by linarith⟩)
    (fun u hu => (hbb u (hsub u hu).2).2.2.1) (fun u hu => by
      have h6 := abs_le.1 (hbb u (hsub u hu).2).2.1
      have h7 := hs.pos u (hsub u hu).1
      have h8 : n * e.psi f u ≤ δ := by
        rw [← h2.2]
        exact mul_le_mul_of_nonneg_left (hs.antitone h2.1 (hsub u hu).1 hu) hn.le
      refine hP _ ⟨mul_pos hn (mul_pos (by linarith) h7), ?_⟩
      have h9 := mul_le_mul_of_nonneg_right (show bend f e u ≤ 2 by linarith)
        (mul_pos hn h7).le
      linarith) (Slow.mul_lim hs) h4 (hint.mono_set (Ioi_subset_Ioi h2.1))
  have m2 := middle_le (n := n) (k := k) hC.le hs h2.1 (by linarith [h2.2])
    (fun u hu => ((hb u hu).2 n k).2) hint
  have m3 : 0 ≤ ∫ u in Ioc a (V n), e.psi (dens ρ f n k) u :=
    integral_nonneg fun u => psi_dens_nonneg hρ hd e n k u
  have m4 := beyond_swap hs h1.1 h2.1 h1.2 h2.2 hδ1
  have m5 : ∫ u in Ioi a, e.psi (dens ρ f n k) u = (∫ u in Ioc a (V n), e.psi (dens ρ f n k) u) +
      ∫ u in Ioi (V n), e.psi (dens ρ f n k) u := by
    rw [← Ioc_union_Ioi_eq_Ioi h2.1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi h2.1))]
  rw [beyond] at h5 ⊢
  set B := (n : ℝ) * ∫ u in Ioi (v n), e.psi f u
  set B' := (n : ℝ) * ∫ u in Ioi (V n), e.psi f u
  rw [h2.2] at m1
  have hB' : 0 < B' := by
    by_contra! h6
    have := mul_nonpos_of_nonneg_of_nonpos hη.le h6
    linarith
  have hBB : B' ≤ B := by linarith [m4.1]
  have hB : 0 < B := hB'.trans_le hBB
  have h6 : V n ≤ η * B := h5.trans (mul_le_mul_of_nonneg_left hBB hη.le)
  rw [m5, Real.dist_eq, div_sub' hB.ne', abs_div, abs_of_pos hB, div_lt_iff₀ hB]
  have h7 : c * (B - B') ≤ c * V n := mul_le_mul_of_nonneg_left m4.2 hc0
  have h7' : 0 ≤ c * (B - B') := mul_nonneg hc0 m4.1
  have h8 : V n * δ ≤ V n := mul_le_of_le_one_right hV0.le hδ1.le
  have h9 : (4 + c) * η * B' ≤ (4 + c) * η * B := mul_le_mul_of_nonneg_left hBB (by positivity)
  have h10 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 + 6 * C + c by positivity)
  have h11 := mul_lt_mul_of_pos_right hη2 hB
  have h12 : 0 ≤ C * V n := by positivity
  obtain ⟨m6, m7⟩ := abs_le.1 m1
  refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) h11 <;> nlinarith

end TameBins.Total
