module

public import TameBins.TotalLow
import Mathlib.Tactic

/-!
# The formula at an end of index one

`ρ k` has a mean value at 0: `∫_0^t ρ k = c t (1 + o(1))` (`mean_near`). Let `H` be the distance times
`f` at the point `u` of an arm, and `P t = ∫_0^t ρ k`. The derivative of `u * P (n H u)` is
`P (n H) - n ψ q ρ k (n H)` with `q → 1`. So the integral of the formula beyond a place `V` is
`c n ∫_V ψ`, up to a small part and a multiple of `V`, and `V` is small as well (`arm_sparse`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {e : End} {k n : ℕ} {a c t u V ε η : ℝ} {v : ℕ → ℝ}

/-- The limit of the mean values of `ρ k` at 0. -/
def near (k : ℕ) : ℝ := √(Real.exp 1) / 2 * if k = 0 then 1 else sparse k

/-- The integral of `ρ k` from 0. -/
def prim (ρ : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, ρ k s

theorem int_prim (hρ : IsProfile ρ) (k : ℕ) (ht : 0 ≤ t) :
    IntervalIntegrable (ρ k) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine (integrableOn_const (C := (1 : ℝ)) (by simp) (by simp)).mono'
    (((hρ.cont k).mono fun s (hs : s ∈ Ioc 0 t) => hs.1).aestronglyMeasurable
      measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (hρ.mem k s hs.1).1]; exact (hρ.mem k s hs.1).2

theorem prim_nonneg (hρ : IsProfile ρ) (k : ℕ) (ht : 0 ≤ t) : 0 ≤ prim ρ k t := by
  rw [prim, intervalIntegral.integral_of_le ht]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs => (hρ.mem k s hs.1).1

theorem prim_le (hρ : IsProfile ρ) (k : ℕ) (ht : 0 ≤ t) : prim ρ k t ≤ t := by
  have h1 : prim ρ k t ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) := by
    rw [prim, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      (int_prim hρ k ht)) (integrableOn_const (by simp) (by simp)) measurableSet_Ioc
      fun s hs => (hρ.mem k s hs.1).2
  simpa using h1

theorem hasDerivAt_prim (hρ : IsProfile ρ) (k : ℕ) (ht : 0 < t) :
    HasDerivAt (prim ρ k) (ρ k t) t :=
  intervalIntegral.integral_hasDerivAt_right (int_prim hρ k ht.le)
    ((hρ.cont k).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    ((hρ.cont k).continuousAt (Ioi_mem_nhds ht))

/-- **The mean values at 0.** -/
theorem mean_near (hρ : IsProfile ρ) (k : ℕ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ, |prim ρ k t - near k * t| ≤ η * t := by
  obtain ⟨c, hc⟩ : ∃ c, c = near k := ⟨_, rfl⟩
  have h1 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ∈ Ioo (0 : ℝ) (1 / 2) ∧ (c + κ) / (1 - κ) < c + η ∧
      c - η < (c - κ) * (1 - κ) := by
    refine (show ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ∈ Ioo (0 : ℝ) (1 / 2) from
      Ioo_mem_nhdsGT (by norm_num)).and ((Tendsto.eventually_lt_const (v := c)
        (by linarith) ?_).and (Tendsto.eventually_const_lt (v := c) (by linarith) ?_))
    · have : ContinuousAt (fun κ : ℝ => (c + κ) / (1 - κ)) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · have : ContinuousAt (fun κ : ℝ => (c - κ) * (1 - κ)) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨κ, hκ, hκ1, hκ2⟩ := h1.exists
  have h0 : 0 < 1 - κ := by linarith [hκ.2]
  have hκ0 := hκ.1
  have hs := (hρ.small k κ hκ).eventually (Metric.closedBall_mem_nhds _ hκ0)
  rw [← near, ← hc] at hs
  obtain ⟨δ, hδ, hcell⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hs
  replace hδ : 0 < δ := hδ
  have two : ∀ t ∈ Ioc 0 δ, (∫ s in (1 - κ) * t..t, ρ k s) ≤ (c + η) * (κ * t) ∧
      (c - η) * (κ * t) ≤ ∫ s in (1 - κ) * t..t, ρ k s := by
    intro t ht
    have ht0 := ht.1
    have h2 := hcell ht
    rw [mem_ofPred_eq, Real.dist_eq] at h2
    set b := (1 - κ) * t with hb
    have hb0 : 0 < b := mul_pos h0 ht0
    have hbt : b ≤ t := by rw [hb]; nlinarith
    have hpos : ∀ s ∈ Icc b t, 0 < s := fun s hs => hb0.trans_le hs.1
    have iρ : IntervalIntegrable (ρ k) volume b t := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hbt]; exact (hρ.cont k).mono hpos)
    have cw : ContinuousOn (fun s : ℝ => s ^ (-(20 / 21) : ℝ)) (Icc b t) :=
      continuousOn_id.rpow_const fun s hs => .inl (hpos s hs).ne'
    have iw : IntervalIntegrable (fun s : ℝ => s ^ (-(20 / 21) : ℝ)) volume b t :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hbt])
    have iρw : IntervalIntegrable (fun s : ℝ => ρ k s * s ^ (-(20 / 21) : ℝ)) volume b t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hbt]; exact ((hρ.cont k).mono hpos).mul cw)
    set m := t ^ (-(20 / 21) : ℝ)
    have hm : 0 < m := Real.rpow_pos_of_pos ht0 _
    have key : ∀ s ∈ Icc b t, m ≤ s ^ (-(20 / 21) : ℝ) ∧
        (1 - κ) * s ^ (-(20 / 21) : ℝ) ≤ m := fun s hs => by
      refine ⟨Real.rpow_le_rpow_of_nonpos (hpos s hs) hs.2 (by norm_num), ?_⟩
      have h3 := Real.rpow_le_rpow_of_nonpos hb0 hs.1 (show (-(20 / 21) : ℝ) ≤ 0 by norm_num)
      refine (mul_le_mul_of_nonneg_left h3 h0.le).trans ?_
      rw [hb, Real.mul_rpow h0.le ht0.le, ← mul_assoc]
      refine mul_le_of_le_one_left hm.le ?_
      nth_rewrite 1 [← Real.rpow_one (1 - κ)]
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_one h0.le (by linarith) (by norm_num)
    set W := ∫ s in b..t, s ^ (-(20 / 21) : ℝ)
    set R := ∫ s in b..t, ρ k s * s ^ (-(20 / 21) : ℝ)
    set I := ∫ s in b..t, ρ k s
    have hlen : t - b = κ * t := by rw [hb]; ring
    have w1 : m * (κ * t) ≤ W := by
      have := intervalIntegral.integral_mono_on hbt (by simp) iw fun s hs => (key s hs).1
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
      linarith
    have w2 : (1 - κ) * W ≤ m * (κ * t) := by
      have := intervalIntegral.integral_mono_on hbt (iw.const_mul (1 - κ)) (by simp)
        fun s hs => (key s hs).2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        hlen] at this
      linarith
    have r1 : m * I ≤ R := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hbt (iρ.const_mul _) iρw fun s hs => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (key s hs).1 (hρ.mem k s (hpos s hs)).1
    have r2 : (1 - κ) * R ≤ m * I := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hbt (iρw.const_mul _) (iρ.const_mul _)
        fun s hs => ?_
      rw [mul_left_comm, mul_comm m]
      exact mul_le_mul_of_nonneg_left (key s hs).2 (hρ.mem k s (hpos s hs)).1
    have hκt : 0 < κ * t := mul_pos hκ0 ht0
    have hW : 0 < W := (mul_pos hm hκt).trans_le w1
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hbt fun s hs =>
      (hρ.mem k s (hpos s hs)).1
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    have h5 : R ≤ (c + κ) * W := by rw [← div_le_iff₀ hW]; linarith
    have h6 : (c - κ) * W ≤ R := by rw [← le_div_iff₀ hW]; linarith
    have hcκ : 0 ≤ c + κ := by
      by_contra! h7
      have := mul_neg_of_neg_of_pos h7 hW
      have := mul_nonneg hm.le hI0
      linarith
    constructor
    · refine le_of_mul_le_mul_left ?_ hm
      rw [div_lt_iff₀ h0] at hκ1
      have h7 : (c + κ) * W ≤ (c + η) * ((1 - κ) * W) := by nlinarith
      have h8 : 0 ≤ c + η := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left w2 h8]
    · rcases le_or_gt (c - κ) 0 with h7 | h7
      · have : c - η ≤ 0 := hκ2.le.trans (mul_nonpos_of_nonpos_of_nonneg h7 h0.le)
        exact (mul_nonpos_of_nonpos_of_nonneg this hκt.le).trans hI0
      · refine le_of_mul_le_mul_left ?_ hm
        have h8 := mul_le_mul_of_nonneg_left w1 (mul_pos h7 h0).le
        have h9 := mul_le_mul_of_nonneg_left h6 h0.le
        have h10 := mul_le_mul_of_nonneg_right hκ2.le (mul_pos hm hκt).le
        nlinarith
  have hκ' : κ ∈ Ioo (0 : ℝ) 1 := ⟨hκ0, by linarith [hκ.2]⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hi := int_prim hρ k ht.1.le
  have hi' : ∀ s ∈ Ioc 0 t, IntervalIntegrable (ρ k) volume ((1 - κ) * s) s := fun s hs => by
    refine (int_prim hρ k hs.1.le).mono_set ?_
    rw [uIcc_of_le (by nlinarith [hs.1]), uIcc_of_le hs.1.le]
    exact Icc_subset_Icc_left (mul_pos h0 hs.1).le
  have sub : ∀ s ∈ Ioc 0 t, s ∈ Ioc 0 δ := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have up := Laws.telescope (g := fun s => ρ k s - (c + η)) hκ' ht.1 (hi.sub (by simp))
    fun s hs => by
      rw [intervalIntegral.integral_sub (hi' s hs) (by simp), intervalIntegral.integral_const,
        smul_eq_mul]
      linarith [(two s (sub s hs)).1]
  have lo := Laws.telescope (g := fun s => (c - η) - ρ k s) hκ' ht.1 (IntervalIntegrable.sub
    (by simp) hi) fun s hs => by
      rw [intervalIntegral.integral_sub (by simp) (hi' s hs), intervalIntegral.integral_const,
        smul_eq_mul]
      linarith [(two s (sub s hs)).2]
  rw [intervalIntegral.integral_sub hi (by simp), intervalIntegral.integral_const, smul_eq_mul]
    at up
  rw [intervalIntegral.integral_sub (by simp) hi, intervalIntegral.integral_const, smul_eq_mul]
    at lo
  rw [prim, ← hc, abs_le]
  constructor <;> linarith

end TameBins.Total
