module

public import PseudoRegular.RunFine
public import PseudoRegular.PathMean
import Mathlib.Tactic

/-! The Brownian run price on arbitrary real horizons. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ → ℝ} {s a b H : ℝ}

theorem pathMean_ge (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 < H) :
    (b*a)^(2/3:ℝ) * priceU (s/b) ≤ pathMean P W s a b H / H := by
  rw [le_div_iff₀ hH]
  refine ge_of_tendsto' (runRisk_factorial_tendsto hw hc hs hb hH.le) fun n => ?_
  have hm := Nat.factorial_pos (n+1)
  have hm' : (0:ℝ) < (n+1).factorial := by positivity
  simpa only [mul_div_cancel₀ _ hm'.ne'] using runRisk_ge hs ha hb (div_pos hH hm') hm

theorem pathMean_tendsto (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun H : ℝ => pathMean P W s a b H / H) atTop
      (𝓝 ((b*a)^(2/3:ℝ) * priceU (s/b))) := by
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with H hH
    exact hy.trans_le (pathMean_ge hw hc hs ha hb hH)
  obtain ⟨z,hz,hzy⟩ := exists_between hy
  obtain ⟨D,L,hD,hL,hN⟩ := runRisk_upper hs ha hb (sub_pos.mpr hz)
  filter_upwards [eventually_ge_atTop L] with H h
  have hH := hL.trans_le h
  obtain ⟨m,hm⟩ := exists_nat_gt (H/D)
  have hm' := (div_pos hH hD).trans hm
  have he : (m:ℝ)*(H/m) = H := mul_div_cancel₀ _ hm'.ne'
  have hd : H/m ≤ D := by
    rw [div_le_iff₀ hm',mul_comm]
    exact (div_lt_iff₀ hD).mp hm |>.le
  have hu := hN _ m (div_pos hH hm') hd (he.symm ▸ h : L ≤ m*(H/m))
  rw [he,add_sub_cancel] at hu
  exact lt_of_le_of_lt ((div_le_iff₀ hH).mpr
    ((pathMean_le_runRisk hw hc hs hb hH.le (Nat.cast_pos.mp hm')).trans hu)) hzy

/-- The grid price is exactly the continuum infimum. -/
theorem priceU_eq_path (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω)) (hs : 0 ≤ s) :
    priceU s = ⨅ H : {H : ℝ // 0 < H}, pathMean P W s 1 1 H / H.val := by
  have hl (H : {H : ℝ // 0 < H}) : priceU s ≤ pathMean P W s 1 1 H / H.val := by
    simpa using pathMean_ge hw hc hs zero_le_one zero_le_one H.property
  have ht := pathMean_tendsto hw hc hs zero_le_one zero_le_one
  simp only [one_mul, Real.one_rpow, div_one] at ht
  refine le_antisymm (le_ciInf hl) (ge_of_tendsto ht ?_)
  filter_upwards [eventually_gt_atTop 0] with H hH
  exact ciInf_le ⟨priceU s,Set.forall_mem_range.mpr hl⟩ ⟨H,hH⟩

/-- Brownian motion on the unit interval, with physical bin lengths scaled by H. -/
theorem brownian_run_limit {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun H : ℝ => pathMean P (fun ω t => B t.toNNReal ω) s a b H / H) atTop
      (𝓝 ((b*a)^(2/3:ℝ) * priceU (s/b))) :=
  pathMean_tendsto (gridLaw_brownian h.toIsPreBrownianReal)
    (h.cont.mono fun _ hw => hw.comp continuous_real_toNNReal) hs ha hb


theorem pathMean_scale (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (hb : 0 < b) (hH : 0 ≤ H) {u : ℝ} (hu : 0 ≤ u) (he : b*u^3 = a^2) :
    pathMean P W s a b H = b * pathMean P W (s/b) 1 1 (u*H) := by
  have h := (runRisk_factorial_tendsto (a := 1) hw hc (div_nonneg hs hb.le)
    zero_le_one (mul_nonneg hu hH)).const_mul b
  apply tendsto_nhds_unique (runRisk_factorial_tendsto hw hc hs hb.le hH)
  exact h.congr fun n => by rw [runRisk_scale hb he,mul_div_assoc]

private theorem join_grids (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (hH : 0 < H) {K r : ℝ} (hK : 0 < K) (hr : 1 < r)
    {m : ℕ} (hm : 0 < m) :
    pathMean P W s 1 1 (H+K) ≤ r^3 * (runRisk s 1 1 (H/m) m + runRisk s 1 1 (K/m) m) := by
  let D := (r-1)*min H K
  have hD : 0 < D := mul_pos (sub_pos.mpr hr) (lt_min hH hK)
  let q (x : ℝ) := ⌈x/D⌉₊
  have hq {x : ℝ} (hx : 0 < x) : 0 < q x := Nat.ceil_pos.mpr (div_pos hx hD)
  let N := q H*m + q K*m
  have hN : 0 < N := Nat.add_pos_left (Nat.mul_pos (hq hH) hm) _
  let d := (H+K)/N
  have hd : 0 ≤ d := by unfold d; positivity
  have hm' : (0:ℝ) < m := by positivity
  have hd' : d ≤ D/m := by
    rw [show d = (H+K)/N from rfl, div_le_div_iff₀ (by positivity) hm']
    have h (x : ℝ) : x ≤ q x * D := (div_le_iff₀ hD).mp (Nat.le_ceil _)
    unfold N
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add (h H) (h K)) hm'.le]
  have bound {x : ℝ} (hx : 0 < x) (hx' : min H K ≤ x) :
      runRisk s 1 1 d (q x*m) ≤ r^3 * runRisk s 1 1 (x/m) m := by
    refine (runRisk_refine s 1 1 d (hq hx) m).trans
      (runRisk_widen hs (by positivity) hr.le ?_ m)
    refine (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _)).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hm'.le
    have h : (q x : ℝ) < x/D+1 := Nat.ceil_lt_add_one (by positivity)
    have h' := (lt_div_iff₀ hD).mp (show (q x : ℝ)-1 < x/D by linarith)
    have he : D ≤ (r-1)*x := mul_le_mul_of_nonneg_left hx' (by linarith)
    linarith
  rw [mul_add]
  exact (pathMean_le_runRisk hw hc hs zero_le_one (add_pos hH hK).le hN).trans
    ((runRisk_add s 1 1 d _ _).trans (add_le_add (bound hH (min_le_left _ _))
      (bound hK (min_le_right _ _))))

theorem pathMean_add (hw : GridLaw P W) (hc : ∀ᵐ ω ∂P, Continuous (W ω))
    (hs : 0 ≤ s) (hH : 0 < H) {K : ℝ} (hK : 0 < K) :
    pathMean P W s 1 1 (H+K) ≤ pathMean P W s 1 1 H + pathMean P W s 1 1 K := by
  have ht := (runRisk_factorial_tendsto (a := 1) hw hc hs zero_le_one hH.le).add
    (runRisk_factorial_tendsto (a := 1) hw hc hs zero_le_one hK.le)
  have hl : Tendsto (fun r : ℝ => r^3 * (pathMean P W s 1 1 H + pathMean P W s 1 1 K))
      (𝓝[>] 1) (𝓝 (pathMean P W s 1 1 H + pathMean P W s 1 1 K)) := by
    have ht' : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (ht'.pow 3).mul_const (pathMean P W s 1 1 H + pathMean P W s 1 1 K)
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ge_of_tendsto' (ht.const_mul (r^3)) fun n =>
    join_grids hw hc hs hH hK hr (Nat.factorial_pos _)

end OracleCount.PseudoRegular
