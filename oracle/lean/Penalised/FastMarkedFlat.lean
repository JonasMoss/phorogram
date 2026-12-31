module
public import Penalised.FastMarkedTransfer
import Mathlib.Tactic

/-! A flat piece has negligible short loss, including starts on either boundary. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedFlat
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate MarkedMean MarkedTransfer EndpointGrid
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {J : Set ℝ} {b U T w h L p q α z γ : ℝ}

theorem cover (P : MarkedCell.Model f g b U T) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hf : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, f x = f y) (hh : 0 < h) (hL : 0 < L) :
    Cover f (fun _ => 0) n (Icc p q) J w h L α z T γ 0 (1/(h*L^3)+3) := by
  have := P.dens.prob
  let S := active h (L^3) p q
  let a := RawClip.a h (L^3) 0 p
  let c := RawClip.b h (L^3) 0 q
  have ht := pow_pos hL 3
  have tiles := RawClip.tiles_on hh ht hp hq le_rfl P.nn
    (fun x hx y hy => P.lip x (Icc_subset_Icc hp hq hx) y (Icc_subset_Icc hp hq hy)) 0 S
  refine ⟨S,a,c,fun _ => univ,⟨tiles.disjoint,tiles.left,tiles.right,tiles.width,?_⟩,?_,?_⟩
  · intro i _
    right
    have hi : Icc (a i) (c i) ⊆ Icc p q := Icc_subset_Icc (le_max_left ..) (min_le_left ..)
    exact fun x hx y hy => hf _ (hi hx) _ (hi hy)
  · simpa using active_card hh ht p q
  intro X D hd e he hn
  obtain ⟨hd',_,hx⟩ := mem_bins.mp he
  obtain ⟨i,hi,hx'⟩ := covers hh ht hp hq hx
  exact (hn (Finset.mem_filter.mpr ⟨hd',i,RawSparse.mem_failed.mpr ⟨hi,trivial⟩,
    hx'.2,hx'.1.trans (hd.valid.1.proper _ hd').2.1.le⟩)).elim

variable {N : ℕ → ℕ} {V Y W Z : ℕ → ℝ}

theorem negligible (reg : Regime atTop N V Y W) (P : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (ha : 0 ≤ α) (hz : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (hp : 0 ≤ p) (hq : q ≤ 1) (hf : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, f x = f y)
    (hJ : MeasurableSet J) (hj : J ⊆ Icc p q)
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (Z i) X) (fit i X)) :
    Tendsto (fun i => V i * expected γ f (data f (N i)) (fit i) (Y i) (V i) J)
      atTop (𝓝 0) ∧
    Tendsto (fun i => V i * spread γ f (data f (N i)) (fit i) (Y i) (V i) (Icc p q) J (fun _ => 0))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun i => Y i*V i*(1/(Y i*V i^3)+3)) atTop (𝓝 0) := by
    have hl : Tendsto (fun i => 1/V i^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp reg.level)
    have h := hl.add ((RawRate.hL_zero reg).mul_const 3)
    rw [zero_mul,zero_add] at h
    refine h.congr' ?_
    filter_upwards [reg.pos,reg.level.eventually (eventually_gt_atTop 0)] with i hh hL
    field_simp
  obtain ⟨r,hr,hm⟩ := transfer (v := fun _ => 0) reg P hg ha hz measurableSet_Icc hJ hj
    measurable_const (fun _ _ => (abs_zero.le.trans (rpow_nonneg (P.pos.trans_le P.ordered).le _))) (le_refl 0) ht
    (by filter_upwards [reg.pos,reg.level.eventually (eventually_gt_atTop 0)]
          with i hh hL using cover P hp hq hf hh hL) obs hfit
  have hs : Tendsto (fun i => V i * spread γ f (data f (N i)) (fit i) (Y i) (V i) (Icc p q) J
      (fun _ => 0)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hr
    · filter_upwards [reg.pos,reg.level.eventually (eventually_gt_atTop 0)] with i hh hL
      exact mul_nonneg hL.le (mul_nonneg hh.le (integral_nonneg fun _ => abs_nonneg _))
    filter_upwards [hm,reg.level.eventually (eventually_gt_atTop 0)] with i hi hL
    have h := hi.2
    rw [zero_mul,zero_add] at h
    exact mul_le_mul_of_nonneg_left h hL.le
  refine ⟨?_,hs⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hm,reg.level.eventually (eventually_gt_atTop 0)] with i hi hL
  have he : countMean (data f (N i)) (fit i) (Y i) (V i) (Icc p q) (fun _ => 0) = 0 := by
    simp [countMean,MarkedSum.total]
  rw [he,mul_zero,sub_zero] at hi
  rw [Function.comp_apply,abs_mul,abs_of_pos hL]
  exact mul_le_mul_of_nonneg_left hi.1 hL.le

end OracleCount.Penalised.Extreme.Fast.MarkedFlat
