module

public import SharpCount.DeficitCalm
public import SharpCount.DeficitGrid
import Mathlib.Tactic

/-! # Pieces with a bad slope

If the slope of the pilot is not close to a on a piece, then f' or the deterministic part r of the
slope error is bad on the piece, or the random part ν is large at one of its points. In the first
case the piece lies in a small set that does not depend on the sample. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {f r : ℝ → ℝ} {c η : ℝ} {G : Finset (ℝ × ℝ)} {a : ℝ × ℝ → ℝ}

/-- The small set for f' and r. -/
theorem exists_slope_set (hf : IntervalIntegrable (deriv f) volume 0 1) (hr0 : ∀ x, 0 ≤ r x)
    (hr : IntervalIntegrable r volume 0 1) (hc : 0 < c) (hη : 0 < η)
    (hG : ∀ p ∈ G, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) : ∃ D : Finset (ℝ × ℝ),
    volume.real (⋃ p ∈ D, Icc p.1 p.2) ≤
      32/c*((∫ x in (0:ℝ)..1, r x) + ∑ p ∈ G, ∫ x in p.1..p.2, |deriv f x - a p|) ∧
    ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → η ≤ v-u → ¬ Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) →
      (∫ x in u..v, (|deriv f x - a p| + r x)) ≤ c/8*(v-u) := by
  classical
  let E (p : ℝ × ℝ) : ℝ → ℝ := (Ioc p.1 p.2).indicator fun x => |deriv f x - a p|
  let F (x : ℝ) : ℝ := r x + ∑ p ∈ G, E p x
  have hE0 (p) (x) : 0 ≤ E p x := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hF0 (x) : 0 ≤ F x := add_nonneg (hr0 x) (Finset.sum_nonneg fun p _ => hE0 p x)
  have hφ (p : ℝ × ℝ) : IntegrableOn (fun x => |deriv f x - a p|) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hf.sub intervalIntegrable_const).abs
  have hEi (p : ℝ × ℝ) : IntegrableOn (E p) (Ioc 0 1) := (hφ p).indicator measurableSet_Ioc
  have hr' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hr
  have hFi' : IntegrableOn F (Ioc 0 1) := hr'.add (integrable_finsetSum _ fun p _ => hEi p)
  have hFi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hFi'
  have hI : ∫ x in (0:ℝ)..1, F x =
      (∫ x in (0:ℝ)..1, r x) + ∑ p ∈ G, ∫ x in p.1..p.2, |deriv f x - a p| := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    simp only [F]
    rw [integral_add hr' (integrable_finsetSum _ fun p _ => hEi p),
      integral_finsetSum _ fun p _ => hEi p]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨p0, p1, p2⟩ := hG p hp
    simp only [E]
    rw [setIntegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le p1.le,
      inter_eq_right.mpr (Ioc_subset_Ioc p0 p2)]
  obtain ⟨D, h1, h2⟩ := exists_cover hF0 hFi (κ := c/8) (by positivity) hη
  refine ⟨D, ?_, fun p hp u v hu hv hηw hn => ?_⟩
  · rw [hI] at h1
    refine h1.trans_eq ?_
    congr 1; field_simp; norm_num
  · obtain ⟨p0, p1, p2⟩ := hG p hp
    have huv : u ≤ v := by linarith
    by_contra! hlt
    refine hn (h2 u v (p0.trans hu) (hv.trans p2) hηw (hlt.trans_le ?_))
    have hsub : uIcc u v ⊆ uIcc 0 1 := by
      rw [uIcc_of_le huv, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (p0.trans hu) (hv.trans p2)
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
    have hs : Ioc u v ⊆ Ioc 0 1 := Ioc_subset_Ioc (p0.trans hu) (hv.trans p2)
    refine setIntegral_mono_on (((hφ p).add hr').mono_set hs) (hFi'.mono_set hs) measurableSet_Ioc
      fun x hx => ?_
    have e : E p x = |deriv f x - a p| :=
      indicator_of_mem (show x ∈ Ioc p.1 p.2 from ⟨hu.trans_lt hx.1, hx.2.trans hv⟩) _
    have := Finset.single_le_sum (f := fun p => E p x) (fun p _ => hE0 p x) hp
    simp only [F]
    linarith

/-- The random part of the slope error is large at a point of a bad piece. -/
theorem exists_large {g ν : ℝ → ℝ} {b u v : ℝ} (hf : IntervalIntegrable (deriv f) volume 0 1)
    (hg : IntervalIntegrable (deriv g) volume 0 1) (hr : IntervalIntegrable r volume 0 1)
    (hb : ∀ᵐ x ∂unitVol, |deriv g x - deriv f x| ≤ r x + ν x) (hcb : c ≤ |b|) (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (h1 : (∫ x in u..v, (|deriv f x - b| + r x)) ≤ c/8*(v-u))
    (h2 : |b|/4*(v-u) < ∫ x in u..v, |deriv g x - b|) : ∃ y ∈ Icc u v, c/8 < ν y := by
  by_contra! hν
  have hsub : uIcc u v ⊆ uIcc 0 1 := by
    rw [uIcc_of_le huv.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu hv
  have i1 := ((hf.mono_set hsub).sub (intervalIntegrable_const (c := b))).abs.add (hr.mono_set hsub)
  have i2 := ((hg.mono_set hsub).sub (intervalIntegrable_const (c := b))).abs
  have h3 : (∫ x in u..v, |deriv g x - b|) ≤ ∫ x in u..v, ((|deriv f x - b| + r x) + c/8) := by
    rw [intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le huv.le]
    refine setIntegral_mono_on_ae i2.1 (i1.add intervalIntegrable_const).1 measurableSet_Ioc ?_
    have hb' := (ae_restrict_iff' measurableSet_Ioc).mp hb
    filter_upwards [hb'] with x hx hxuv
    have h4 := hx ⟨hu.trans_lt hxuv.1, hxuv.2.trans hv⟩
    have h5 := hν x (Ioc_subset_Icc_self hxuv)
    have h6 := abs_add_le (deriv g x - deriv f x) (deriv f x - b)
    rw [sub_add_sub_cancel] at h6
    linarith
  rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at h3
  have := mul_le_mul_of_nonneg_right hcb (sub_pos.mpr huv).le
  linarith

/-- **Bad pieces** lie in the small set D or have their times in few windows S. -/
theorem bad_pieces {g ν W : ℝ → ℝ} {hi T : ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (hf0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi)
    (hf : IntervalIntegrable (deriv f) volume 0 1)
    (hg : IntervalIntegrable (deriv g) volume 0 1) (hr : IntervalIntegrable r volume 0 1)
    (hb : ∀ᵐ x ∂unitVol, |deriv g x - deriv f x| ≤ r x + ν x) (hW : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hT : 1 ≤ T) (hc : 0 < c)
    (hνW : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |y-x| ≤ 1/T → ν y ≤ W x)
    (hG : ∀ p ∈ G, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) (ha : ∀ p ∈ G, c ≤ |a p|)
    {D : Finset (ℝ × ℝ)} (hD : ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → η ≤ v-u →
      ¬ Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) → (∫ x in u..v, (|deriv f x - a p| + r x)) ≤ c/8*(v-u)) :
    ∃ S : Finset ℝ,
      (S.card:ℝ) ≤ (3*hi+1)*(2/min 1 (c/8))*T*∫ x in (0:ℝ)..1, min 1 (W x) ∧
      ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → u < v → η ≤ v-u → v-u ≤ 1/T →
        |a p|/4*(v-u) < (∫ z in u..v, |deriv g z - a p|) →
        Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) ∨ ∀ x ∈ Icc u v, ∃ s ∈ S, T*prim f x ∈ Icc s (s+1) := by
  obtain ⟨S, h1, h2⟩ := exists_windows hfc hf0 hhi (κ := min 1 (c/8)) (by positivity)
    (min_le_left _ _) hT hW hW0
  refine ⟨S, h1, fun p hp u v hu hv huv hηw hw hbad => ?_⟩
  by_cases hn : Icc u v ⊆ ⋃ p ∈ D, Icc p.1 p.2
  · exact .inl hn
  obtain ⟨p0, p1, p2⟩ := hG p hp
  have hsub : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc (p0.trans hu) (hv.trans p2)
  obtain ⟨y, hy, hyν⟩ := exists_large hf hg hr hb (ha p hp) (p0.trans hu) huv (hv.trans p2)
    (hD p hp u v hu hv hηw hn) hbad
  refine .inr fun x hx => h2 y (hsub hy) (fun z hz hyz => ?_) x (hsub hx) ?_
  · exact (min_le_right _ _).trans (hyν.le.trans (hνW z hz y (hsub hy) hyz))
  · rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

end OracleCount.SharpCount
