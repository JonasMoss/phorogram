module

public import GridH1.GoodSpot
public import Mathlib.Algebra.Order.Chebyshev

/-! # A partition into m bins has loss at least c/m²

On a bin of length w where f' is close to a in the mean, every constant is at distance at least
a² w³/32 from f. By Hölder's inequality the sum of w³ over m bins that cover a fixed interval is at
least a constant over m². -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {a l r : ℝ}

theorem slope_loss (hD : Dens f g) (hlr : l < r) (hs : NearSlope g a l r) (k : ℝ) :
    a^2*(r-l)^3/32 ≤ ∫ x in l..r, (f x - k)^2 := by
  have hw := sub_pos.mpr hlr
  let w := (r-l)/4
  have hw' : 0 < w := by unfold w; linarith
  have hc : Continuous fun x => (f x - k)^2 := (hD.cont.sub continuous_const).pow 2
  have hpt (x : ℝ) (hx : x ∈ Icc l (l+w)) :
      a^2*(r-l)^2/8 ≤ (f x - k)^2 + (f (x+3*w) - k)^2 := by
    have h1 : |f (x+3*w) - f x - a*(3*w)| ≤ |a|/4*(r-l) := by
      have e : f (x+3*w) - f x - a*(3*w) = ∫ z in x..(x+3*w), (g z - a) := by
        rw [intervalIntegral.integral_sub (hD.int _ _) intervalIntegrable_const, ← hD.ftc,
          intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [e]
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      refine le_trans ?_ hs
      exact intervalIntegral.integral_mono_interval hx.1 (by linarith)
        (by have := hx.2; unfold w at *; linarith)
        (Eventually.of_forall fun _ => abs_nonneg _) (hD.dev_int _ _ _)
    have h2 : |a| * ((r-l)/2) ≤ |f (x+3*w) - f x| := by
      have h3 := abs_sub_abs_le_abs_sub (a*(3*w)) (f (x+3*w) - f x)
      rw [abs_sub_comm (a*(3*w)), abs_mul, abs_of_pos (by positivity : 0 < 3*w)] at h3
      have : |a| * (3*w) = |a| * (3*(r-l)/4) := by unfold w; ring
      linarith
    have h3 : (|a| * ((r-l)/2))^2 ≤ (f (x+3*w) - f x)^2 := by
      rw [← sq_abs (f (x+3*w) - f x)]; gcongr
    rw [mul_pow, sq_abs] at h3
    nlinarith [sq_nonneg ((f x - k) + (f (x+3*w) - k))]
  have i1 : IntervalIntegrable (fun x => (f x - k)^2) volume l (l+w) := hc.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (f (x+3*w) - k)^2) volume l (l+w) :=
    (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have h1 : a^2*(r-l)^2/8*w ≤ ∫ x in l..(l+w), ((f x - k)^2 + (f (x+3*w) - k)^2) := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : l ≤ l+w)
      (intervalIntegrable_const (c := a^2*(r-l)^2/8)) (i1.add i2) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    ring
  rw [intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_comp_add_right (fun x => (f x - k)^2)] at h1
  have e : l+w+3*w = r := by unfold w; ring
  rw [e] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) l (l+w)) (hc.intervalIntegrable (l+w) (l+3*w))
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) l (l+3*w)) (hc.intervalIntegrable (l+3*w) r)
  have h4 : 0 ≤ ∫ x in (l+w)..(l+3*w), (f x - k)^2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  have e2 : a^2*(r-l)^2/8*w = a^2*(r-l)^3/32 := by unfold w; ring
  linarith

theorem few_bins_loss (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ c > 0,
    ∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → ∀ m : ℕ, 0 < m → P.card ≤ m →
      c ≤ (m:ℝ)^2*lossOf f X P := by
  obtain ⟨a, lo, hi, ha, hlo, hhi, hspot⟩ := good_spot hD hne
  obtain ⟨A, B, c₀, O, sp, hO, hcalm, hc₀, hin, hdisc⟩ := hspot (2*hi) 1 (by linarith) one_pos
  have hw := sub_pos.mpr sp.lt
  have hhi0 : 0 < hi := by linarith
  have hvol : volume.real (O ∩ Icc A B) ≤ (B-A)/4 := by
    have h1 := (sp.time hD.cont zero_le_one (show A ≤ A+(B-A)/4 by linarith)
      (show A+(B-A)/4 ≤ B-(B-A)/4 by linarith) (by linarith)).2
    have h2 : 0 ≤ ∫ x in A..B, (g x - a)^2 :=
      intervalIntegral.integral_nonneg_of_forall sp.lt.le fun _ => sq_nonneg _
    have h3 : 2*hi*volume.real (O ∩ Icc A B) ≤ 2*hi*((B-A)/4) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  refine ⟨min c₀ (a^2*((B-A)/4)^3/32), by positivity, fun n X P hP m hm hcard => ?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hbin (e : ℝ × ℝ) (he : e ∈ P) : 0 ≤ binLossOf f X e.1 e.2 :=
    binLossOf_nonneg (hP.proper e he).2.1.le
  rcases le_or_gt c₀ (lossOf f X P) with hl | hl
  · refine (min_le_left _ _).trans ?_
    calc c₀ ≤ 1*lossOf f X P := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hm1) (hc₀.le.trans hl)
  refine (min_le_right _ _).trans ?_
  let S := P.filter fun e => A ≤ e.1 ∧ e.2 ≤ B ∧ NearSlope g a e.1 e.2
  have hSlt (e) (he : e ∈ S) : e.1 < e.2 := (hP.proper e (Finset.mem_filter.mp he).1).2.1
  -- the bins of S cover the middle of [A,B] outside O
  have hcov : (B-A)/4 ≤ ∑ e ∈ S, (e.2-e.1) := by
    have hsub : Icc (A+(B-A)/4) (B-(B-A)/4) ⊆ (O ∩ Icc A B) ∪ ⋃ e ∈ S, Ico e.1 e.2 := by
      intro x hx
      have hxAB : x ∈ Icc A B := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      by_cases hxO : x ∈ O
      · exact .inl ⟨hxO, hxAB⟩
      obtain ⟨e, he, hxe⟩ := hP.covers x
        ⟨sp.left.trans hxAB.1, by linarith [hx.2, sp.right]⟩
      obtain ⟨h1, h2⟩ := hin n X P hP hl e he x hx hxe
      refine .inr (mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h1, h2, ?_⟩, hxe⟩)
      exact hcalm.near hD h1 (hP.proper e he).2.1 h2 hxAB hxO
        (by linarith [hxe.1, (hP.proper e he).2.1]) (by linarith [hxe.2, (hP.proper e he).2.1])
    have h1 : volume.real (Icc (A+(B-A)/4) (B-(B-A)/4)) ≤
        volume.real ((O ∩ Icc A B) ∪ ⋃ e ∈ S, Ico e.1 e.2) := by
      refine measureReal_mono hsub ?_
      refine (measure_union_lt_top ?_ ?_).ne
      · exact (measure_mono inter_subset_right).trans_lt (by simp)
      · exact (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun e _ => by simp)
    have h2 := measureReal_union_le (μ := volume) (O ∩ Icc A B) (⋃ e ∈ S, Ico e.1 e.2)
    have h3 := measureReal_biUnion_finset_le (μ := volume) S fun e : ℝ × ℝ => Ico e.1 e.2
    rw [Real.volume_real_Icc_of_le (by linarith)] at h1
    rw [Finset.sum_congr rfl fun e he => Real.volume_real_Ico_of_le (hSlt e he).le] at h3
    linarith
  have hloss : a^2/32*∑ e ∈ S, (e.2-e.1)^3 ≤ lossOf f X P := by
    unfold lossOf
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun e he => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P) fun e he _ => hbin e he)
    refine le_trans (le_of_eq ?_)
      (slope_loss hD (hSlt e he) (Finset.mem_filter.mp he).2.2.2 (sampleHeight X e.1 e.2))
    ring
  have hcube : (∑ e ∈ S, (e.2-e.1))^3 ≤ (m:ℝ)^2*∑ e ∈ S, (e.2-e.1)^3 := by
    have h1 := pow_sum_div_card_le_sum_pow (s := S) (f := fun e => e.2-e.1)
      (fun e he => sub_nonneg.mpr (hSlt e he).le) 2
    have hne : 0 < S.card :=
      Finset.card_pos.mpr (Finset.nonempty_of_sum_ne_zero
        (lt_of_lt_of_le (by linarith) hcov).ne')
    have hne' : (0:ℝ) < S.card := by exact_mod_cast hne
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (S.card:ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ P)).trans hcard
    have h3 : 0 ≤ ∑ e ∈ S, (e.2-e.1)^3 :=
      Finset.sum_nonneg fun e he => pow_nonneg (sub_nonneg.mpr (hSlt e he).le) 3
    calc _ ≤ (∑ e ∈ S, (e.2-e.1)^3)*(S.card:ℝ)^2 := h1
      _ ≤ (∑ e ∈ S, (e.2-e.1)^3)*(m:ℝ)^2 := by gcongr
      _ = _ := by ring
  calc _ = a^2/32*((B-A)/4)^3 := by ring
    _ ≤ a^2/32*(∑ e ∈ S, (e.2-e.1))^3 := by gcongr
    _ ≤ a^2/32*((m:ℝ)^2*∑ e ∈ S, (e.2-e.1)^3) := by gcongr
    _ = (m:ℝ)^2*(a^2/32*∑ e ∈ S, (e.2-e.1)^3) := by ring
    _ ≤ _ := by gcongr

end OracleCount.GridH1
