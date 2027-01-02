module
public import GridCounts.LongWindow
public import GridCounts.LongScale
import Mathlib.Tactic

/-! # Reference intervals on a steep piece

For oracle/notes/ratio-one-general.md, §§2–3. Center the reference
interval at the start of the window. Its radius is log²(n)/T.
The slope comparison is uniform over the choice of steep piece.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {T G : ℕ → ℝ} {f : ℝ → ℝ} {δ ζ R : ℝ}

theorem long_guard_scales (h : SampleRegime T G) (hR : 0 < R) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, 0 < T n ∧ 0 < 1/G n ∧
      16*(log (n:ℝ)/T n) ≤ 2*(log (n:ℝ)^2/T n) ∧ log (n:ℝ)^2/T n < b ∧
      2*(2*R/T n + 1/G n) ≤ log (n:ℝ)^2/T n := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.root,h.long_width hb,hlog.eventually_ge_atTop (4*R+2),
    sample_thresholds h.cube h.root h.size h.fine h.many zero_lt_one zero_lt_one
      (one_div_pos.mpr hb)] with n ht hw hl hcut
  change 4*R+2 ≤ log (n:ℝ) at hl
  obtain ⟨_,hmesh,hsize⟩ := hcut
  rw [mul_one,one_mul] at hmesh
  rw [one_div,inv_mul_le_iff₀ hb,mul_one_div,div_le_iff₀ ht] at hsize
  refine ⟨ht,hw.1,by rw [← mul_div_assoc 2]; exact hw.2.2.2,?_,?_⟩
  · rw [div_lt_iff₀ ht]
    nlinarith only [hsize,mul_pos hb ht]
  · refine (mul_le_mul_of_nonneg_left (add_le_add_right hmesh _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) ht.le

theorem guarded_sites (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (h : SampleRegime T G)
    (hd : 0 < δ) (hz : 0 < ζ) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∀ {a l r L U : ℝ}, 0 ≤ l → r ≤ 1 → SteepOn l r δ f →
      L ∈ latticeSites a (1/G n) → U ∈ latticeSites a (1/G n) →
      l+2*ζ ≤ L → U ≤ r-2*ζ → 2*R/T n ≤ U-L → U-L ≤ 2*R/T n+1/G n →
      ∃ v : SampleWindow n (T n) (G n) a δ R f,
        v.L = L ∧ v.U = U ∧ v.Guarded ζ ∧ T n*(v.B-v.A) = 2*log (n:ℝ)^2 := by
  have hc := hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (δ/(2*10^27)) (by positivity)
  filter_upwards [long_guard_scales h hR (lt_min hε hz)] with n hn
  intro a l r L U hl hr hs hL hU hx hy hw hd'
  obtain ⟨ht,_,hlen,hsz,hwid⟩ := hn
  let b := log (n:ℝ)^2/T n
  change b < min ε ζ at hsz
  have hb := lt_min_iff.mp hsz
  have hwide : 2*b ≥ 4*(U-L) := by change 2*(2*R/T n+1/G n) ≤ b at hwid; linarith
  have hlu := sub_pos.mp (lt_of_lt_of_le (by positivity) hw)
  have hmid : L ∈ Ioo l r := ⟨by linarith,by linarith⟩
  have hsteep : δ ≤ |deriv f L| := by
    rcases hs.slope with hp|hp
    · exact (hp L hmid).trans (le_abs_self _)
    · exact (le_neg.mpr (hp L hmid)).trans (neg_le_abs _)
  have ha : l+ζ ≤ L-b := by linarith
  have hb' : L+b ≤ r-ζ := by linarith
  have hsub : Icc (L-b) (L+b) ⊆ Icc (l+ζ) (r-ζ) := Icc_subset_Icc ha hb'
  have hclose : ∀ t ∈ Ioo (L-b) (L+b), |deriv f t - deriv f L| ≤ |deriv f L|/(2*10^27) := by
    intro t ht'
    have ht₀ : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    have hL₀ : L ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    have hh := he _ (Ioo_subset_Icc_self ht₀) _ (Ioo_subset_Icc_self hL₀)
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ht'.1,ht'.2])
    rw [Real.dist_eq,derivWithin_of_mem_nhds (Icc_mem_nhds ht₀.1 ht₀.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hL₀.1 hL₀.2)] at hh
    exact hh.le.trans (div_le_div_of_nonneg_right hsteep (by positivity))
  have hbuf : T n*(L+b-(L-b)) = 2*log (n:ℝ)^2 := by unfold b; field_simp; ring
  have hslope : PhysicalSlope (L-b) (L+b) (deriv f L) f := by
    refine ⟨hs.cont.mono (Icc_subset_Icc (by linarith) (by linarith)),
      hs.diff.mono (Ioo_subset_Ioo (by linarith) (by linarith)),fun t ht' => ?_⟩
    linarith only [hclose t ht',abs_nonneg (deriv f L)]
  refine ⟨⟨L-b,L+b,L,U,deriv f L,by linarith,by linarith,by linarith,by linarith,
    hbuf.le,hsteep,hslope,hL,hU,hlu,by linarith only [(div_le_iff₀ ht).mp hw]⟩,
    rfl,rfl,⟨?_,?_,?_,?_,hclose⟩,hbuf⟩
  · change L-b+(L+b-(L-b))/4 ≤ L
    linarith
  · change U ≤ L+b-(L+b-(L-b))/4
    linarith
  · change _ ≤ L+b-(L-b)
    change _ ≤ 2*b at hlen
    linarith
  · exact fun t ht' => ⟨l,r,hl,hr,hs,hsub ht'⟩

end OracleCount.GridCone
