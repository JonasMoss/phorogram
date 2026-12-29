module
public import GridCounts.FlatRun
public import GridCounts.FlatBudget
public import GridCounts.VisitCountMax
public import GridCounts.VisitCountMoment
import Mathlib.Tactic

/-! # Maximal counts on one flat block

For oracle/notes/ratio-one-general.md, §3, Lemma 2(ii). A block may
have natural length up to R, where δ R √R = 1. The total visit budget
costs O((λ R)^(2/5)) in second moment, uniformly in R.
-/

open MeasureTheory Set Real Filter Asymptotics
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem many_flat_knots {f : ℝ → ℝ} {n N K d s : ℕ} {a T G m δ c : ℝ}
    (h : SampleChainGrid f n N a T G m) (hs : BoundedSlope a (a+N/G) (3*δ) f)
    (hc : 0 < c) (hK : T*((a+N/G)-a) ≤ (2:ℝ)^K*(c*(G/T)^(-(2:ℝ)/5)))
    {z : Fin n → ℝ} (hm : visitMax n T G a a (a+N/G) (3*δ) 0 z > (d:ℝ)+1)
    (hv : ∀ x j, VisitFit z T G a a (a+N/G) (3*δ) 0 x j →
      (∑ r ∈ Finset.range K, knotVisits x j a (a+N/G) T ((2:ℝ)^r*(c*(G/T)^(-(2:ℝ)/5)))) ≤ s) :
    draw n z ∈ h.bins.runEvent c (9*δ) 0 (2*s) d := by
  by_contra hn
  apply hm.not_ge
  refine visitMax_le h.hG (by positivity) ?_
  intro x j hx
  have htotal := hv x j hx
  obtain ⟨q,β,hq,hβ,hx⟩ := hx
  suffices hle : (x '' Iic j ∩ Icc a (a+N/G)).ncard ≤ d+1 by exact_mod_cast hle
  by_contra! hh
  obtain ⟨i,hi,hl,hu⟩ := hx.run_of_count hh
  have he (r : ℕ) : c*(2:ℝ)^r*(G/T)^(-(2:ℝ)/5) =
      (2:ℝ)^r*(c*(G/T)^(-(2:ℝ)/5)) := by ring
  obtain ⟨k,hcut,hk⟩ := hx.run_levels (K := K) hi hl hu h.hT h.hG hc (by rw [he]; exact hK)
  simp_rw [he] at hk
  have hevent := h.detect hx hi hl hu hs hq hβ k (hk.trans (Nat.mul_le_mul_left 2 htotal)) hcut
  rw [neg_zero,show 2*(3*δ)+3*δ = 9*δ by ring] at hevent
  exact hn hevent

theorem flat_count_block {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    {m M : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {R δ : ℝ}, 1 ≤ R → 0 < δ → δ*R*√R = 1 →
      ∀ᶠ n in atTop, ∀ {a : ℝ} {N : ℕ}, 1 ≤ N → 0 ≤ a → a+N/G n ≤ 1 →
        T n*((a+N/G n)-a) ≤ R → BoundedSlope a (a+N/G n) (3*δ) f →
        Integrable (fun z => visitMax n (T n) (G n) a a (a+N/G n) (3*δ) 0 z ^ 2)
          (iidLaw (densLaw f) n) ∧
        (∫ z, visitMax n (T n) (G n) a a (a+N/G n) (3*δ) 0 z ^ 2 ∂iidLaw (densLaw f) n) ≤
          (B*(G n/T n*R)^((1:ℝ)/5))^2 := by
  have hM := (hl 0 (left_mem_Icc.mpr zero_le_one)).trans (hu 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨C,c,hC,hc,hrun⟩ := flat_run_bound (f := f) h.fine h.root hsmall hm
  obtain ⟨A,hA,hcount⟩ := visit_count_moment hC
  obtain ⟨H,hH,hbud⟩ := flat_budget hm hM
  obtain ⟨B,hB,hrate⟩ := visit_rate le_rfl hc hA hH
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro R δ hR hd hscale
  have hr := zero_lt_one.trans_le hR
  let c' := c*R^((3:ℝ)/5)
  have hc' : 0 < c' := by unfold c'; positivity
  filter_upwards [hrun hR hscale,h.root,h.size,h.cube,h.fine.eventually_ge_atTop 1,
    h.visit_thresholds hm hc' M R] with n hrun ht hg hn hgrid hcut
  intro a N hN ha hb hsize hs
  have hdata : VisitData f n (T n) (G n) a (a+N/G n) m M (3*δ) R :=
    ⟨hf,hm,hl,hu,hs,ha,hb,le_add_of_nonneg_right (by positivity),ht,hg,hn,hgrid,hsize⟩
  have hg' : SampleChainGrid f n N a (T n) (G n) m := ⟨hf,hm,hl,ha,hb,ht,hg,hn⟩
  have hp : (densLaw f).real (Ioc a (a+N/G n)) ≤ 1/2 := by
    refine (densLaw_upper hf (fun x hx => hm.le.trans (hl x hx)) hu ha hdata.ordered hb).trans
      (le_trans ?_ hcut.1)
    exact (mul_le_mul_of_nonneg_right ((le_div_iff₀' ht).mpr hsize)
      (hm.le.trans hM)).trans_eq (by ring)
  obtain ⟨K,V,hK,hv,h0,hi,hmom,hvst⟩ := hbud hR hd hscale
    (a := a) (w := c'*(G n/T n)^(-(2:ℝ)/5)) hdata hcut.1 (by positivity) hcut.2
  have hle : (N:ℝ)/(G n/T n*R) ≤ 1 := by
    rw [div_mul_eq_div_div,div_le_one hr]
    exact le_trans (le_of_eq (by field_simp; ring)) hsize
  rw [show c'*(G n/T n)^(-(2:ℝ)/5) = _ from flat_width hr (div_pos hg ht) c,
    mul_comm H R, mul_left_comm 16 R, mul_div_mul_left _ _ hr.ne'] at hmom
  have htail (s d : ℕ) := hrun hg' hp (2*s) d
  have hbound := hcount (N := (N:ℝ)) (by exact_mod_cast hN)
    (visitMax_meas (a := a) (A := a) (B := a+N/G n) (T := T n) (D := 3*δ) (β₀ := 0) hg)
    visitMax_nonneg hv h0 hi hmom
  have hr' := hrate _ (one_le_mul_of_one_le_of_one_le hgrid hR) N hN hle
  apply And.imp_right _ (hbound ?_)
  · intro he
    exact (he.trans hr').trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) _)
  intro s d
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (htail s d)
  filter_upwards [hvst] with z hz
  rintro ⟨hy,hz'⟩
  exact many_flat_knots hg' hs hc' hK hy fun x j hx => Nat.cast_le.mp ((hz x j hx).trans hz')

end OracleCount.GridCone
