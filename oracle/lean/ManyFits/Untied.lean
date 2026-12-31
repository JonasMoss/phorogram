module
public import ManyFits.Scale
public import ManyFits.Tie
import ManyFits.Extra
import SharpRisk.MassVar
import Mathlib.Tactic

/-! In a window where the density is positive most bins have halves with unequal counts. -/
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
variable {f g : ℝ → ℝ} {n G q s L K : ℕ} {c S u v : ℝ}

theorem sampleMass_measurable (l r : ℝ) : Measurable fun X : Fin n → ℝ => sampleMass X l r := by
  unfold sampleMass
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite ((measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (measurable_pi_apply i) measurable_const)) measurable_const measurable_const

/-- Neighbouring bins hold equally many observations with small probability. -/
theorem halves_tie (hD : Dens f g) (hc : 0 < c) (hS : ∀ x, f x ≤ S) (hn : 0 < n) {l m r : ℝ}
    (hl : 0 ≤ l) (hlm : l < m) (hmr : m < r) (hr : r ≤ 1) (hf : ∀ x ∈ Icc l r, c ≤ f x)
    (hs : S*(r-l) ≤ 1/2) :
    (iidLaw (densLaw f) n).real {X | sampleMass X l m = sampleMass X m r} ≤
      1/√(n*(c*(r-l))) := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : Disjoint (Ico l m) (Ico m r) :=
    disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_lt.mpr hx'.1)
  have e : (densLaw f).real (Ico l m)+(densLaw f).real (Ico m r) = prim f r-prim f l := by
    rw [SharpRisk.densLaw_Ico hD hl hlm.le (hmr.le.trans hr),
      SharpRisk.densLaw_Ico hD (hl.trans hlm.le) hmr.le hr]; ring
  have h1 := mass_le hD hS (hlm.trans hmr).le
  have h2 : c*(r-l) ≤ prim f r-prim f l := by
    rw [prim_sub hD.cont]
    have := intervalIntegral.integral_mono_on (hlm.trans hmr).le intervalIntegrable_const
      (hD.cont.intervalIntegrable l r (μ := volume)) hf
    rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at this
  have h3 : 0 < c*(r-l) := mul_pos hc (by linarith)
  have h := tie_prob (μ := densLaw f) (n := n) measurableSet_Ico measurableSet_Ico hd
    (by rw [e]; linarith) (by rw [e]; exact mul_pos hn' (h3.trans_le h2))
  rw [e] at h
  have hset : {X : Fin n → ℝ | sampleMass X l m = sampleMass X m r} =
      {X | ∑ i, sign (Ico l m) (Ico m r) (X i) = 0} := by
    ext X
    simp only [mem_setOf_eq,sampleMass]
    rw [div_left_inj' hn'.ne',← sub_eq_zero,← Finset.sum_sub_distrib,← Int.cast_eq_zero (α := ℝ)]
    push_cast
    rw [Finset.sum_congr rfl fun i _ => ?_]
    simp [sign,indicator_apply]
  rw [hset]
  refine h.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_))
  exact mul_le_mul_of_nonneg_left h2 hn'.le

/-- Unless half of the bins of one good window are tied, there are at least s/2 free choices. -/
theorem untied_prob (h : Layout G q s L K) (hD : Dens f g) (hc : 0 < c) (hS : ∀ x, f x ≤ S)
    (hn : 0 < n) {i : ℕ} (hi : i < K) (hf : ∀ x ∈ Icc (left G L i) (right G q s L i), c ≤ f x)
    (hs : S*(2*(q/G)) ≤ 1/2) :
    (iidLaw (densLaw f) n).real {X | (s:ℝ)/2 ≤
      ((Finset.range s).filter fun j => Tied X G q L (i,j)).card} ≤
      2*(1/√(n*(c*(2*(q/G))))) := by
  have := hD.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  have hG' : (0:ℝ) < G := by exact_mod_cast h.cells
  have hq : (0:ℝ) < q := by exact_mod_cast h.half
  have hs' : (0:ℝ) < s := by exact_mod_cast h.bins
  have hw : (0:ℝ) < q/G := by positivity
  set δ := 1/√(n*(c*(2*((q:ℝ)/G))))
  have hm (j : ℕ) : MeasurableSet {X : Fin n → ℝ | Tied X G q L (i,j)} :=
    measurableSet_eq_fun (sampleMass_measurable _ _) (sampleMass_measurable _ _)
  have hp (j : ℕ) (hj : j ∈ Finset.range s) :
      (iidLaw (densLaw f) n).real {X | Tied X G q L (i,j)} ≤ δ := by
    have hj := Finset.mem_range.mp hj
    have h0 : 0 ≤ left G L i := by unfold left; positivity
    have hj0 : 0 ≤ (j:ℝ)*(q/G) := by positivity
    have h1 : left G L i+(2*j+2)*(q/G) ≤ right G q s L i := by
      have h2 : (j:ℝ)+1 ≤ s := by exact_mod_cast hj
      have e : right G q s L i = left G L i+2*s*(q/G) := by unfold left right; push_cast; ring
      rw [e]; nlinarith
    have h2 : right G q s L i ≤ 1 := by
      unfold right; rw [div_le_one hG']; exact_mod_cast h.block hi
    have e : left G L i+(2*j+2)*(q/G)-(left G L i+2*j*(q/G)) = 2*(q/G) := by ring
    have ht := halves_tie hD hc hS hn (l := left G L i+2*j*(q/G))
      (m := left G L i+(2*j+1)*(q/G)) (r := left G L i+(2*j+2)*(q/G)) (by linarith) (by linarith)
      (by linarith) (h1.trans h2) (fun x hx => hf x ⟨by linarith [hx.1],hx.2.trans h1⟩)
      (by rw [e]; exact hs)
    rw [e] at ht
    exact ht
  let N (X : Fin n → ℝ) : ℝ := ∑ j ∈ Finset.range s, {X | Tied X G q L (i,j)}.indicator 1 X
  have hN (X : Fin n → ℝ) : (((Finset.range s).filter fun j => Tied X G q L (i,j)).card : ℝ) = N X := by
    simp only [N,indicator_apply,mem_setOf_eq,Pi.one_apply]
    rw [Finset.sum_boole]
  have hI (j : ℕ) : Integrable ({X : Fin n → ℝ | Tied X G q L (i,j)}.indicator (1 : (Fin n → ℝ) → ℝ))
      (iidLaw (densLaw f) n) := (integrable_const 1).indicator (hm j)
  have hN0 : 0 ≤ N := fun X => Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) X
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw (densLaw f) n) (ae_of_all _ hN0)
    (integrable_finsetSum _ fun j _ => hI j) ((s:ℝ)/2)
  have h2 : (∫ X, N X ∂iidLaw (densLaw f) n) ≤ s*δ := by
    simp only [N]
    rw [integral_finsetSum _ fun j _ => hI j]
    simp_rw [fun j => integral_indicator_one (μ := iidLaw (densLaw f) n) (hm j)]
    refine (Finset.sum_le_sum hp).trans_eq ?_
    simp
  simp_rw [hN]
  have h3 := h1.trans h2
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (s:ℝ)/2)
  change (s:ℝ)/2*(iidLaw (densLaw f) n).real {X | (s:ℝ)/2 ≤ N X} ≤ _ at h3
  linarith

end OracleCount.ManyFits
