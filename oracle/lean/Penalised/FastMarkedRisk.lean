module
public import Penalised.FastMarkedFlat
public import Penalised.FastMarkedPieces
import Mathlib.Tactic

/-! Expected contribution of all selected short bins to scaled divergence. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedRisk
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate MarkedPieces ScanBlocks EndpointSqueeze
open scoped Classical

variable {D S : Bins} {f : ℝ → ℝ} {α γ b U : ℝ}
    {N : ℕ → ℕ} {L h W x t : ℕ → ℝ}
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}

def amplitude (γ : ℝ) (f : ℝ → ℝ) (S : Bins) :=
  ∑ e ∈ S, intensity (fun y => (ext f y)^γ) e.1 e.2

def risk (γ : ℝ) (f : ℝ → ℝ) {n : ℕ} (fit : (Fin n → ℝ) → Bins) (h L : ℝ) :=
  expected γ (ext f) (data f n) fit h L univ

private theorem flat_zero {r : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hr : Tendsto (fun i => L i*r i) atTop (𝓝 0)) (x : ℕ → ℝ) :
    Tendsto (fun i => r i/(rare (x i)+1/L i)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at hr ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < rare (x i) := exp_pos _
  rw [Function.comp_apply,Function.comp_apply,abs_div,abs_of_pos (by positivity :
    0 < rare (x i)+1/L i),abs_mul,abs_of_pos hi]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (le_add_of_nonneg_left hp.le)).trans_eq (by field_simp)

variable (reg : Regime atTop N L h W) (hf : H1Density f)
    (P : Conditions f D S b U) (hg : 0 ≤ γ) (ha : 0 ≤ α)
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
include reg hf P hg ha obs

theorem mean (hx : Tendsto x atTop atTop) (hz : Tendsto (fun i => x i/L i) atTop (𝓝 0))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (ScanBlocks.threshold (L i) (x i) 0) X) (fit i X)) :
    Tendsto (fun i => (risk γ f (fit i) (h i) (L i) - rare (x i)*amplitude γ f S) /
      (rare (x i)+1/L i)) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := model hf P
  let v := fun y => (ext f y)^γ
  let A := fun e : ℝ × ℝ => if e ∈ S then intensity v e.1 e.2 else 0
  let Y := fun (e : ℝ × ℝ) (i : ℕ) =>
    expected γ (ext f) (data f (N i)) (fit i) (h i) (L i) (Ico e.1 e.2)
  have hdata (n) : data (ext f) n = data f n := by rw [data,hf.law_ext]
  have obs' : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data (ext f) (N i)) := by
    simpa only [hdata]
  have hfit' : ∀ᶠ i in atTop, ∀ᵐ X ∂data (ext f) (N i),
      NearMax (W i) 1 (criterion α (ScanBlocks.threshold (L i) (x i) 0) X) (fit i X) := by
    simpa only [hdata]
  have hall (e) (he : e ∈ D) :
      Tendsto (fun i => (Y e i-rare (x i)*A e)/(rare (x i)+1/L i)) atTop (𝓝 0) := by
    obtain ⟨hl,ht,hr⟩ := P.partition.proper _ he
    by_cases hs : e ∈ S
    · obtain ⟨F,s,T,M,β,hs',hT,hM,hβ,hpiece⟩ := P.slope _ hs
      simp only [A,ite_eq_left hs]
      exact MarkedLimit.mean reg hf hR hg ha hs' hT hM hβ hpiece ht.le measurableSet_Ico
        Ioo_subset_Ico_self Ico_subset_Icc_self obs hx hz hfit
    have hflat := MarkedFlat.negligible reg hR hg ha
      (ScanBlocks.threshold_ratio reg.level hz 0) hl hr (P.flat e he hs)
      measurableSet_Ico Ico_subset_Icc_self obs' hfit' |>.1
    simp only [hdata] at hflat
    simp only [A,ite_eq_right hs,mul_zero,sub_zero]
    exact flat_zero reg.level hflat x
  have hsum := tendsto_finsetSum D hall
  simp only [Finset.sum_const_zero] at hsum
  have hA : ∑ e ∈ D, A e = amplitude γ f S := by
    have eq : D.filter (fun e => e ∈ S) = S := by
      ext e
      exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨P.subset h,h⟩⟩
    unfold A
    rw [← Finset.sum_filter,eq]
    rfl
  have hsplit := split_mean reg hR hg P.partition obs'
    (hfit'.mono fun _ he => he.mono fun _ hX => hX.valid)
  simp only [hdata] at hsplit
  refine hsum.congr' ?_
  filter_upwards [hsplit] with i hi
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,hA,risk,hi]

theorem price (hx : Tendsto (fun i => EndpointPrice.offset (L i) (t i)) atTop atTop)
    (hz : Tendsto (fun i => t i/L i) atTop (𝓝 0))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (EndpointPrice.price (L i) (t i)) X) (fit i X)) :
    Tendsto (fun i => (L i*risk γ f (fit i) (h i) (L i) - exp (-t i/2)*amplitude γ f S) /
      (1+exp (-t i/2))) atTop (𝓝 0) := by
  have hfit' : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (ScanBlocks.threshold (L i)
        (EndpointPrice.offset (L i) (t i)) 0) X) (fit i X) := by
    simpa only [EndpointPrice.threshold_eq]
  have ht := mean reg hf P hg ha obs hx (EndpointPrice.offset_small reg.level hz) hfit'
  refine ht.congr' ?_
  filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
  rw [EndpointPrice.rare_eq hi]
  unfold rare
  field_simp
  ring

theorem fixed (s : ℝ)
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (EndpointPrice.price (L i) s) X) (fit i X)) :
    Tendsto (fun i => L i*risk γ f (fit i) (h i) (L i)) atTop
      (𝓝 (amplitude γ f S * exp (-s/2))) := by
  have hx : Tendsto (fun i => EndpointPrice.offset (L i) s) atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [(tendsto_log_atTop.comp reg.level).eventually
      (eventually_ge_atTop ((y-s)/2))] with i hi
    change (y-s)/2 ≤ log (L i) at hi
    unfold EndpointPrice.offset
    linarith
  have ht := price (t := fun _ => s) reg hf P hg ha obs hx
    (tendsto_const_nhds.div_atTop reg.level) hfit
  have hl := (ht.mul_const (1+exp (-s/2))).add_const (amplitude γ f S * exp (-s/2))
  rw [zero_mul,zero_add] at hl
  refine hl.congr (fun i => ?_)
  rw [div_mul_cancel₀ _ (by positivity),mul_comm (amplitude γ f S),sub_add_cancel]

omit reg hg ha obs in
theorem positive (hS : S.Nonempty) (γ : ℝ) : 0 < amplitude γ f S := by
  refine Finset.sum_pos ?_ hS
  intro e he
  obtain ⟨hl,ht,hr⟩ := P.partition.proper e (P.subset he)
  have hp (x) (hx : x ∈ Icc e.1 e.2) := P.pos.trans_le
    (P.lower x (Icc_subset_Icc hl hr hx))
  have hpos (x) (hx : x ∈ Icc e.1 e.2) : 0 < (ext f x)^γ / (3*√(2*π)) :=
    div_pos (rpow_pos_of_pos (hp x hx) _) (by positivity)
  refine intervalIntegral.integral_pos ht ?_
    (fun x hx => (hpos x (Ioc_subset_Icc_self hx)).le)
    ⟨e.1,left_mem_Icc.mpr ht.le,hpos _ (left_mem_Icc.mpr ht.le)⟩
  exact (hf.dens.cont.continuousOn.rpow_const fun x hx => Or.inl (hp x hx).ne').div_const _

end OracleCount.Penalised.Extreme.Fast.MarkedRisk
