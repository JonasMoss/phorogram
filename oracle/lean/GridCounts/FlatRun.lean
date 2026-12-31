module
public import GridCounts.FlatChain
public import GridCounts.FlatScale
public import GridCounts.WindowCountTail
import Mathlib.Tactic

/-! # A short-run estimate uniform in the slope bound

For oracle/notes/ratio-one-general.md, §3, Lemma 2(ii). The exceptional
sets count chains on the original sample. Only the units of the
transition bound change. The threshold in n may depend on R.
-/

open MeasureTheory Set Real Filter Asymptotics
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem flat_run_bound {m : ℝ} (hm : 0 < m) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {T G : ℕ → ℝ},
      Tendsto (fun n => G n/T n) atTop atTop → (∀ᶠ n in atTop, 0 < T n) →
      ((fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T) →
      ∀ {R δ : ℝ}, 1 ≤ R → δ*R*√R = 1 →
      ∀ᶠ n in atTop, ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
        {a : ℝ} {N : ℕ} (h : SampleChainGrid f n N a (T n) (G n) m),
        (densLaw f).real (Ioc a (a+N/G n)) ≤ 1/2 → ∀ s d : ℕ,
          (iidLaw (densLaw f) n).real
            (draw n ⁻¹' h.bins.runEvent (c*R^((3:ℝ)/5)) (9*δ) 0 s d) ≤
            C*(N:ℝ)^2*(√N*exp (log 16*s-2*d)) := by
  obtain ⟨C,c,hC,hc,_,hr⟩ := ChainBins.iid_chains_uniform hm
    (by norm_num : (0:ℝ) ≤ 9) 0
  refine ⟨C,c,hC,hc,?_⟩
  intro T G hL hT hsmall R δ hR hd
  have hr' := zero_lt_one.trans_le hR
  have hh : ∀ᶠ n in atTop, 0 < T n*√R := hT.mono fun n hn => by positivity
  filter_upwards [hr (hL.atTop_mul_const hr') hh (flat_growth hR hL hT hsmall)] with n hn
  intro f _ a N h hp s d
  let g := h.bins.flatScale hr'
  have hl := div_pos h.hG h.hT
  have he := hn (densLaw f) g (β := 0) (by simp) measurableSet_Ioc hp h.region_subset s d
  refine (measureReal_mono (preimage_mono (h.bins.runEvent_flat hl hr' hd))).trans ?_
  refine le_trans ?_ (he.trans ?_)
  · unfold ChainBins.runEvent
    rw [preimage_iUnion]
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [preimage_iUnion₂]
    exact measureReal_biUnion_finset_le _ _
  · have hN : G n/T n*R*((N:ℝ)/(G n/T n)/R) = N := by
      rw [← div_mul_eq_div_div, mul_div_cancel₀ _ (mul_pos hl hr').ne']
    rw [hN,Nat.floor_natCast,sq]
    have hh : g.starts ≤ N := h.starts_le
    have hc' := zero_le_one.trans hC
    gcongr

end OracleCount.GridCone
