module
public import Penalised.FastTransfer
import Mathlib.Tactic

/-! Compactness for price ratios whose lower limit is at least one. -/
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Filter Real Set Topology

/-- It suffices to check each finite limiting price and the case of diverging
prices on finer filters. The original price need not have a limit. -/
theorem eventually_of_price_limits {ι : Type*} {l : Filter ι} {p : ι → ℝ} {P : ι → Prop}
    (hp : ∀ x < (1:ℝ), ∀ᶠ i in l, x < p i)
    (hfin : ∀ (l' : Filter ι), l' ≤ l → ∀ s : ℝ, 1 ≤ s → Tendsto p l' (𝓝 (s^3)) → ∀ᶠ i in l', P i)
    (hinf : ∀ (l' : Filter ι), l' ≤ l → Tendsto p l' atTop → ∀ᶠ i in l', P i) :
    ∀ᶠ i in l, P i := by
  -- On the filter of counterexamples, every bounded price range is transient.
  let F := l ⊓ 𝓟 {i | ¬ P i}
  have hle : F ≤ l := inf_le_left
  have hbad : ∀ᶠ i in F, ¬ P i :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi)
  have ht : Tendsto p F atTop := by
    refine tendsto_atTop.mpr fun R => ?_
    by_contra h
    have hfreq : ∃ᶠ i in F, p i ∈ Icc (0:ℝ) R :=
      ((not_eventually.mp h).and_eventually ((hp 0 zero_lt_one).filter_mono hle)).mono
        fun _ hi => ⟨hi.2.le,(lt_of_not_ge hi.1).le⟩
    obtain ⟨t,_,hc⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hfreq
    let G := comap p (𝓝 t) ⊓ F
    have : NeBot G := neBot_inf_comap_iff_map'.mpr hc
    have hgf : G ≤ F := inf_le_right
    have hgl := hgf.trans hle
    have hlim : Tendsto p G (𝓝 t) := tendsto_iff_comap.mpr inf_le_left
    have ht1 : 1 ≤ t := by
      by_contra! hlt
      obtain ⟨x,htx,hx⟩ := exists_between hlt
      obtain ⟨i,hi,hj⟩ := ((hlim.eventually (gt_mem_nhds htx)).and
        ((hp x hx).filter_mono hgl)).exists
      exact hi.not_ge hj.le
    let s := t^(1/3:ℝ)
    have hs : 1 ≤ s := one_le_rpow ht1 (by norm_num)
    have hs3 : s^3 = t := by
      unfold s
      rw [← rpow_mul_natCast (zero_le_one.trans ht1)]
      norm_num
    obtain ⟨i,hi,hj⟩ := ((hfin G hgl s hs (by rwa [hs3])).and (hbad.filter_mono hgf)).exists
    exact hj hi
  exact (eventually_inf_principal.mp (hinf F hle ht)).mono fun _ hi =>
    Classical.byContradiction fun h => h (hi h)

end OracleCount.Penalised.Extreme.Fast
