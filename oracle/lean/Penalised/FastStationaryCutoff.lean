module
public import Penalised.FastStationaryClock
import Mathlib.Tactic

/-! Control of the displaced upper cutoff by a scan over longer durations. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryCutoff
open MeasureTheory ProbabilityTheory Filter Topology Set Real ScanBlocks
open StationaryClock ScanRescale OracleCount.Penalised.Local

variable {T L x o c B q p H : ℝ}

/-- All starts in the cell with a duration above 1/H can be charged to a
single scan of length 2H on a Wiener path run H times faster. -/
theorem compare (hH : 0 < H) (ho : 0 ≤ o) (ht : T ≤ 1) (hc : 0 ≤ c)
    (hp : 1/H ≤ p) (hq : q ≤ 1) (hv : 4 ≤ ScanBlocks.threshold L x 0) (B : ℝ) :
    (wiener.prod wiener).real (capped T L x o c B q) ≤
      (wiener.prod wiener).real (capped T L x o c B p) +
        8*scanConst*H*kernel (ScanBlocks.threshold L x 0) := by
  let v := ScanBlocks.threshold L x 0
  have hv' : 0 ≤ v := by unfold v; linarith
  have hu : 2 ≤ √v := (le_sqrt (by norm_num) hv').mpr
    (by change (2:ℝ)^2 ≤ ScanBlocks.threshold L x 0; linarith only [hv])
  let E := scan (hit (√v)) (H*o) (2*H) 1
  let F := scale H ∘ (@Prod.snd Path Path)
  have hF : MeasurePreserving F (wiener.prod wiener) wiener :=
    (scale_law hH).comp measurePreserving_snd
  have hm : (wiener.prod wiener).real (F ⁻¹' E) ≤ 8*scanConst*H*kernel v := by
    have hE : MeasurableSet E := ScanCapped.scan_meas ..
    rw [hF.measureReal_preimage hE.nullMeasurableSet]
    unfold E
    refine (wiener_scan hu _ _ _ (mul_nonneg hH.le ho) (by positivity : 0 < 2*H)
      (le_refl 1)).trans_eq ?_
    rw [sq_sqrt hv',kernel]
    ring
  have hs : capped T L x o c B q ⊆ capped T L x o c B p ∪ (F ⁻¹' E) := by
    rintro W ⟨t,ht',hb,d,hd,hw⟩
    by_cases hd' : d ≤ p
    · exact Or.inl ⟨t,ht',hb,d,⟨hd.1,hd'⟩,hw⟩
    have h₁ : 1 ≤ H*d := by
      rw [mul_comm]
      exact (div_le_iff₀ hH).mp (hp.trans (le_of_not_ge hd'))
    have hd₀ := (show 0 < width L from exp_pos _).le.trans hd.1
    have hs₀ := add_nonneg ho ht'.1
    have he : floorAt T W.1 ≤ W.1 t := by
      change ScanArgmin.level (ScanExtend.restrict T W.1) ≤ W.1 t
      exact csInf_le (isCompact_univ.image (ScanExtend.restrict T W.1).continuous).bddBelow
        ⟨⟨t,ht'⟩,mem_univ _,rfl⟩
    have hy := mul_nonneg hc (mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr he))
    have hx : v < (W.2 (o+t+d)-W.2 (o+t))^2/d :=
      lt_of_le_of_lt (add_le_add_right hy (L + 5/3 * log L + x)) hw
    right
    refine ⟨H*(o+t),H*d,mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right ht'.1) hH.le,h₁,?_,?_⟩
    · have h₂ : o+t+d ≤ o+2 := by linarith [ht'.2,hd.2]
      linarith only [mul_le_mul_of_nonneg_left h₂ hH.le]
    apply (ScanCapped.hit_iff (scale H W.2) (H*(o+t)) hv' h₁).mpr
    rw [StationaryClock.score hH _ hs₀ hd₀]
    exact hx
  exact (measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hm))

/-- Any two polynomial upper cutoffs between L^(-8) and 1 differ by
a negligible probability, even before imposing the Wiener minimum test. -/
theorem negligible {L x : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hs : Tendsto (fun i => x i/L i) atTop (𝓝 0)) :
    Tendsto (fun i => 8*scanConst*L i^8*kernel (ScanBlocks.threshold (L i) (x i) 0) /
      rare (x i)) atTop (𝓝 0) := by
  have he := (Real.tendsto_exp_div_pow_atTop 9).comp
    (hl.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have ht : Tendsto (fun i => L i^9 * width (L i)) atTop (𝓝 0) := by
    have hm := he.inv_tendsto_atTop.const_mul (2^9:ℝ)
    rw [mul_zero] at hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
    · filter_upwards [hl.eventually (eventually_ge_atTop 1)] with i h
      have := zero_lt_one.trans_le h
      unfold width
      positivity
    filter_upwards [hl.eventually (eventually_ge_atTop 1)] with i h
    have := zero_lt_one.trans_le h
    calc
      _ ≤ L i^9 * exp (-(L i/2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold width
        exact exp_le_exp.mpr (by linarith [log_nonneg h])
      _ = 2^9 * (exp (L i/2) / (L i/2)^9)⁻¹ := by
        rw [exp_neg, inv_div]
        ring
  have hn := (ht.mul (kernel_limit hl hs 0)).const_mul (8*scanConst)
  rw [zero_mul,mul_zero] at hn
  refine hn.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
  have hw : 0 < width (L i) := exp_pos _
  have hr : 0 < rare (x i) := exp_pos _
  field_simp
  <;> ring

/-- The two-sided marked scan probability with a variable upper cutoff. -/
theorem averaged {L x o T C B q : ℕ → ℝ} {c : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i/L i) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (ht : ∀ i, 0 < T i) (ho : ∀ i, 0 ≤ o i)
    (hg : Tendsto (fun i => L i*T i) atTop atTop)
    (hd : Tendsto (fun i => B i/(L i*T i)) atTop (𝓝 0))
    (hv : Tendsto (fun i => √(L i*T i)*√(8*x i)/B i) atTop (𝓝 0))
    (ht' : ∀ᶠ i in atTop, T i ≤ 1)
    (hq : ∀ᶠ i in atTop, q i ∈ Icc (1/(L i)^8) 1) :
    Tendsto (fun i => (wiener.prod wiener).real
      (capped (T i) (L i) (x i) (o i) (C i) (B i) (q i)) / rare (x i))
      atTop (𝓝 (16*cStar/c^2)) := by
  have ha := ScanCellLimit.averaged_limit hL hx hs hc hC hb ht ho hg hd hv
  simp_rw [raw_eq] at ha
  have h₁ := ha.sub (negligible hL hs)
  have h₂ := ha.add (negligible hL hs)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_ <;>
    filter_upwards [hL.eventually (eventually_ge_atTop 1),hC.eventually (lt_mem_nhds hc),
      ht',hq,ScanCapped.large hL hs 0] with i hl hci hti hqi hi
  all_goals
    have hk : 1/(L i)^6 ∈ Icc (1/(L i)^8) 1 := by
      have hp := zero_lt_one.trans_le hl
      exact ⟨div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ hl (by decide : (6:ℕ) ≤ 8)),
        div_le_self zero_le_one (one_le_pow₀ hl)⟩
    have hr : 0 < rare (x i) := exp_pos _
    have hp := pow_pos hi.1 8
  · rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr
      (compare hp (ho i) hti hci.le hqi.1 hk.2 hi.2 _)) hr.le
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (compare hp (ho i) hti hci.le hk.1 hqi.2 hi.2 _) hr.le

end OracleCount.Penalised.Extreme.Fast.StationaryCutoff
