module
public import Penalised.FastSlopeSumScanWitnessLevel
public import Penalised.FastEventGrid
public import Penalised.FastEventCoeff
import Mathlib.Tactic

/-! The two local comparison coefficients have the same limit after
counting the long ends. See oracle/notes/response-profile.md, Two tests
on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitnessMatch
open Real Set Filter Topology MeasureTheory ScanBlocks EventCoeff

variable {f : ℝ → ℝ} {S : Bins} {V Z : ℕ → ℝ}
  {d M γ ε A B C T δ ρ τ L η z μ m₁ m₂ j v : ℝ}

def upper (r η : ℝ) := (kappa r+η)/(r-η)/(1-η)
def lower (r η : ℝ) := (kappa r-η)*(1-η)^2*((1-η)/(r+η)-η)

theorem kappa_mono {r s : ℝ} (h : r ≤ s) : kappa r ≤ kappa s :=
  div_le_div_of_nonneg_right h (by positivity)

theorem small (hd : 0 < d) (hM : 0 < M) (he : 0 < ε) :
    ∃ η ∈ Ioo 0 d, η ≤ kappa (2*d) ∧ η ≤ 1/2 ∧ ∀ ρ ∈ Icc (2*d) M,
      0 ≤ (1-η)/(ρ+η)-η ∧ upper ρ η - lower ρ η ≤ ε := by
  let E := Icc (2*d) M ×ˢ Icc 0 (min d (1/2))
  let g : ℝ × ℝ → ℝ := fun p => upper p.1 p.2 - lower p.1 p.2
  have hc : ContinuousOn g E := by
    intro p hp
    have h₁ : 0 < p.1-p.2 := by linarith only [hp.1.1,hp.2.2.trans (min_le_left ..),hd]
    have h₂ : 0 < p.1+p.2 := by linarith only [hp.1.1,hp.2.1,hd]
    have h₃ : 0 < 1-p.2 := by linarith only [hp.2.2.trans (min_le_right ..)]
    apply ContinuousAt.continuousWithinAt
    unfold g upper lower kappa
    fun_prop (disch := first | positivity | exact h₁.ne' | exact h₂.ne' | exact h₃.ne')
  obtain ⟨a,ha,hg⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ε he
  let η := min (min (a/2) (d/2)) (min (1/2) (min (kappa (2*d)) ((1/2)/(M+1))))
  have hη : 0 < η := by unfold η kappa; positivity
  have ha' : η < a := ((min_le_left ..).trans (min_le_left ..)).trans_lt (half_lt_self ha)
  have hd' : η < d := ((min_le_left ..).trans (min_le_right ..)).trans_lt (half_lt_self hd)
  have hu : η ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
  have ht : η ≤ min (kappa (2*d)) ((1/2)/(M+1)) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨η,⟨hη,hd'⟩,ht.trans (min_le_left ..),hu,fun ρ hρ => ?_⟩
  have hp := lt_of_lt_of_le (by positivity : 0 < 2*d) hρ.1
  constructor
  · rw [sub_nonneg,le_div_iff₀ (by positivity)]
    calc
      _ ≤ η*(M+1) := mul_le_mul_of_nonneg_left (by linarith only [hρ.2,hu]) hη.le
      _ ≤ 1/2 := (le_div_iff₀ (by positivity : 0 < M+1)).mp (ht.trans (min_le_right ..))
      _ ≤ _ := by linarith only [hu]
  have hz : g (ρ,0) = 0 := by simp [g,upper,lower,div_eq_mul_inv]
  have h := hg (ρ,η) ⟨hρ,hη.le,le_min hd'.le hu⟩ (ρ,0) ⟨hρ,le_rfl,by positivity⟩ (by
    rw [Prod.dist_eq]
    simpa [Real.dist_eq,abs_of_pos hη] using max_lt ha ha')
  rw [hz,Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans h.le

def edge (δ B : ℝ) := 2*(1+B/δ)
def rem (M C τ : ℝ) := (2+kappa M)*C/τ
def waste (δ L : ℝ) := (1+L^4/δ)/L^6/L^4

private theorem penalty (hM : 0 < M) (hC : 0 ≤ C) (ht : 0 < τ) (hL : 0 < L)
    (hr : ρ ≤ M) (hj : j ≤ 1) (hz : 0 ≤ z) :
    (1+(kappa ρ+j)*rare z)*(C/L^6) ≤ τ*(rem M C τ/L^6) := by
  have hu : rare z ≤ 1 := exp_le_one_iff.mpr (by linarith only [hz])
  have hk : 0 ≤ kappa M := by unfold kappa; positivity
  have h : (kappa ρ+j)*rare z ≤ kappa M+1 := (mul_le_mul_of_nonneg_right
    (add_le_add (kappa_mono hr) hj) (show 0 ≤ rare z from (exp_pos _).le)).trans
    (mul_le_of_le_one_right (by positivity) hu)
  refine (mul_le_mul_of_nonneg_right
    (by linarith only [h] : 1+(kappa ρ+j)*rare z ≤ 2+kappa M) (by positivity)).trans_eq ?_
  unfold rem
  field_simp

private theorem upper_bound (hM : 0 < M) (hC : 0 ≤ C) (ht : 0 < τ) (hL : 0 < L)
    (hr : ρ ≤ M) (hj : η ≤ 1/2) (hz : 0 ≤ z) (hη : 0 < η) (hr' : η < ρ)
    (hv : (1-η)*τ ≤ v)
    (hu : v*m₁ ≤ (kappa ρ+η)*rare z*τ*(1/(ρ-η)) + (1+(kappa ρ+η)*rare z)*(C/L^6)) :
    m₁ ≤ upper ρ η * rare z + 2*(rem M C τ/L^6) := by
  have hj' : 0 < 1-η := by linarith only [hj]
  have hP := penalty hM hC ht hL hr (by linarith only [hj] : η ≤ 1) hz
  have hk : 0 ≤ rem M C τ/L^6 := by unfold rem kappa; positivity
  have hp := hη.trans hr'
  have hdiff := sub_pos.mpr hr'
  have hmain : (1-η)*τ*(upper ρ η*rare z) = (kappa ρ+η)*rare z*τ*(1/(ρ-η)) := by
    unfold upper
    field_simp
  apply le_of_mul_le_mul_left _ (mul_pos hj' ht)
  rcases le_total m₁ 0 with hs|hs
  · exact mul_le_mul_of_nonneg_left (hs.trans (by unfold upper rare kappa; positivity))
      (mul_pos hj' ht).le
  rw [mul_add,hmain]
  refine (mul_le_mul_of_nonneg_right hv hs).trans (hu.trans (add_le_add le_rfl (hP.trans ?_)))
  linarith only [mul_le_mul_of_nonneg_right hj (mul_nonneg ht.le hk),mul_nonneg ht.le hk]

private theorem lower_bound (hM : 0 < M) (hC : 0 ≤ C) (ht : 0 < τ) (hL : 0 < L)
    (hr : ρ ≤ M) (hρ : 0 < ρ) (hj : η ≤ 1/2) (hz : 0 ≤ z) (hη : 0 < η)
    (hκ : η ≤ kappa ρ) (hv : (1-η)*τ ≤ v) (hm : 1-η ≤ μ)
    (hn : waste δ L ≤ η) (he : edge δ B/L^4 ≤ η) (hd : 0 ≤ (1-η)/(ρ+η)-η)
    (hl : (kappa ρ-η)*rare z*v*
      (μ*((L^4-(1+L^4/δ)/L^6)/(ρ+η)-2*(1+B/δ))/L^4) ≤
      τ*(m₂+2*(1+B/δ)/L^4)+(1+(kappa ρ-η)*rare z)*(C/L^6)) :
    lower ρ η * rare z ≤ m₂ + edge δ B/L^4 + rem M C τ/L^6 := by
  have hj' : 0 < 1-η := by linarith only [hj]
  have hP := penalty hM hC ht hL hr (by linarith only [hη] : -η ≤ 1) hz
  rw [← sub_eq_add_neg] at hP
  have hcount : (1-η)/(ρ+η) - η ≤
      ((L^4-(1+L^4/δ)/L^6)/(ρ+η)-2*(1+B/δ))/L^4 := by
    have hq : 1-η ≤ 1 - waste δ L := sub_le_sub_left hn _
    refine (sub_le_sub (div_le_div_of_nonneg_right hq (by positivity : 0 ≤ ρ+η)) he).trans_eq ?_
    unfold waste edge
    field_simp
  have hweight := mul_le_mul hm hcount hd (hj'.le.trans hm)
  rw [← mul_div_assoc] at hweight
  have ha := mul_nonneg (sub_nonneg.mpr hκ) (show 0 ≤ rare z from (exp_pos _).le)
  apply le_of_mul_le_mul_left _ ht
  rw [show τ*(lower ρ η * rare z) = (kappa ρ-η)*rare z*((1-η)*τ)*
    ((1-η)*((1-η)/(ρ+η)-η)) by unfold lower;ring]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hv ha) hweight
    (mul_nonneg hj'.le hd) (mul_nonneg ha ((mul_pos hj' ht).le.trans hv))).trans (hl.trans ?_)
  unfold edge
  rw [mul_add τ (m₂+_)]
  exact add_le_add le_rfl hP

private theorem negligible (hL : Tendsto V atTop atTop) (δ B M C τ : ℝ) :
    Tendsto (fun i => waste δ (V i)) atTop (𝓝 0) ∧
    Tendsto (fun i => V i * (edge δ B/(V i)^4 + 3*(rem M C τ/(V i)^6))) atTop (𝓝 0) := by
  have hdiv (k : ℕ) (hk : k ≠ 0) (a : ℝ) : Tendsto (fun i => a/(V i)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp hL)
  constructor
  · have ht := (hdiv 10 (by decide) 1).add (hdiv 6 (by decide) (1/δ))
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
    unfold waste
    rw [add_div,add_div,div_eq_mul_inv 1 δ,div_eq_mul_inv ((V i)^4) δ]
    field_simp
  have ht := (hdiv 3 (by decide) (edge δ B)).add (hdiv 5 (by decide) (3*rem M C τ))
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
  field_simp

/-- Compare two fits using only their two scalar count inequalities. The
uniform coefficient tolerance is chosen before the window length, trim
width or exceptional probabilities. -/
theorem uniform (hL : Tendsto V atTop atTop)
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (hA : 0 < MarkedRisk.amplitude γ f S) (hd : 0 < d) (hM : 0 < M) (he : 0 < ε) :
    ∃ η ∈ Ioo 0 d, η ≤ kappa (2*d) ∧ ∀ τ > (0:ℝ), ∀ δ > (0:ℝ), ∀ B ≥ (0:ℝ),
    ∀ T ≥ (0:ℝ), ∀ C ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ ρ ∈ Icc (2*d) M,
    ∀ z ≥ LocateProbe.offset Z V i, ∀ μ ∈ Icc (1-T/(V i)^9) 1, ∀ m₁ m₂ : ℝ,
    let L := V i
    let v := volume.real (EventGrid.grid τ L)
    let a := (kappa ρ-η)*rare z
    let b := (kappa ρ+η)*rare z
    v*m₁ ≤ b*τ*(1/(ρ-η)) + (1+b)*(C/L^6) →
    a*v*(μ*((L^4-(1+L^4/δ)/L^6)/(ρ+η)-2*(1+B/δ))/L^4) ≤
      τ*(m₂+2*(1+B/δ)/L^4)+(1+a)*(C/L^6) →
    L*(m₁-m₂) ≤ ε*PressurePair.width γ f S Z V i := by
  obtain ⟨η,hη,hκ,hj,htest⟩ := small hd hM (by positivity : 0 < ε*MarkedRisk.amplitude γ f S/2)
  refine ⟨η,hη,hκ,?_⟩
  intro τ hτ δ _ B _ T _ C hC
  have hdiv (k : ℕ) (hk : k ≠ 0) (a : ℝ) : Tendsto (fun i => a/(V i)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp hL)
  obtain ⟨hw,hr⟩ := negligible hL δ B M C τ
  have hv := EventGrid.fraction hL hτ
  filter_upwards [hL.eventually (eventually_gt_atTop 0),ho.eventually (eventually_ge_atTop 0),
    hw.eventually (gt_mem_nhds hη.1),hr.eventually (gt_mem_nhds (half_pos he)),
    (hdiv 4 (by decide) (edge δ B)).eventually (gt_mem_nhds hη.1),
    (hdiv 9 (by decide) T).eventually (gt_mem_nhds hη.1),
    hv.eventually (lt_mem_nhds (sub_lt_self 1 hη.1))]
    with i hpos hoff hw' hr' hb ht hv' ρ hρ z hz μ hm m₁ m₂ L v a b hu hl
  have hv₀ : (1-η)*τ ≤ v := (le_div_iff₀ hτ).mp hv'.le
  have hμ : 1-η ≤ μ := (sub_le_sub_left ht.le _).trans hm.1
  have hρ' := lt_of_lt_of_le (by positivity : 0 < 2*d) hρ.1
  have hsmall := htest ρ hρ
  have hupper := upper_bound hM hC hτ hpos hρ.2 hj (hoff.trans hz) hη.1
    (by linarith only [hρ.1,hη.2,hd] : η < ρ) hv₀ hu
  have hlower := lower_bound hM hC hτ hpos hρ.2 hρ' hj (hoff.trans hz) hη.1
    (hκ.trans (kappa_mono hρ.1)) hv₀ hμ hw'.le hb.le hsmall.1 hl
  have hrare : rare z ≤ PressurePair.width γ f S Z V i / MarkedRisk.amplitude γ f S / V i :=
    (show rare z ≤ rare (LocateProbe.offset Z V i) from exp_le_exp.mpr
      (by linarith only [hz])).trans (SlopeSumScanWitnessLevel.scale hA hpos Z)
  have hmain : V i * ((upper ρ η-lower ρ η)*rare z) ≤ ε/2*PressurePair.width γ f S Z V i := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hsmall.2 hrare
      (show 0 ≤ rare z from (exp_pos _).le) (by positivity)) hpos.le).trans_eq ?_
    field_simp
  have hd₀ : 1 ≤ PressurePair.width γ f S Z V i := by
    unfold PressurePair.width MarkedResponse.scale
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have herr := hr'.le.trans (le_mul_of_one_le_right (half_pos he).le hd₀)
  dsimp only [L]
  linarith only [mul_le_mul_of_nonneg_left hupper hpos.le,
    mul_le_mul_of_nonneg_left hlower hpos.le,hmain,herr]

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitnessMatch
