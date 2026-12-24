module

public import SharpRisk.Weak
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Phase pricing is continuous in the two L² inputs, uniformly over phase. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def phasePrice (P : ℝ → ℝ) (θ a v : ℝ) :=
  (|a| * v^2)^(2/3:ℝ) * P (θ + log (a^2/v^2)/3)

variable {P : ℝ → ℝ} {s M : ℝ}

private lemma boundP (hp : Continuous P) (hs : 0 < s) (hper : Function.Periodic P s) :
    ∃ M, 0 ≤ M ∧ ∀ x, |P x| ≤ M := by
  obtain ⟨M,hM⟩ := (hper.compact_of_continuous hs.ne' hp).exists_bound_of_continuousOn
    continuous_id.continuousOn
  have h : ∀ x, |P x| ≤ M := fun x => by simpa using hM (P x) (mem_range_self x)
  exact ⟨M, (abs_nonneg _).trans (h 0), h⟩

private lemma price_bdd (_hM0 : 0 ≤ M) (hM : ∀ x, |P x| ≤ M) (θ a v : ℝ) :
    |phasePrice P θ a v| ≤ (a^2+v^2)*M := by
  unfold phasePrice
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (|a| * v^2)^(2/3:ℝ))]
  refine mul_le_mul ?_ (hM _) (abs_nonneg _) (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ |a| * v^2)]
  norm_num [mul_pow]
  rw [show (a^2+v^2)^3 = (a^2+v^2)*(a^2+v^2)^2 by ring]
  gcongr <;> nlinarith

private lemma price_lim (hp : Continuous P) (hM : ∀ x, |P x| ≤ M)
    {a v t : ℝ} {u w θ : ℕ → ℝ}
    (ha : Tendsto u atTop (𝓝 a)) (hv : Tendsto w atTop (𝓝 v)) (ht : Tendsto θ atTop (𝓝 t)) :
    Tendsto (fun n => phasePrice P (θ n) (u n) (w n)) atTop (𝓝 (phasePrice P t a v)) := by
  have hw := (ha.abs.mul (hv.pow 2)).rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 2/3))
  by_cases h : a ≠ 0 ∧ v ≠ 0
  · exact hw.mul (hp.continuousAt.tendsto.comp (ht.add
      ((((ha.pow 2).div (hv.pow 2) (pow_ne_zero _ h.2)).log
        (div_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ h.2))).div_const 3)))
  have he : (|a| *v^2)^(2/3:ℝ) = 0 := by
    push Not at h
    by_cases ha : a = 0
    · simp [ha, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
    · simp [h ha, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  rw [phasePrice, he, zero_mul, tendsto_zero_iff_abs_tendsto_zero]
  have hl := hw.mul_const M
  rw [he,zero_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => abs_nonneg _) ?_
  intro n
  simp only [Function.comp_apply, phasePrice, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (|u n| * w n^2)^(2/3:ℝ))]
  exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

private lemma price_diff (hp : Continuous P) (hs : 0 < s) (hper : Function.Periodic P s)
    {a v : ℝ} {u w : ℕ → ℝ} (θ : ℕ → ℝ)
    (ha : Tendsto u atTop (𝓝 a)) (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => |phasePrice P (θ n) (u n) (w n) - phasePrice P (θ n) a v|) atTop (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := boundP hp hs hper
  let g n := θ n - (⌊θ n/s⌋:ℝ)*s
  have hg (n) : g n ∈ Icc 0 s := by
    have h1 := (le_div_iff₀ hs).mp (Int.floor_le (θ n/s))
    have h2 := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (θ n/s))
    unfold g
    constructor <;> linarith
  have he (n) (a v : ℝ) : phasePrice P (θ n) a v = phasePrice P (g n) a v := by
    rw [phasePrice, phasePrice, show g n+log (a^2/v^2)/3 =
      (θ n+log (a^2/v^2)/3) - ⌊θ n/s⌋ • s by rw [zsmul_eq_mul]; unfold g; ring,
      hper.sub_zsmul_eq]
  simp_rw [he]
  intro U hU
  by_contra hbad
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨r,_,ψ,hψ,hr⟩ := isCompact_Icc.tendsto_subseq (fun n => hg (φ n))
  have hσ := (hφ.comp hψ).tendsto_atTop
  have lim := ((price_lim hp hM (ha.comp hσ) (hv.comp hσ) hr).sub
    (price_lim hp hM (t := r) (a := a) (v := v) tendsto_const_nhds tendsto_const_nhds hr)).abs
  rw [sub_self, abs_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually hU).exists
  exact hb (ψ n) hn

variable {μ : Measure ℝ} {a v : ℝ → ℝ} {u w : ℕ → ℝ → ℝ}

lemma phasePrice_integrable (hp : Continuous P) (hs : 0 < s) (hper : Function.Periodic P s)
    (ha : Integrable a μ) (ha2 : Integrable (fun x => a x^2) μ)
    (hv : Integrable v μ) (hv2 : Integrable (fun x => v x^2) μ) (θ : ℝ) :
    Integrable (fun x => phasePrice P θ (a x) (v x)) μ := by
  obtain ⟨M,hM0,hM⟩ := boundP hp hs hper
  refine ((ha2.add hv2).mul_const M).mono' ?_ (ae_of_all _ fun x => ?_)
  · have ha' := ha.aestronglyMeasurable.aemeasurable
    have hv' := hv.aestronglyMeasurable.aemeasurable
    unfold phasePrice
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_eq_abs]
    exact price_bdd hM0 hM _ _ _

private lemma sq_int (ha : Integrable a μ) (ha2 : Integrable (fun x => a x^2) μ)
    (hv : Integrable v μ) (hv2 : Integrable (fun x => v x^2) μ) :
    Integrable (fun x => (a x-v x)^2) μ :=
  (((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha2).sub
    ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr hv2)).integrable_sq

private lemma sq_lim [IsFiniteMeasure μ] (hi : ∀ n, Integrable (fun x => (u n x-a x)^2) μ)
    (hl : Tendsto (fun n => ∫ x, (u n x-a x)^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ u atTop a := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε he
  have hlim := hl.div_const (ε^2)
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => measureReal_nonneg) ?_
  intro n
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => sq_nonneg _)) (hi n) (ε^2))
  intro x hx
  rw [mem_ofPred,Real.dist_eq] at hx
  exact (pow_le_pow_left₀ he.le hx 2).trans_eq (sq_abs _)

private lemma price_seq [IsFiniteMeasure μ]
    (hp : Continuous P) (hs : 0 < s) (hper : Function.Periodic P s)
    (ha : Integrable a μ) (ha2 : Integrable (fun x => a x^2) μ)
    (hv : Integrable v μ) (hv2 : Integrable (fun x => v x^2) μ)
    (hu : ∀ n, Integrable (u n) μ) (hu2 : ∀ n, Integrable (fun x => u n x^2) μ)
    (hw : ∀ n, Integrable (w n) μ) (hw2 : ∀ n, Integrable (fun x => w n x^2) μ)
    (hu' : Tendsto (fun n => ∫ x, (u n x-a x)^2 ∂μ) atTop (𝓝 0))
    (hw' : Tendsto (fun n => ∫ x, (w n x-v x)^2 ∂μ) atTop (𝓝 0))
    (θ : ℕ → ℝ) :
    Tendsto (fun n => ∫ x, |phasePrice P (θ n) (u n x) (w n x) -
      phasePrice P (θ n) (a x) (v x)| ∂μ) atTop (𝓝 0) := by
  have hi n := sq_int (hu n) (hu2 n) ha ha2
  have hj n := sq_int (hw n) (hw2 n) hv hv2
  intro U hU
  by_contra hbad
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨ψ,hψ,hψa⟩ := ((sq_lim hi hu').comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ,hχ,hχv⟩ := ((sq_lim hj hw').comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  let σ := φ ∘ ψ ∘ χ
  have hσ : Tendsto σ atTop atTop := (hφ.comp (hψ.comp hχ)).tendsto_atTop
  obtain ⟨M,hM0,hM⟩ := boundP hp hs hper
  let H x := 3*M*(a x^2+v x^2)
  let V n x := (u n x-a x)^2+(w n x-v x)^2
  let G n x := H x + 2*M*V (σ n) x
  let F n x := |phasePrice P (θ (σ n)) (u (σ n) x) (w (σ n) x) -
      phasePrice P (θ (σ n)) (a x) (v x)|
  have hH : Integrable H μ := (ha2.add hv2).const_mul _
  have hV n : Integrable (V n) μ := (hi n).add (hj n)
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    apply SharpRisk.pratt (G := G) (G' := H)
    · intro n
      exact (((phasePrice_integrable hp hs hper (hu _) (hu2 _) (hw _) (hw2 _) _).sub
        (phasePrice_integrable hp hs hper ha ha2 hv hv2 _)).abs).aestronglyMeasurable
    · exact fun n => hH.add ((hV _).const_mul _)
    · exact hH
    · exact fun n => ae_of_all _ fun x => abs_nonneg _
    · intro n
      apply ae_of_all
      intro x
      refine (abs_sub _ _).trans ((add_le_add (price_bdd hM0 hM _ _ _) (price_bdd hM0 hM _ _ _)).trans ?_)
      unfold G H V
      linarith only [mul_le_mul_of_nonneg_right (sq_nonneg (u (σ n) x-2*a x)) hM0,
        mul_le_mul_of_nonneg_right (sq_nonneg (w (σ n) x-2*v x)) hM0]
    · filter_upwards [hψa,hχv] with x hx hy
      exact price_diff hp hs hper (θ ∘ σ) (hx.comp hχ.tendsto_atTop) hy
    · filter_upwards [hψa,hχv] with x hx hy
      have hx' : Tendsto (fun n => u (σ n) x) atTop (𝓝 (a x)) := hx.comp hχ.tendsto_atTop
      have hy' : Tendsto (fun n => w (σ n) x) atTop (𝓝 (v x)) := hy
      have hl := (((hx'.sub_const (a x)).pow 2).add ((hy'.sub_const (v x)).pow 2)).const_mul (2*M)
      simpa using hl.const_add (H x)
    · have ht := (((hu'.add hw').comp hσ).const_mul (2*M)).const_add (∫ x, H x ∂μ)
      simp only [add_zero, mul_zero, Function.comp_apply] at ht
      refine ht.congr ( fun n => ?_)
      unfold G
      rw [integral_add hH ((hV _).const_mul _), integral_const_mul (2*M)]
      unfold V
      rw [integral_add (hi _) (hj _)]
  rw [integral_zero] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually hU).exists
  exact hb (ψ (χ n)) hn

/-- Uniformity in the phase does not require any convergence of the phases themselves. -/
theorem price_continuity (hp : Continuous P) (hs : 0 < s) (hper : Function.Periodic P s)
    (ha : IntervalIntegrable a volume 0 1) (ha2 : IntervalIntegrable (fun x => a x^2) volume 0 1)
    (hv : IntervalIntegrable v volume 0 1) (hv2 : IntervalIntegrable (fun x => v x^2) volume 0 1)
    (hu : ∀ n, IntervalIntegrable (u n) volume 0 1)
    (hu2 : ∀ n, IntervalIntegrable (fun x => u n x^2) volume 0 1)
    (hw : ∀ n, IntervalIntegrable (w n) volume 0 1)
    (hw2 : ∀ n, IntervalIntegrable (fun x => w n x^2) volume 0 1)
    (hu' : Tendsto (fun n => ∫ x in (0:ℝ)..1, (u n x-a x)^2) atTop (𝓝 0))
    (hw' : Tendsto (fun n => ∫ x in (0:ℝ)..1, (w n x-v x)^2) atTop (𝓝 0))
    (θ : ℕ → ℝ) :
    Tendsto (fun n => ∫ x in (0:ℝ)..1, |phasePrice P (θ n) (u n x) (w n x) -
      phasePrice P (θ n) (a x) (v x)|) atTop (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le zero_le_one] at hu' hw' ⊢
  exact price_seq hp hs hper ha.1 ha2.1 hv.1 hv2.1 (fun n => (hu n).1) (fun n => (hu2 n).1)
    (fun n => (hw n).1) (fun n => (hw2 n).1) hu' hw' θ

theorem price_integrals (hp : Continuous P) (hs : 0 < s) (hper : Function.Periodic P s)
    (ha : IntervalIntegrable a volume 0 1) (ha2 : IntervalIntegrable (fun x => a x^2) volume 0 1)
    (hv : IntervalIntegrable v volume 0 1) (hv2 : IntervalIntegrable (fun x => v x^2) volume 0 1)
    (hu : ∀ n, IntervalIntegrable (u n) volume 0 1)
    (hu2 : ∀ n, IntervalIntegrable (fun x => u n x^2) volume 0 1)
    (hw : ∀ n, IntervalIntegrable (w n) volume 0 1)
    (hw2 : ∀ n, IntervalIntegrable (fun x => w n x^2) volume 0 1)
    (hu' : Tendsto (fun n => ∫ x in (0:ℝ)..1, (u n x-a x)^2) atTop (𝓝 0))
    (hw' : Tendsto (fun n => ∫ x in (0:ℝ)..1, (w n x-v x)^2) atTop (𝓝 0))
    (θ : ℕ → ℝ) :
    Tendsto (fun n => (∫ x in (0:ℝ)..1, phasePrice P (θ n) (u n x) (w n x)) -
      (∫ x in (0:ℝ)..1, phasePrice P (θ n) (a x) (v x))) atTop (𝓝 0) := by
  have h := price_continuity hp hs hper ha ha2 hv hv2 hu hu2 hw hw2 hu' hw' θ
  simp only [intervalIntegral.integral_of_le zero_le_one] at h ⊢
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => abs_nonneg _) ?_
  intro n
  simp only [Function.comp_apply]
  rw [← integral_sub (phasePrice_integrable hp hs hper (hu n).1 (hu2 n).1 (hw n).1 (hw2 n).1 _)
    (phasePrice_integrable hp hs hper ha.1 ha2.1 hv.1 hv2.1 _)]
  exact abs_integral_le_integral_abs

end OracleCount.HaarRisk
