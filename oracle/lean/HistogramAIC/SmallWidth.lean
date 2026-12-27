module
public import HistogramAIC.Regret
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Least squares below the cube-root width. See oracle/notes/count-optimism.md,
section 7. These are deterministic and expectation arguments. The sample scan
estimates, concentration over counts and rare-pair probabilities are on paper. -/

open Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.SmallWidth

/-- Multiplying approximation error by r³ multiplies the optimum by r.
A two-sided test of this lower bound identifies the approximation error of
any recovering sequence, including at the boundary supporting price. -/
theorem bias_limit {B S : ℕ → ℝ} {D : ℝ}
    (hs : Tendsto S atTop (𝓝 D))
    (ht : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, r*D - ε ≤ S n + (r^3-1)*B n) :
    Tendsto B atTop (𝓝 (D/3)) := by
  have hc (b : ℝ) : Continuous (fun r : ℝ => (r^2+r+1)*b) := by fun_prop
  rw [tendsto_order]
  constructor
  · intro b hb
    have hr : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), (r^2+r+1)*b < D :=
      ((hc b).continuousWithinAt : ContinuousWithinAt (fun r : ℝ => (r^2+r+1)*b) (Set.Ioi 1) 1).eventually
        (gt_mem_nhds (by linarith))
    obtain ⟨r,hb',hr⟩ := (hr.and self_mem_nhdsWithin).exists
    change 1 < r at hr
    have h : 0 < r*D - D - (r^3-1)*b := by
      linarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hb')]
    let ε := (r*D - D - (r^3-1)*b) / 3
    have he : 0 < ε := by unfold ε; positivity
    filter_upwards [ht r (by linarith) ε he, hs.eventually (gt_mem_nhds
      (show D < D + ε by linarith))] with n hn hn'
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ r^3-1 by
      nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r^2+r+1 by nlinarith)])
    unfold ε at *
    linarith
  · intro b hb
    have hr : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), D < (r^2+r+1)*b :=
      ((hc b).continuousWithinAt : ContinuousWithinAt (fun r : ℝ => (r^2+r+1)*b) (Set.Iio 1) 1).eventually
        (lt_mem_nhds (by linarith))
    have hp : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
    obtain ⟨r,hb',hpos,hr⟩ := (hr.and (hp.and self_mem_nhdsWithin)).exists
    change r < 1 at hr
    have h : 0 < r*D - D - (r^3-1)*b := by
      linarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hb')]
    let ε := (r*D - D - (r^3-1)*b) / 3
    have he : 0 < ε := by unfold ε; positivity
    filter_upwards [ht r hpos ε he, hs.eventually (gt_mem_nhds
      (show D < D + ε by linarith))] with n hn hn'
    by_contra! hh
    have hm := mul_le_mul_of_nonpos_left hh (show r^3-1 ≤ 0 by
      nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < r^2+r+1 by nlinarith)])
    unfold ε at *
    linarith

/-- At a fixed supporting price p, z is count in units of d, S the unpriced
training cost, B approximation error and X the cross term. All costs use T units. -/
theorem curve {B S X z : ℕ → ℝ} {p D x : ℝ}
    (hs : Tendsto (fun n => S n + p*z n) atTop (𝓝 D))
    (hz : Tendsto z atTop (𝓝 x)) (hx : Tendsto X atTop (𝓝 0))
    (ht : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, r*D - ε ≤ S n + p*z n + (r^3-1)*B n) :
    let loss := fun n => 2*B n - S n + 2*X n
    Tendsto loss atTop (𝓝 (p*x - D/3)) ∧
    Tendsto (fun n => loss n - S n) atTop (𝓝 (2*p*x - 4*D/3)) := by
  have hb := bias_limit hs ht
  have h := hs.sub (hz.const_mul p)
  simp only [add_sub_cancel_right] at h
  have h₁ := ((hb.const_mul 2).sub h).add (hx.const_mul 2)
  rw [show 2*(D/3)-(D-p*x)+2*0 = p*x - D/3 by ring] at h₁
  exact ⟨h₁,by convert h₁.sub h using 2; ring⟩

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Exact correction turns concentration of training values around their means
into concentration around *expected* loss, even outside the useful count range. -/
theorem centered {D S : Ω → ι → ℝ} (i : ι)
    (hd : Integrable (fun ω => D ω i) μ) (hs : Integrable (fun ω => S ω i) μ)
    (ω : Ω) :
    corrected μ D S ω i - (∫ y, D y i ∂μ) = S ω i - (∫ y, S y i ∂μ) := by
  unfold corrected gap
  rw [integral_sub hd hs]
  ring

/-- Concentration of the corrected scores relative to the mean risks
localises the selected count. Only the low mean risks need a loss bound. -/
theorem localize {ρ C D : ι → ℝ} {a j : ι} {L δ U : ℝ}
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/3) (hL : 0 ≤ L) (hj : ρ j ≤ L)
    (ha : ∀ i, C a ≤ C i)
    (hc : ∀ i, |C i - ρ i| ≤ δ*(1+ρ i))
    (hu : ∀ i, ρ i ≤ 2*L+1 → D i ≤ ρ i + U) :
    ρ a ≤ 2*L+1 ∧ D a ≤ ρ j + (3*L+3)*δ + U := by
  have hj' := (abs_le.mp (hc j)).2
  have ha' := (abs_le.mp (hc a)).1
  have hb : ρ a ≤ 2*L+1 := by
    by_contra! ht
    nlinarith [ha j, mul_le_mul_of_nonneg_left hj hδ,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+L by linarith),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+ρ a by linarith)]
  refine ⟨hb,?_⟩
  nlinarith [ha j,hu a hb,mul_le_mul_of_nonneg_left hj hδ,
    mul_le_mul_of_nonneg_left hb hδ]

/-- If a rare competitor earns Q in training and its deterministic correction
is at most P, any winner also earns at least Q-P, up to a lower bound
on all corrections. This can force strictly positive expected regret. -/
theorem rare_gain [IsProbabilityMeasure μ] {D S : Ω → ι → ℝ}
    (pen : ι → ℝ) (a o : Ω → ι) (j : ι) {E : Set Ω} (he : MeasurableSet E)
    {Q P M H b : ℝ} (hp : pen j ≤ P) (hb : ∀ i, -b ≤ pen i)
    (ha : ∀ᵐ ω ∂μ, ∀ i, S ω (a ω) + pen (a ω) ≤ S ω i + pen i)
    (ho : ∀ᵐ ω ∂μ, D ω (o ω) ≤ D ω (a ω))
    (hE : ∀ᵐ ω ∂μ, ω ∈ E → S ω j ≤ -Q ∧
      -S ω (a ω) - M ≤ D ω (a ω) ∧ D ω (o ω) ≤ H)
    (ia : Integrable (fun ω => D ω (a ω)) μ)
    (io : Integrable (fun ω => D ω (o ω)) μ) :
    μ.real E * (Q-P-b-M-H) ≤
      (∫ ω, D ω (a ω) ∂μ) - ∫ ω, D ω (o ω) ∂μ := by
  rw [← integral_sub ia io]
  let f := fun _ : Ω => Q-P-b-M-H
  have hi : Integrable (E.indicator f) μ := (integrable_const _).indicator he
  have h : ∀ᵐ ω ∂μ, E.indicator f ω ≤ D ω (a ω) - D ω (o ω) := by
    filter_upwards [ha,ho,hE] with ω hh hl ht
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      obtain ⟨h₁,h₂,h₃⟩ := ht hω
      unfold f
      linarith [hh j,hb (a ω)]
    · rw [Set.indicator_of_notMem hω]
      linarith
  have hm := integral_mono_ae hi (ia.sub io) h
  rw [integral_indicator he, setIntegral_const, smul_eq_mul] at hm
  exact hm

/-- A version for the numerical bounds in the close-pair example.
The sample and scan inputs are paper estimates, see section 7. -/
theorem pair_regret [IsProbabilityMeasure μ] {D S : Ω → ι → ℝ}
    (pen : ι → ℝ) (a o : Ω → ι) (j : ι) {E : Set Ω} (he : MeasurableSet E)
    (hprob : 107/10000 ≤ μ.real E)
    (hp : pen j ≤ 250) (hb : ∀ i, -3 ≤ pen i)
    (ha : ∀ᵐ ω ∂μ, ∀ i, S ω (a ω) + pen (a ω) ≤ S ω i + pen i)
    (ho : ∀ᵐ ω ∂μ, D ω (o ω) ≤ D ω (a ω))
    (hE : ∀ᵐ ω ∂μ, ω ∈ E → S ω j ≤ -399 ∧
      -S ω (a ω) - 3 ≤ D ω (a ω) ∧ D ω (o ω) ≤ 1/12)
    (ia : Integrable (fun ω => D ω (a ω)) μ)
    (io : Integrable (fun ω => D ω (o ω)) μ) :
    3/2 ≤ (∫ ω, D ω (a ω) ∂μ) - ∫ ω, D ω (o ω) ∂μ := by
  have h := rare_gain (Q := 399) (b := 3) pen a o j he hp hb ha ho hE ia io
  linarith

/-- A deterministic benchmark j and a small tail payment V suffice
for an upper risk bound. On exceptional samples one can take V to be
the selected loss, with no simultaneous loss concentration there. -/
theorem mean_upper [IsProbabilityMeasure μ] {D S : Ω → ι → ℝ}
    (a : Ω → ι) (j : ι) (U V : Ω → ℝ) {δ L : ℝ}
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/3) (hL : 0 ≤ L)
    (hd : ∀ i, Integrable (fun ω => D ω i) μ)
    (ht : ∀ i, Integrable (fun ω => S ω i) μ)
    (ia : Integrable (fun ω => D ω (a ω)) μ)
    (iu : Integrable U μ) (iv : Integrable V μ)
    (hj : (∫ y, D y j ∂μ) ≤ L)
    (ha : ∀ᵐ ω ∂μ, ∀ i, corrected μ D S ω (a ω) ≤ corrected μ D S ω i)
    (hb : ∀ᵐ ω ∂μ, 0 ≤ D ω j ∧ 0 ≤ U ω ∧ 0 ≤ V ω)
    (h : ∀ᵐ ω ∂μ, D ω (a ω) ≤ V ω ∨
      ((∀ i, |S ω i - (∫ y, S y i ∂μ)| ≤ δ*(1+(∫ y, D y i ∂μ))) ∧
       (∀ i, (∫ y, D y i ∂μ) ≤ 2*L+1 → D ω i ≤ (∫ y, D y i ∂μ) + U ω))) :
    (∫ ω, D ω (a ω) ∂μ) ≤ (∫ y, D y j ∂μ) + (3*L+3)*δ +
      (∫ ω, U ω ∂μ) + (∫ ω, V ω ∂μ) := by
  let ρ (i : ι) := ∫ y, D y i ∂μ
  have hj0 : 0 ≤ ρ j := integral_nonneg_of_ae (hb.mono fun _ h => h.1)
  have hw : ∀ᵐ ω ∂μ, D ω (a ω) ≤ ρ j + (3*L+3)*δ + U ω + V ω := by
    filter_upwards [ha,hb,h] with ω hw hn hc
    rcases hc with he | ⟨hc,hu⟩
    · linarith [hn.2.1,mul_nonneg (show 0 ≤ 3*L+3 by positivity) hδ]
    have hc' : ∀ i, |corrected μ D S ω i - ρ i| ≤ δ*(1+ρ i) := by
      intro i
      unfold ρ
      rw [centered i (hd i) (ht i)]
      exact hc i
    exact (localize (ρ := ρ) (D := D ω) hδ hs hL hj hw hc' hu).2.trans
      (le_add_of_nonneg_right hn.2.2)
  have hm := integral_mono_ae ia (((integrable_const _).add iu).add iv) hw
  rw [integral_add' ((integrable_const _).add iu) iv,integral_add' (integrable_const _) iu,
    integral_const,probReal_univ,one_smul] at hm
  exact hm

/-- On a region with v > p, put t = (2p-v)^(1/3), s = p^(1/3).
The bias and one short bin per long bin cost at least 3s² in units
of κ. This inequality includes equality at v = p. -/
theorem active_lower {t s v : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hv : s^3 ≤ v) :
    3*s^2 ≤ t^2 + 2*v/t := by
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  nlinarith [mul_nonneg (sq_nonneg (t-s)) (show 0 ≤ t+2*s by positivity)]

/-- In the linear example take s³ = p / max v. If p is below the peak,
even the minimum possible active fraction forces strictly larger risk. -/
theorem price_gap {s fraction R : ℝ} (hlo : 1/2 ≤ s^3) (hhi : s^3 < 1)
    (hf : (3/2)*(1-s^3) ≤ fraction) (hr : s^2*(1+2*fraction) ≤ R) : 1 < R := by
  have h : s < 1 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ s^2+s+1 by positivity)]
  have h₁ : s^3 ≤ s^2 := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr h.le)]
  have h₂ : 1 < s^3*(4-3*s^3) := by
    nlinarith [mul_pos (show 0 < 3*s^3-1 by linarith) (sub_pos.mpr hhi)]
  exact h₂.trans_le ((mul_le_mul h₁ (by linarith : 4-3*s^3 ≤ 1+2*fraction)
    (by linarith) (sq_nonneg _)).trans hr)

/-- With h = 1/n the explicit scan and Bonferroni bounds suffice
from n = 200. The two bounds themselves are proved on paper. -/
theorem pair_inputs {h q prob : ℝ} (hh : 0 ≤ h) (hn : h ≤ 1/200)
    (scan : q ≤ 100 + 6*(14/10) + 6*(272/100) + 11*h + 2*(13*h+25*h^2))
    (pairs : (1-h)*(13/1200 - 14*h^2/10000) - (13/1200)^2/2 - 45*h/100000 ≤ prob) :
    2*q ≤ 250 ∧ 107/10000 ≤ prob := by
  have hh₂ : h^2 ≤ (1/200:ℝ)^2 := pow_le_pow_left₀ hh hn _
  constructor
  · linarith
  · linarith [show 0 ≤ h^3 by positivity]

end OracleCount.HistogramAIC.SmallWidth
