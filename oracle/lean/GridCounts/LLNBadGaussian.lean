module
public import GridCounts.LLNExperiment
public import GridCounts.LLNMoment
public import GridCounts.LLNAverage
import CountClt.Covariance
import Mathlib.Tactic

/-! # Gaussian counts in bad windows

For oracle/notes/ratio-one-general.md, §5, Step 4, bad windows. A flag
on the whole experiment can depend on every path. On its intersection
with the good event of the single-window moment bound, use Cauchy–Schwarz.
On the remaining outcomes charge the number of grid cells.
-/

open MeasureTheory Set Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.CountExperiment

private theorem flagged_lift {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure α} {proj : Ω → α}
    {F : α → ℝ} {M B t : ℝ} {H : Set α} {E : Set Ω}
    (ha : MeasurePreserving proj P Q) (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ M) (hH : MeasurableSet H) (hp : Q.real H ≤ t)
    (hs : (∫ z in Hᶜ, F z ^ 2 ∂Q) ≤ B) (hE : MeasurableSet E) :
    Integrable (E.indicator (fun ω => F (proj ω))) P ∧
      (∫ ω, |E.indicator (fun ω => F (proj ω)) ω| ∂P) ≤ √(B * P.real E) + M*t := by
  let X := F ∘ proj
  let U := proj ⁻¹' H
  have hU := hH.preimage ha.measurable
  have hX : Measurable X := hm.comp ha.measurable
  have hM : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (hn (proj ω)).trans (hb _)
  have hi : Integrable (fun ω => X ω ^ 2) P := by
    refine (integrable_const (M^2)).mono' (hX.pow_const 2).aestronglyMeasurable ?_
    refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hn _) (hb _) _
  have hL := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hi
  have hj := hL.integrable (by norm_num)
  have ht : P.real U ≤ t := by
    rw [← ha.map_eq,map_measureReal_apply ha.measurable hH] at hp
    exact hp
  have hsq : (∫ ω in Uᶜ, X ω ^ 2 ∂P) ≤ B := by
    rw [← ha.map_eq,setIntegral_map hH.compl (hm.pow_const 2).aestronglyMeasurable
      ha.aemeasurable] at hs
    exact hs
  refine ⟨hj.indicator hE,?_⟩
  have hpos (ω) := indicator_nonneg (s := E) (f := X) (fun _ _ => hn _) ω
  change (∫ ω, |E.indicator X ω| ∂P) ≤ _
  simp_rw [fun ω => abs_of_nonneg (hpos ω)]
  rw [integral_indicator hE,← integral_add_compl hU hj.integrableOn,
    Measure.restrict_restrict hU,Measure.restrict_restrict hU.compl,add_comm]
  apply add_le_add
  · refine (le_abs_self _).trans (abs_le_sqrt ?_)
    have h := CLT.cauchy_schwarz (hL.restrict (s := Uᶜ ∩ E)) (memLp_const (1:ℝ))
    simp only [mul_one,one_pow,setIntegral_const,smul_eq_mul] at h
    have hB := (integral_nonneg fun ω => sq_nonneg _).trans hsq
    exact h.trans (mul_le_mul
      ((setIntegral_mono_set (s := Uᶜ ∩ E) (t := Uᶜ) hi.integrableOn (.of_forall fun _ => sq_nonneg _)
        (.of_forall fun _ h => h.1)).trans hsq)
      (measureReal_mono inter_subset_right) measureReal_nonneg hB)
  · refine (integral_mono hj.integrableOn (integrable_const M) (fun _ => hb _)).trans ?_
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left ((measureReal_mono inter_subset_left).trans ht) hM

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ}
  {C A R Λ ζ D e B β₀ η δ : ℝ} {ι : Type*} [Fintype ι]
  {w : ι → CountWindow (cubeTime n) Λ R} (a : CountExperiment f n C A w)
  {S : ι → (Fin n → ℝ) → ℝ} {β : ι → ℝ}
  {E : ι → Set ((Fin n → ℝ) × (∀ i, (w i).Path))}

private theorem flagged_count (hf : ContinuousOn f (Icc 0 1)) (hΛ : 1 ≤ Λ)
    (hs : LLNSlopes f n R ζ D e w S) (hβ : ∀ i, |β i| ≤ β₀)
    (hm : LLNMoment f n Λ R C A D β₀ B) (hE : ∀ i, MeasurableSet (E i)) (i : ι) :
    let U := (E i).indicator (fun z => (w i).count f (β i) (z.2 i,S i z.1))
    Integrable U a.law ∧
      (∫ z, |U z| ∂a.law) ≤ √(B*a.law.real (E i)) + 2*R*Λ*((A+8)/cubeTime n) := by
  obtain ⟨H,hH,hp,h₁,_⟩ := hm (w i) (a.strong i) (hs.small i) (hβ i)
  let F := fun z : (Fin n → ℝ) × (w i).Path => (w i).count f (β i) (z.2,S i z.1)
  have hF : Measurable F :=
    (((w i).measurable_count hf (β i)).comp (measurable_snd.prodMk ((hs.meas i).comp measurable_fst)))
  have h := flagged_lift (F := F) (a.window i) hF
    (fun z => (w i).count_nonneg f (β i) (z.2,S i z.1))
    (fun z => (w i).count_le hΛ f (β i) (z.2,S i z.1)) hH hp h₁ (hE i)
  exact h

theorem bad_gaussian [Nonempty ι] (hf : ContinuousOn f (Icc 0 1)) (hΛ : 1 ≤ Λ)
    (hs : LLNSlopes f n R ζ D e w S) (hβ : ∀ i, |β i| ≤ β₀)
    (hB : 0 < B) (hm : LLNMoment f n Λ R C A D β₀ B) (hη : 0 < η)
    (hE : ∀ i, MeasurableSet (E i)) (hd : ∀ i, a.law.real (E i) ≤ δ) :
    a.law.real {z | η < |(∑ i, (E i).indicator
      (fun u => (w i).count f (β i) (u.2 i,S i u.1)) z) / Fintype.card ι|} ≤
        (√(B*δ)+2*R*Λ*((A+8)/cubeTime n)) / η := by
  have h := a.flagged_count hf hΛ hs hβ hm hE
  refine lln_average_l1 hη (fun i => (h i).1) (fun i => (h i).2.trans ?_)
  exact add_le_add (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hd i) hB.le)) le_rfl

/-- The same bound holds under a bound on the *average* flag probability. -/
theorem bad_gaussian_share [Nonempty ι] (hf : ContinuousOn f (Icc 0 1)) (hΛ : 1 ≤ Λ)
    (hs : LLNSlopes f n R ζ D e w S) (hβ : ∀ i, |β i| ≤ β₀)
    (hB : 0 < B) (hm : LLNMoment f n Λ R C A D β₀ B) (hη : 0 < η)
    (hE : ∀ i, MeasurableSet (E i)) (hd : (∑ i, a.law.real (E i)) / Fintype.card ι ≤ δ) :
    a.law.real {z | η < |(∑ i, (E i).indicator
      (fun u => (w i).count f (β i) (u.2 i,S i u.1)) z) / Fintype.card ι|} ≤
        (√(B*δ)+2*R*Λ*((A+8)/cubeTime n)) / η := by
  let U := fun i => (E i).indicator (fun z => (w i).count f (β i) (z.2 i,S i z.1))
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := a.flagged_count hf hΛ hs hβ hm hE
  have hi (i) : Integrable (fun z => |U i z|) a.law := (h i).1.abs
  have hx : (∑ i, √(B*a.law.real (E i))) ≤ √(B*δ)*Fintype.card ι := by
    simp_rw [sqrt_mul hB.le]
    refine (Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ => hB.le)
      (fun i => measureReal_nonneg (μ := a.law) (s := E i))).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm _ B,sqrt_mul hB.le]
    have hd' := (div_le_iff₀ hn).mp hd
    refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd') (by positivity)).trans_eq ?_
    rw [sqrt_mul' _ hn.le]
    linear_combination √B*√δ * sq_sqrt hn.le
  have hv : (∫ z, (∑ i, |U i z|) / Fintype.card ι ∂a.law) ≤
      √(B*δ)+2*R*Λ*((A+8)/cubeTime n) := by
    rw [integral_div,integral_finsetSum _ (fun i _ => hi i),div_le_iff₀ hn]
    refine (Finset.sum_le_sum (fun i _ => (h i).2)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_mul]
    exact add_le_add hx (mul_comm _ _).le
  rw [le_div_iff₀ hη,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hη.le)
    ((mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun z => div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (U i z)) hn.le)
      ((integrable_finsetSum _ fun i _ => hi i).div_const _) _).trans hv)
  intro z hz
  change η < |(∑ i, U i z) / Fintype.card ι| at hz
  rw [abs_div,abs_of_pos hn] at hz
  exact hz.le.trans (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le)

end OracleCount.GridCone.CountExperiment
