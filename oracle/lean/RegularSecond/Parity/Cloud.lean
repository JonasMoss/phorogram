module

public import RegularSecond.Parity.CloudDensity
public import RegularSecond.LineSpline.Diag

/-! # The parity counterexample's density and decomposition

At the selected sample sizes the current stage is concentrated near
half-integers. The future has very small total mass and the past
has very small L¹ error under bin averaging. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

namespace Plan
variable (P : Plan)

theorem past_int (k : ℕ) : Integrable (P.past k) := integrable_finsetSum _ fun i _ => P.stage_int i

theorem past_le (k : ℕ) (x : ℝ) : P.past k x ≤ P.f x := by
  obtain ⟨m,hm⟩ := exists_nat_gt x
  have he := (P.finite (lt_of_lt_of_le hm
    (show (m:ℝ) ≤ ((m+k:ℕ):ℝ) by exact_mod_cast Nat.le_add_right m k))).1
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : k ≤ m+k))
    fun _ _ _ => P.stage_nonneg _ _

theorem past_sq (k : ℕ) : MemLp (P.past k) 2 volume := by
  have h := P.line (show (univ : Set ℝ) ∈ lineDomains by simp [lineDomains])
  refine h.sq.mono' (P.past_int k).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ P.past k x from
    Finset.sum_nonneg fun _ _ => P.stage_nonneg _ _)]
  exact P.past_le k x

/-- The sum remaining after the current stage. -/
theorem future (i : ℕ) : (∫ x, |P.f x - P.past (i+2) x|) ≤ P.w i / 10000 := by
  simp only [abs_of_nonneg (sub_nonneg.mpr (P.past_le (i+2) _))]
  rw [integral_sub P.f_int (P.past_int _),P.f_mass]
  unfold past
  rw [integral_finsetSum _ (fun _ _ => P.stage_int _)]
  simp only [P.stage_mass]
  have ht := P.mass.summable.sum_add_tsum_nat_add (i+2)
  rw [P.mass.tsum_eq] at ht
  linarith [P.tail i]

theorem speed_int (i : ℕ) : Integrable (P.speed i) :=
  (P.env_int i).mono' (P.speed_cont i).aestronglyMeasurable
    (.of_forall fun x => (P.bounds i x 0 ⟨le_rfl,zero_le_one⟩).2.1)

theorem past_slope (i : ℕ) :
    (∫ x, |P.pastSlope (i+1) x|) ≤ 720 * ((i:ℝ)+1) * (P.n i:ℝ)^3 := by
  have h : Integrable (fun x => ∑ j ∈ Finset.range (i+1), P.envelope j x) :=
    integrable_finsetSum _ fun j _ => P.env_int j
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) h
    (.of_forall fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      fun j _ => (P.bounds j x 0 ⟨le_rfl,zero_le_one⟩).2.1))).trans ?_
  rw [integral_finsetSum _ (fun _ _ => P.env_int _)]
  refine (Finset.sum_le_card_nsmul _ _ (720 * (P.n i:ℝ)^3) ?_).trans_eq ?_
  · intro j hj
    have hji := P.mono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact (P.env_L1 j).trans (by gcongr)
  · rw [Finset.card_range,nsmul_eq_mul]
    push_cast
    ring

/-- Bin averaging the finite sum before this stage costs at most h times
its total variation. -/
theorem spread_le (k : ℕ) {h : ℝ} (hh : 0 < h) :
    spread (P.past k) h ≤ h * ∫ x, |P.pastSlope k x| := by
  have hv : Integrable (P.pastSlope k) := integrable_finsetSum _ fun _ _ => P.speed_int _
  rw [← integral_avg (a := 0) hh hv.abs,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((integrable_avg hh hv.abs).const_mul _) (.of_forall fun x => ?_)
  have e : h * avg (fun t => |P.pastSlope k t|) h 0 x =
      ∫ t in cell h 0 (bin h 0 x), |P.pastSlope k t| := by
    rw [avg,OracleCount.RegularSecond.mass]; field_simp
  dsimp only
  rw [e]
  refine dev_le hh (P.past_sq k) fun y hy => ?_
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => P.past_deriv k z)
    ((P.past_cont k).intervalIntegrable y x)]
  have h2 := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f := P.pastSlope k) (μ := volume) (a := y) (b := x)
  simp only [Real.norm_eq_abs] at h2
  refine h2.trans (setIntegral_mono_set hv.abs.integrableOn (.of_forall fun _ => abs_nonneg _) ?_)
  suffices H : uIoc y x ⊆ cell h 0 (bin h 0 x) from H.eventuallySubset
  rcases le_total y x with h1 | h1
  · rw [uIoc_of_le h1]; exact cell_sub hy (mem_bin hh x)
  · rw [uIoc_of_ge h1]; exact cell_sub (mem_bin hh x) hy

theorem earlier (i : ℕ) {h : ℝ} (hh : 0 < h) (hu : h ≤ (P.n (i+1):ℝ)^(-(1/4):ℝ)) :
    spread (P.past (i+1)) h ≤ P.w i / 10000 := by
  refine (P.spread_le _ hh).trans (le_trans ?_ (P.step i).earlier)
  exact mul_le_mul hu (P.past_slope i) (integral_nonneg fun _ => abs_nonneg _) (by positivity)

/-- At order 1/2 just one stage eventually exceeds any proposed bound
for the full integral, since its contribution is at least log log n. -/
theorem not_endpoint : ¬LogMoment P.f (1/2) := by
  intro h
  unfold LogMoment at h
  have ht : Tendsto (fun i : ℕ => (P.n (i+1):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have hl := tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)
  obtain ⟨i,h2,hi⟩ := ((ht.eventually_ge_atTop 2).and (hl.eventually_gt_atTop
    (∫ x, posLog |x| ^ (1/2:ℝ) * P.f x))).exists
  let n : ℝ := P.n (i+1)
  change 2 ≤ n at h2
  change (∫ x, posLog |x| ^ (1/2:ℝ) * P.f x) < log (log n) at hi
  have hh : 0 < log n := log_pos (by linarith)
  have h1 : n ≤ P.R (i+1)-1 := by
    have h3 : n^2 ≤ P.R (i+1) :=
      pow_le_pow_right₀ (show 1 ≤ n by linarith) (by decide : (2:ℕ) ≤ 8)
    nlinarith
  have he : log (log n) = ∫ x, √(log n) * P.stage (i+1) x := by
    rw [integral_const_mul,P.stage_mass,p]
    change log (log n) = √(log n) * (log (log n) / √(log n))
    field_simp
  rw [he] at hi
  refine hi.not_ge (integral_mono ((P.stage_int _).const_mul _) h fun x => ?_)
  by_cases hx : x ∈ P.zone (i+1)
  · have ha : n ≤ |x| := h1.trans (hx.1.trans (le_abs_self _))
    have hb : log n ≤ posLog |x| := by
      rw [posLog_eq_log (by rw [abs_abs]; linarith)]
      exact log_le_log (by linarith) ha
    have hf : P.stage (i+1) x ≤ P.f x :=
      (Finset.single_le_sum (f := fun j => P.stage j x) (fun _ _ => P.stage_nonneg _ x)
        (Finset.mem_range.mpr (Nat.lt_succ_self (i+1)))).trans (P.past_le _ _)
    rw [sqrt_eq_rpow]
    exact mul_le_mul (rpow_le_rpow hh.le hb (by norm_num)) hf
      (P.stage_nonneg _ _) (rpow_nonneg posLog_nonneg _)
  · rw [(P.vanish hx).1,mul_zero]
    exact mul_nonneg (rpow_nonneg posLog_nonneg _) (P.f_nonneg x)

end Plan

/-- On both domains, the same density has every positive log moment below
1/2, fails at the endpoint, and has an aligned stage at each selected sample size. -/
theorem cloud_sharp : ∃ f v : ℝ → ℝ,
    (∀ Ω ∈ lineDomains, LineH1 Ω f v ∧ HalfSmooth Ω v) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/2 → LogMoment f θ) ∧ ¬LogMoment f (1/2) ∧
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∃ l : ℕ → ℕ, ∀ i, u i = (2*l i)^4) ∧
    ∀ᶠ i in atTop, ∃ g b r : ℝ → ℝ, (∀ x, f x = g x + b x + r x) ∧
      Integrable g ∧ Integrable b ∧ Integrable r ∧ (∀ x, 0 ≤ b x) ∧
      (∫ x, b x) = weight (u i) ∧
      (∀ x, b x ≠ 0 → ∃ j : ℕ, 1 ≤ j ∧ |x-((j:ℝ)+1/2)| ≤ 1/(u i:ℝ)) ∧
      (∫ x, |r x|) ≤ weight (u i)/10000 ∧
      ∀ h : ℝ, 0 < h → h ≤ (u i:ℝ)^(-(1/4):ℝ) → spread g h ≤ weight (u i)/10000 := by
  obtain ⟨P⟩ := plan_exists
  choose l hl using fun i => (P.step i).even
  refine ⟨P.f,P.v,fun Ω hΩ => ⟨P.line hΩ,P.smooth Ω⟩,fun _ hθ hl => P.log_moment hθ hl,
    P.not_endpoint,fun i => P.n (i+1),fun _ _ hij => P.mono (Nat.succ_lt_succ hij),⟨l,hl⟩,
    .of_forall fun i => ⟨P.past (i+1),P.stage (i+1),fun x => P.f x - P.past (i+2) x,?_,P.past_int _,P.stage_int _,
      P.f_int.sub (P.past_int _),P.stage_nonneg _,P.stage_mass (i+1),fun _ hx => P.stage_support hx,
      P.future i,fun _ hh hu => P.earlier i hh hu⟩⟩
  intro x
  simp only [Plan.past,Finset.sum_range_succ]
  ring

/-- One density on both domains with an aligned stage at every selected sample size. -/
theorem cloud : ∃ f v : ℝ → ℝ,
    (∀ Ω ∈ lineDomains, LineH1 Ω f v ∧ HalfSmooth Ω v) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/2 → LogMoment f θ) ∧
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∃ l : ℕ → ℕ, ∀ i, u i = (2*l i)^4) ∧
    ∀ᶠ i in atTop, ∃ g b r : ℝ → ℝ, (∀ x, f x = g x + b x + r x) ∧
      Integrable g ∧ Integrable b ∧ Integrable r ∧ (∀ x, 0 ≤ b x) ∧
      (∫ x, b x) = weight (u i) ∧
      (∀ x, b x ≠ 0 → ∃ j : ℕ, 1 ≤ j ∧ |x-((j:ℝ)+1/2)| ≤ 1/(u i:ℝ)) ∧
      (∫ x, |r x|) ≤ weight (u i)/10000 ∧
      ∀ h : ℝ, 0 < h → h ≤ (u i:ℝ)^(-(1/4):ℝ) → spread g h ≤ weight (u i)/10000 := by
  obtain ⟨f,v,hline,hmom,_,h⟩ := cloud_sharp
  exact ⟨f,v,hline,hmom,h⟩

end OracleCount.RegularSecond.Parity
