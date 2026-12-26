module

public import PseudoRegular.LocalLower
public import PseudoRegular.RunFifth
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk AlmostSure

open BudgetPilot (Rule)

variable {f : ℝ → ℝ} {t l u v : ℝ} {K : ℕ → ℕ} {B : Rule}

/-- With probability tending to one, every feasible partition with loss
within δ of the limiting value has the prescribed local run count.
The loss tolerance depends on the interval and the count tolerance. -/
theorem starts_uniform (h : H1Density f) (hk : CriticalRatio K l)
    (ht : 0 < t) (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → ∀ᶠ n : ℕ in atTop,
      ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (sampleLaw f n).real E < α ∧
      ∀ X ∉ E, ∀ b, FreePartition b → runs b ≤ K n →
        (n:ℝ)^(2/3:ℝ)*histLoss f X b ≤ capG f l + δ →
        |(startsIn u v b:ℝ)/scale n - ∫ x in u..v, startDens f t x| < ε := by
  have := h.prob
  have hd := (start_deriv h.dens ht (Ico u v)).2
  rw [startDens_part f t hu huv hv] at hd
  let m := ∫ x in u..v, startDens f t x
  change HasDerivAt (localG f u v) m t at hd
  obtain ⟨η,hη,hηt,_,hp,hq⟩ := Budget.slope_step hd ht (show 0 < ε/4 by positivity)
  let δ := ε*η/8
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun α ha => ?_⟩
  have low := local_lower h u v ht.le
  have he' : 0 < δ*α/4 := by positivity
  filter_upwards [eventually_gt_atTop 0,low (t+η) (by positivity) _ he',
    low (t-η) (by linarith) _ he',
    (hk.const_mul t).eventually_lt_const (lt_add_of_pos_right _ hδ)]
    with n hn h₁ h₂ hlim
  obtain ⟨D,iD,pD,eD,dD⟩ := h₁
  obtain ⟨F,iF,pF,eF,dF⟩ := h₂
  let P := sampleLaw f n
  let A := {X | δ ≤ D X + F X}
  have hb : P.real A < α := by
    have h0 : 0 ≤ᵐ[P] D + F := ae_of_all _ fun X => add_nonneg (pD X) (pF X)
    have hh : δ*P.real A ≤ ∫ X, (D+F) X ∂P :=
      mul_meas_ge_le_integral_of_nonneg h0 (iD.add iF) δ
    unfold P at *
    rw [integral_add' iD iF] at hh
    exact lt_of_mul_lt_mul_left (by linarith) hδ.le
  refine ⟨toMeasurable P A,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    exact hb
  intro X hx b hB hc hL
  have hh : D X + F X < δ := lt_of_not_ge fun hX => hx (subset_toMeasurable P A hX)
  have h1 := dD X b hB
  have h2 := dF X b hB
  have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (show (runs b:ℝ) ≤ K n by exact_mod_cast hc) (scale_pos hn).le) ht.le
  rw [capG_eq ht.le hm] at hL
  change |(startsIn u v b:ℝ)/scale n - m| < ε
  rw [← mul_lt_mul_iff_left₀ hη,← abs_of_pos hη,← abs_mul,abs_of_pos hη,abs_lt]
  unfold δ at hh hlim hL
  constructor <;> linarith [pD X,pF X]


/-- Placement for every fixed half-open interval in mean absolute error
and in probability. The first run starts at zero. -/
def Placed (B : Rule) (f : ℝ → ℝ) (K : ℕ → ℕ) (t : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    Tendsto (fun n : ℕ => ∫ X, |(startsIn u v (B n (K n) X):ℝ) / scale n -
      ∫ x in u..v, startDens f t x| ∂sampleLaw f n) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | ε ≤ |(startsIn u v (B n (K n) X):ℝ) / scale n -
        ∫ x in u..v, startDens f t x|}) atTop (𝓝 0)

/-- A one-sided loss guarantee in probability suffices. Only the local
counts need to be measurable. -/
theorem placement_of_prob (h : H1Density f) (hk : CriticalRatio K l)
    (ht : 0 < t) (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t)
    (hc : ∀ u v : ℝ, ∀ᶠ n in atTop, AEMeasurable
      (fun X => (startsIn u v (B n (K n) X):ℝ)) (sampleLaw f n))
    (hf : ∀ᶠ n in atTop, ∀ X, FreePartition (B n (K n) X) ∧ runs (B n (K n) X) ≤ K n)
    (ho : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | capG f l + δ < (n:ℝ)^(2/3:ℝ)*histLoss f X (B n (K n) X)}) atTop (𝓝 0)) :
    Placed B f K t := by
  have := h.prob
  intro u v hu huv hv
  let m := ∫ x in u..v, startDens f t x
  let Y := fun n X => |(startsIn u v (B n (K n) X):ℝ)/scale n - m|
  have hy (ε : ℝ) (he : 0 < ε) :
      Tendsto (fun n => (sampleLaw f n).real {X | ε ≤ Y n X}) atTop (𝓝 0) := by
    obtain ⟨δ,hd,hδ⟩ := starts_uniform h hk ht hm hu huv hv he
    refine Metric.tendsto_nhds.mpr fun α ha => ?_
    filter_upwards [hf,hδ _ (half_pos ha),(ho δ hd).eventually_lt_const (half_pos ha)]
      with n hb hn hp
    obtain ⟨E,_,hee,hE⟩ := hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    refine lt_of_le_of_lt (measureReal_mono ?_) ((measureReal_union_le E
      {X | capG f l + δ < (n:ℝ)^(2/3:ℝ)*histLoss f X (B n (K n) X)}).trans_lt
      ((add_lt_add hee hp).trans_eq (add_halves α)))
    intro X hx
    refine or_iff_not_imp_left.mpr fun he' => ?_
    exact lt_of_not_ge fun hX => (not_lt.mpr hx) (hE X he' _ (hb X).1 (hb X).2 hX)
  refine ⟨Metric.tendsto_nhds.mpr fun ε he => ?_,hy⟩
  let C := |l|+1+|m|
  have hp := (hy _ (half_pos he)).mul_const C
  rw [zero_mul] at hp
  filter_upwards [hf,hc u v,hp.eventually_lt_const (half_pos he),eventually_gt_atTop 0,
    hk.eventually_lt_const (lt_add_of_pos_right _ one_pos)] with n hb hmeas hprob hn hcap
  let P := sampleLaw f n
  let A := {X | ε/2 ≤ Y n X}
  let E := toMeasurable P A
  have hi : Integrable (E.indicator fun _ => C) P :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have hbound (X) : Y n X ≤ C := by
    have h1 : startsIn u v (B n (K n) X) ≤ K n :=
      (Finset.card_filter_le _ _).trans (hb X).2
    have h2 := div_le_div_of_nonneg_right
      (show (startsIn u v (B n (K n) X):ℝ) ≤ K n by exact_mod_cast h1) (scale_pos hn).le
    unfold Y C
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (scale_pos hn).le)]
    linarith [le_abs_self l]
  have hiY : Integrable (Y n) P := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun X => ?_)
    · exact (continuous_abs.measurable.comp_aemeasurable ((hmeas.div_const (scale n)).sub_const m)).aestronglyMeasurable
    · simpa only [Y,Real.norm_eq_abs,abs_abs] using hbound X
  change dist (∫ X, Y n X ∂P) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun X => abs_nonneg _)]
  refine lt_of_le_of_lt (integral_mono hiY ((integrable_const (ε/2)).add hi) ?_) ?_
  · intro X
    simp only [Pi.add_apply]
    by_cases hx : X ∈ E
    · rw [indicator_of_mem hx]; linarith [hbound X]
    · rw [indicator_of_notMem hx,add_zero]
      exact le_of_not_ge fun hX => hx (subset_toMeasurable P A hX)
  · rw [integral_add' (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      integral_indicator (measurableSet_toMeasurable _ _),setIntegral_const,smul_eq_mul,
      measureReal_def,measure_toMeasurable,← measureReal_def]
    change P.real A * C < ε/2 at hprob
    linarith


/-- Expected loss convergence implies placement, with no countability
requirement on the possible partitions. -/
theorem placement_of_mean (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l)
    (ht : 0 < t) (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t)
    (hc : ∀ u v : ℝ, ∀ᶠ n in atTop, AEMeasurable
      (fun X => (startsIn u v (B n (K n) X):ℝ)) (sampleLaw f n))
    (hf : ∀ᶠ n in atTop, ∀ X, FreePartition (B n (K n) X) ∧ runs (B n (K n) X) ≤ K n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (K n) X)) (sampleLaw f n))
    (ho : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) atTop (𝓝 (capG f l))) :
    Placed B f K t := by
  have := h.prob
  refine placement_of_prob h hk ht hm hc hf fun δ hd => ?_
  have hu := ((ho.sub (critical_mean h hl hk)).add (critical_l1 h hl hk)).div_const δ
  rw [sub_self,zero_add,zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hf,hi,hk.pos hl,eventually_gt_atTop 0] with n hb hn hp hn'
  let r := (n:ℝ)^(2/3:ℝ)
  let D := fun X => r*histLoss f X (B n (K n) X) - r*runLoss f X (K n)
  let E := fun X : Fin n → ℝ => |r*runLoss f X (K n) - capG f l|
  have hi' := (runLoss_int h hn' hp).const_mul r
  have iD : Integrable D (sampleLaw f n) := (hn.const_mul r).sub hi'
  have iE : Integrable E (sampleLaw f n) := (hi'.sub (integrable_const _)).abs
  have h0 : 0 ≤ᵐ[sampleLaw f n] D + E := ae_of_all _ fun X =>
    add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (runLoss_le f X (hb X).1 (hb X).2)
      (by unfold r; positivity))) (abs_nonneg _)
  rw [le_div_iff₀ hd,mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hd.le).trans
    ((mul_meas_ge_le_integral_of_nonneg h0 (iD.add iE) δ).trans_eq ?_)
  · intro X hx
    change δ ≤ D X + E X
    change capG f l + δ < r*histLoss f X (B n (K n) X) at hx
    unfold D E
    linarith [le_abs_self (r*runLoss f X (K n) - capG f l)]
  · rw [integral_add' iD iE]
    unfold D
    rw [integral_sub (hn.const_mul r) hi',integral_const_mul,integral_const_mul]

/-- The same pilot family that attains the risk curve also attains
the spatial placement law at every positive finite ratio. -/
theorem attain_placement :
    ∃ B : Rule, (∀ n k, CountableRule (B n k)) ∧
      (∀ n k, 0 < k → ∀ X, FreePartition (B n k X) ∧ runs (B n k X) ≤ k) ∧
      ∀ f : ℝ → ℝ, H1Density f → (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) →
      ∀ l : ℝ, 0 < l → ∃ t, 0 < t ∧ (∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t) ∧
        (∫ x in (0:ℝ)..1, startDens f t x) = l ∧
        ∀ K : ℕ → ℕ, CriticalRatio K l →
          Tracks B f K (fun _ => capG f l) ∧ Placed B f K t := by
  obtain ⟨_,B,_,_,hb,hu⟩ := data_driven_runs
  have hf (n k) (hk : 0 < k) (X) :=
    And.intro (hb.near n k hk X).free (hb.near n k hk X).cap
  refine ⟨B,hb.countable,hf,fun f h hne l hl => ?_⟩
  obtain ⟨t,ht,hm,hmass⟩ := positive_max h hne hl
  refine ⟨t,ht,hm,hmass,fun K hk => ?_⟩
  have hr := (hu f h).critical h hl hk
  refine ⟨hr,placement_of_mean h hl hk ht hm (fun u v => Eventually.of_forall fun n => ?_)
    ((hk.pos hl).mono fun n hn => hf n _ hn) hr.integrable hr.converges⟩
  exact ((hb.countable n (K n)).measurable_comp (φ := fun _ b => (startsIn u v b : ℝ))
    (fun _ => measurable_const)).aemeasurable

end OracleCount.PseudoRegular
