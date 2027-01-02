module

public import PseudoRegular.PairEnergy
public import PseudoRegular.PairProbability
public import PseudoRegular.CandidatePairs
public import PseudoRegular.GoodRegions
import Information.Positive
import Mathlib.Tactic

/-! Strict improvement for every positive critical run budget.
The saving is at least linear in the budget ratio near zero. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot HaarRisk

variable {f : ℝ → ℝ}

private theorem selected_widths {R S : Bins} {u : ℝ × ℝ → ℝ} {a b : ℝ}
    (hr : FreePartition R) (hs : S ⊆ R) (hu : ∀ e ∈ R, 0 < u e)
    (ha : 0 < a) (hw : ∀ e ∈ S, (u e)⁻¹ ∈ Icc a b) :
    ∀ᶠ n : ℕ in atTop, ∀ e ∈ S,
      scale n * rateWidth e (roundedCount u (scale n) e) ∈ Icc (a/2) (b+1) := by
  refine (Finset.eventually_all _).mpr fun e he => ?_
  have h := (rounded_limit (width_pos hr (hs he)) (hu e (hs he))).inv₀ (hu e (hs he)).ne'
  simp only [one_div,inv_inv] at h
  exact scale_limit.eventually (h.eventually (Icc_mem_nhds
    ((half_lt_self ha).trans_le (hw e he).1) ((hw e he).2.trans_lt (lt_add_one _))))

/-- The slope and the range are chosen before the budget fraction.
The sample-size threshold may depend on that fraction. -/
theorem critical_saving (h : H1Density f) (hc : 0 < limitingC f) :
    ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ α →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 8*γ*scale n ≤ k →
      (n:ℝ)^(2/3:ℝ) * (∫ X, runLoss f X k ∂sampleLaw f n) + γ*δ < limitingC f := by
  obtain ⟨L,d,a,b,hL,hd,ha,hb,hreg⟩ := good_regions h hc
  let W := b+1
  have hW : 0 < W := by unfold W; positivity
  let α := L/(12*W)
  have hα : 0 < α := by unfold α; positivity
  let D := (|(2*W)^2 * totalEnergy f|+1)/α
  have hD : 0 < D := by unfold D; positivity
  have hsig : (2*W)^2 * totalEnergy f ≤ D*α := by
    rw [show D*α = _ from div_mul_cancel₀ (|(2*W)^2 * totalEnergy f|+1) hα.ne']
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨δ,hδ,hprob⟩ := pair_probability h (half_pos ha) hW hd hD
  refine ⟨α,δ/2,hα,half_pos hδ,?_⟩
  intro γ hγ hγα
  obtain ⟨R,S,u,hr,hs,hu,hcost,hlen,hf,hw⟩ := hreg (γ*δ/2) (by positivity)
  have happrox := ((rounded_surrogate h hr hu).comp scale_limit).eventually_lt_const hcost
  obtain ⟨_,hcor⟩ := correction_bound h
  filter_upwards [hprob,happrox,selected_widths hr hs hu ha hw,eventually_gt_atTop 0,
    scale_limit.eventually (eventually_ge_atTop (2*W*R.card/L)),
    scale_limit.eventually (eventually_ge_atTop ((R.card:ℝ)/γ)),
    scale_limit.eventually (eventually_ge_atTop (1/γ))] with n hpr happ hwidth hn hbig hrun hsize
  intro k hk
  have ht := scale_pos hn
  let m := roundedCount u (scale n)
  let B := subdivide R m
  have hm := rounded_pos hr hu ht
  have hB : FreePartition B := subdivide_free hr hm
  obtain ⟨P,hcard,hp,he,hdis,hprop⟩ := candidate_pairs hr hs hL (half_pos ha) hW ht hlen hf
    hm hwidth (by rw [mul_comm L]; exact (div_le_iff₀ hL).mp hbig)
  have hcand : 3*α*scale n ≤ P.card := by
    apply le_trans _ hcard
    unfold α
    field_simp
    norm_num
  obtain ⟨Q,hq,hlo,hhi,htrue⟩ := thin_pairs h hn hB hp he hdis (fun p hx => (hprop p hx).1.2)
    hγα hD hsig (by rw [mul_comm]; exact (div_le_iff₀ hγ).mp hsize) hcand
  have hcap : runs B + 2*Q.card ≤ k := by
    have hR : (runs B:ℝ) ≤ R.card := by exact_mod_cast runs_subdivide_le R m
    have hle : (runs B:ℝ) + 2*Q.card ≤ k := by
      linarith only [hR,hhi,hk,(div_le_iff₀ hγ).mp hrun,mul_pos hγ ht]
    exact_mod_cast hle
  have hpair := expected_pair_bound h hn hB Q (fun p hx => hp p (hq hx))
    (fun p hx => he p (hq hx)) (fun _ hi _ hj hij => hdis (hq hi) (hq hj) hij)
    hcap htrue (δ := δ) (by
      intro p hx
      have hx' := hq hx
      obtain ⟨hl,hlm,hmr,hr'⟩ := BinPair.proper hB (hp p hx')
      exact hpr _ _ _ hl hlm hmr hr' (he _ hx') (hprop p hx').1 (hprop p hx').2)
  have hdet : scale n ^ 2 * expected f n B < limitingC f + γ*δ/2 := by
    refine lt_of_le_of_lt ?_ (show surrogate f (scale n) B < _ from happ)
    rw [← expected_eq h hn hB]
    exact le_add_of_nonneg_right (div_nonneg (hcor B hB).1 ht.le)
  rw [← scale_sq]
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [← scale_cube n] at hpair
  linarith only [hpair,mul_le_mul_of_nonneg_right hlo hδ.le,mul_lt_mul_of_pos_left hdet ht]


/-- For each fixed positive threshold ρ the same bound holds for all caps
above ρ n^(1/3). The constant c depends only on the density. -/
theorem critical_improvement (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ρ * scale n ≤ k →
      (n:ℝ)^(2/3:ℝ) * (∫ X, runLoss f X k ∂sampleLaw f n) ≤ limitingC f - c * min ρ 1 := by
  obtain ⟨α,δ,hα,hδ,hgain⟩ := critical_saving h
    (mul_pos regularK_pos (Information.J_pos h hne))
  let β := min α (1/8)
  have hβ : 0 < β := by unfold β; positivity
  refine ⟨β*δ,by positivity,?_⟩
  intro ρ hρ
  have hp : 0 < min ρ 1 := by positivity
  have hγ : β * min ρ 1 ≤ α :=
    (mul_le_of_le_one_right hβ.le (min_le_right _ _)).trans (min_le_left _ _)
  have hsmall : 8*(β * min ρ 1) ≤ ρ := by
    linarith only [mul_le_mul_of_nonneg_right (show β ≤ 1/8 from min_le_right _ _) hp.le,
      min_le_left ρ 1]
  filter_upwards [hgain _ (mul_pos hβ hp) hγ,eventually_gt_atTop 0] with n hn hn' k hk
  linarith only [hn k ((mul_le_mul_of_nonneg_right hsmall (scale_pos hn').le).trans hk)]

theorem critical_limsup (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {K : ℕ → ℕ} (hk : 0 < liminf (fun n => (K n:ℝ)/scale n) atTop) :
    limsup (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, runLoss f X (K n) ∂sampleLaw f n) atTop <
      limitingC f := by
  obtain ⟨ρ,hρ,hlo⟩ := exists_between hk
  have he := eventually_lt_of_lt_liminf hlo (isBoundedUnder_of_eventually_ge
    (a := (0:ℝ)) (by filter_upwards [eventually_gt_atTop 0] with n hn
                     exact div_nonneg (Nat.cast_nonneg _) (scale_pos hn).le))
  obtain ⟨c,hc,hu⟩ := critical_improvement h hne
  refine lt_of_le_of_lt (limsup_le_of_le ?_ ?_)
    (sub_lt_self (limitingC f) (show 0 < c * min ρ 1 by positivity))
  · exact (isBoundedUnder_of_eventually_ge (a := (0:ℝ))
      (Eventually.of_forall fun n => mul_nonneg (by positivity)
        (integral_nonneg fun X => runLoss_nonneg f X (K n)))).isCoboundedUnder_le
  · filter_upwards [he,hu ρ hρ,eventually_gt_atTop 0] with n hn hq hn'
    exact hq _ ((lt_div_iff₀ (scale_pos hn')).mp hn).le


variable {K : ℕ → ℕ}

private theorem mean_of_l1 (h : H1Density f) (hk : ∀ᶠ n in atTop, 0 < K n)
    (hl : Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n)|
      ∂sampleLaw f n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (∫ X, runLoss f X (K n) ∂sampleLaw f n) -
      fixedC f (K n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hl.eventually_lt_const he,eventually_gt_atTop 0,hk] with n hd hn hp
  have := h.prob
  have hi := (runLoss_int h hn hp).const_mul ((n:ℝ)^(2/3:ℝ))
  have hu := abs_integral_le_integral_abs (μ := sampleLaw f n)
    (f := fun X => (n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n))
  rw [integral_sub hi (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at hu
  rw [Real.dist_eq,sub_zero]
  exact hu.trans_lt hd
/-- Mean tracking of the deterministic leading term characterizes the
subcritical regime, even when the normalized budget does not converge. -/
theorem mean_tracking_iff (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hk : ∀ᶠ n in atTop, 0 < K n) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (∫ X, runLoss f X (K n) ∂sampleLaw f n) -
      fixedC f (K n)) atTop (𝓝 0) ↔ Subcritical K := by
  constructor
  · intro ht
    obtain ⟨c,hc,hgain⟩ := critical_improvement h hne
    refine ⟨hk,Metric.tendsto_nhds.mpr ?_⟩
    intro ε he
    have hp : 0 < c * min ε 1 := by positivity
    filter_upwards [hk,hgain ε he,ht.eventually_const_lt (neg_lt_zero.mpr hp),
      eventually_gt_atTop 0] with n hn hg hl hn'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (scale_pos hn').le),
      div_lt_iff₀ (scale_pos hn')]
    by_contra! hh
    linarith only [hg (K n) hh,limitingC_le h hn,hl]
  · exact fun hs => mean_of_l1 h hk (subcritical_iid h hs).2

theorem l1_tracking_iff (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hk : ∀ᶠ n in atTop, 0 < K n) :
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * runLoss f X (K n) - fixedC f (K n)|
      ∂sampleLaw f n) atTop (𝓝 0) ↔ Subcritical K :=
  ⟨fun hl => (mean_tracking_iff h hne hk).mp (mean_of_l1 h hk hl),
   fun hs => (subcritical_iid h hs).2⟩

theorem ae_tracking_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ∀ n : ℕ, Ω → Fin n → ℝ} (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hk : ∀ᶠ n in atTop, 0 < K n) (hz : ∀ n, HasLaw (Z n) (sampleLaw f n) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (Z n ω) (K n) -
      fixedC f (K n)) atTop (𝓝 0)) ↔ Subcritical K :=
  ⟨fun hae => (l1_tracking_iff h hne hk).mp (tracking_l1_of_ae h hk hz hae),
   fun hs => (subcritical_oracle h hs hz).1⟩

/-- The leading-order advantage of sample-dependent selection vanishes
exactly when the number of permitted runs is o(n^(1/3)). -/
theorem oracle_gap_iff (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hk : ∀ᶠ n in atTop, 0 < K n) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (deterministic f n (K n) -
      ∫ X, runLoss f X (K n) ∂sampleLaw f n)) atTop (𝓝 0) ↔ Subcritical K := by
  rw [← mean_tracking_iff h hne hk]
  have hd := deterministic_limit h hk
  constructor <;> intro ht <;> have hu := hd.sub ht <;> rw [sub_zero] at hu <;>
    refine hu.congr' (Eventually.of_forall fun n => ?_) <;> ring

end OracleCount.PseudoRegular
