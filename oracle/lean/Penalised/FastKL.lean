module
public import Penalised.FastTransfer
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! An empty bin is forced on a positive-probability event for every near fit. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology InformationTheory
open scoped Classical ENNReal

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {w γ p : ℝ} {f g : ℝ → ℝ}

/-- The price-free per-observation gain on the half-interval competitor. -/
theorem half_gain (hg : 0 ≤ γ) : 0 < Bias.phi γ 2 / 2 := by
  rcases hg.eq_or_lt with h|h
  · rw [← h]
    simp [Bias.phi]
    positivity
  have hh : (2:ℝ) < 2^(1+γ) := by
    simpa using (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (show (1:ℝ)<1+γ by linarith))
  simp only [Bias.phi,h.ne', ↓reduceIte]
  have := sub_pos.mpr hh
  positivity

private theorem only_first (hX : ∀ i, X i ∈ Ico (0:ℝ) w)
    (hD : Valid w D) (hpos : ∀ e ∈ D, sampleHeight X e.1 e.2 ≠ 0) :
    D = {(0,1)} := by
  obtain ⟨e,he,he'⟩ := hD.1.covers 0 ⟨le_rfl,zero_lt_one⟩
  have hl := le_antisymm he'.1 (hD.1.proper _ he).1
  have hr : w ≤ e.2 := by linarith [hD.2 e he]
  have hall (b) (hb : b ∈ D) : b = e := by
    rcases hD.1.sep b hb e he with h|h|h
    · exact h
    · obtain ⟨h1,h2,_⟩ := hD.1.proper _ hb
      linarith
    exfalso
    apply hpos b hb
    have hz (i : Fin n) : ¬ (b.1 ≤ X i ∧ X i < b.2) :=
      fun hi => (hX i).2.not_ge (hr.trans (h.trans hi.1))
    simp [sampleHeight,sampleMass,hz]
  have hu : e.2 = 1 := by
    apply le_antisymm (hD.1.proper _ he).2.2
    by_contra! h
    obtain ⟨b,hb,hb'⟩ := hD.1.covers e.2 ⟨he'.2.le,h⟩
    rw [hall b hb] at hb'
    exact lt_irrefl _ hb'.2
  have heq : e = (0,1) := Prod.ext hl hu
  rw [← heq]
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨he,hall⟩

theorem forced_empty (hg : 0 ≤ γ) (hn : 0 < n) (hw : w ≤ 1/2) (hp : 0 ≤ p)
    (hgain : p+1 < n*(Bias.phi γ 2/2)) (hX : ∀ i, X i ∈ Ico (0:ℝ) w)
    (hD : NearMax w 1 (criterion γ p X) D) :
    ∃ e ∈ D, sampleHeight X e.1 e.2 = 0 := by
  by_contra! h
  have hu := only_first hX hD.valid h
  let B : Bins := {(0,1/2),(1/2,1)}
  have hv : Valid w B := by
    have h0 := (unit_partition (G := 1) (by decide)).free
    refine ⟨?_,?_⟩
    · simpa [splitBin,B] using h0.split (l := 0) (r := 1) (x := 1/2) (by simp)
        (by norm_num) (by norm_num) trivial
    intro e he
    simp [B] at he
    rcases he with rfl|rfl <;> dsimp <;> linarith
  have hm (r : ℝ) (hr : w ≤ r) : sampleMass X 0 r = 1 := by
    have h1 (i) : 0 ≤ X i ∧ X i < r := ⟨(hX i).1,(hX i).2.trans_le hr⟩
    simp [sampleMass,h1,div_self (by positivity : (n:ℝ) ≠ 0)]
  have hz : sampleMass X (1/2) 1 = 0 := by
    have h1 (i) : ¬ (1/2 ≤ X i ∧ X i < 1) := fun hi => (hX i).2.not_ge (hw.trans hi.1)
    simp only [sampleMass,h1, ↓reduceIte,Finset.sum_const_zero,zero_div]
  have h0 : Bias.phi γ 0 = 0 := by
    unfold Bias.phi
    split
    · simp
    simp [zero_rpow (by positivity : 1+γ ≠ 0)]
  have h1 : Bias.phi γ 1 = 0 := by simp [Bias.phi]
  have hcmp := hD.bound B hv
  rw [hu] at hcmp
  norm_num [criterion,penalty,B,sampleHeight,hm _ hw,hm 1 (by linarith),hz,h0,h1] at hcmp
  have hprice : (0:ℝ)^γ ≤ 1 := by
    by_cases hg : γ = 0
    · simp [hg]
    simp [zero_rpow hg]
  linarith only [hcmp,hgain,mul_le_mul_of_nonneg_left hprice hp]

variable {a A : ℝ}

private theorem interval_ne_zero (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    densLaw f (Ico l r) ≠ 0 := by
  have h := mass_eq hf (n := 2) le_rfl hl hlr.le hr
  have hp := (mul_pos ha (sub_pos.mpr hlr)).trans_le (hs l r hl hlr.le hr).1
  intro hz
  simp [mean,Measure.real,hz] at h
  linarith

theorem forward_kl_empty (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hd : FreePartition D) {e : ℝ × ℝ} (he : e ∈ D) (hz : sampleHeight X e.1 e.2 = 0) :
    klDiv (densLaw f) (densLaw (histogram X D)) = ∞ := by
  apply klDiv_of_not_ac
  intro hac
  obtain ⟨hl,hlr,hr⟩ := hd.proper e he
  apply interval_ne_zero hf hs ha hl hlr hr
  apply hac
  rw [densLaw,withDensity_apply _ measurableSet_Ico]
  have eq : EqOn (fun x => ENNReal.ofReal (histogram X D x)) (fun _ => 0) (Ico e.1 e.2) := by
    intro x hx
    simp [hd.histogram_eq X he hx,hz]
  rw [setLIntegral_congr_fun measurableSet_Ico eq]
  simp

/-- A measurable rectangle suffices even if the fit is not measurable.
The lower integral is already infinite. -/
theorem infinite_kl (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hg : 0 ≤ γ) (hn : 0 < n) (hw : 0 < w) (hw' : w ≤ 1/2) (hp : 0 ≤ p)
    (hgain : p+1 < n*(Bias.phi γ 2/2)) {E : (Fin n → ℝ) → Bins}
    (he : ∀ᵐ X ∂iidLaw (densLaw f) n, NearMax w 1 (criterion γ p X) (E X)) :
    (∫⁻ X, klDiv (densLaw f) (densLaw (histogram X (E X))) ∂iidLaw (densLaw f) n) = ∞ := by
  have := hf.prob
  let S := univ.pi (fun _ : Fin n => Ico (0:ℝ) w)
  have hm : MeasurableSet S := (measurableSet_pi (countable_univ)).mpr
    (Or.inl fun _ _ => measurableSet_Ico)
  have hpos : iidLaw (densLaw f) n S ≠ 0 := by
    unfold S iidLaw
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
      interval_ne_zero hf hs ha le_rfl hw (by linarith)
  apply top_unique
  have htop : (∫⁻ X, S.indicator (fun _ => ∞) X ∂iidLaw (densLaw f) n) = ∞ := by
    rw [lintegral_indicator hm,setLIntegral_const,ENNReal.top_mul hpos]
  refine htop.ge.trans (lintegral_mono_ae ?_)
  filter_upwards [he] with X hx
  by_cases hX : X ∈ S
  · obtain ⟨e,he',hz⟩ := forced_empty hg hn hw' hp hgain (fun i => hX i (mem_univ i)) hx
    rw [forward_kl_empty hf hs ha hx.valid.1 he' hz]
    exact le_top
  rw [indicator_of_notMem hX]
  exact bot_le

variable {u b : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap u
local notation "δ" => countScale (Fast.gap u)

/-- Expected forward KL is infinite for every sufficiently large sample size,
although the probability of an empty fitted bin tends to zero. -/
theorem eventual_infinite_kl (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hg : 0 ≤ γ) (hw : Dense u) (hb : Margin u b) (he : FittedRows f γ u b E) :
    ∀ᶠ n in atTop, (∫⁻ X, klDiv (densLaw f) (densLaw (histogram X (E n X)))
      ∂iidLaw (densLaw f) n) = ∞ := by
  have hgain := half_gain hg
  filter_upwards [he,hw.scales.identity,hb.pos,hb.zero.eventually (ge_mem_nhds zero_lt_one),
    hw.gap_top.eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_ge_atTop 2),
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hw.scales.count_top).eventually
      (eventually_gt_atTop (3/(Bias.phi γ 2/2))),eventually_ge_atTop 1]
    with n hn hi hb₁ hb₂ hl hd ht hn'
  have hl' := zero_lt_one.trans_le hl
  have hd' : 0 < δ n := by linarith
  have hwidth : u n ≤ 1/2 := by
    have h1 : 1 ≤ exp (Λ n/2) := one_le_exp_iff.mpr (by positivity)
    have h2 := one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/3)
    have h3 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd'.le h1) hi.1.le
    have h4 := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hd'.le (exp_pos (Λ n/2)).le) hi.1.le) h2
    linarith only [h3,h4,hi.2.2,mul_le_mul_of_nonneg_right hd hi.1.le]
  refine infinite_kl hf hs ha hg hn' hi.1 hwidth (by positivity) ?_ hn
  change 3/(Bias.phi γ 2/2) < (δ n)^3 at ht
  rw [scale_identity n hl']
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hgain).mp ht) hl',
    mul_le_mul_of_nonneg_right hb₂ hl'.le,hl]

end OracleCount.Penalised.Extreme.Fast
