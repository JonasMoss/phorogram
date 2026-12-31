import ScanCount.Stein
import ScanCount.Height
import Mathlib.Tactic

/-! # The fourth moment of the centred score of the best fit with k bins -/

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber
open Penalised.Extreme (PrefixBudget)
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain minus)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n k : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w a b z : ℝ}

theorem one_total (h : Chain w a b l) (hw : 0 < w) :
    0 ≤ ShortBins.total (one X z) l ∧ ShortBins.total (one X z) l ≤ 1/w := by
  induction h with
  | nil a => simp; exact hw.le
  | @cons a r b l h t ih =>
    by_cases h1 : a ≤ z ∧ z < r
    · rw [one_head h t hw h1.1 h1.2]
      have := ShortBins.mass_nonneg X a r
      have := ShortBins.mass_le_one X a r
      exact ⟨div_nonneg (by assumption) (by linarith), by gcongr⟩
    · rw [ShortBins.total_cons, one, ite_eq_right h1, zero_add]; exact ih

theorem hgt_total {d : Fin (k+1) → ℝ} (h : WideCuts w d) : ∃ l, Chain w 0 1 l ∧ l.length = k ∧
    (∀ (X : Fin n → ℝ) z, hgt X d z = ShortBins.total (one X z) l) ∧
    ∀ φ : ℝ × ℝ → ℝ, ∑ j : Fin k, φ (d j.castSucc, d j.succ) = ShortBins.total φ l := by
  obtain ⟨l, h1, h2, h3⟩ := ShortBins.of_cuts h
  exact ⟨l, h1, h2, fun X z => h3 _, h3⟩

theorem hgt_out (h : Chain w 0 1 l) (hw : 0 < w) (hz : ¬(0 ≤ z ∧ z < 1)) :
    ShortBins.total (one X z) l = 0 := by
  rcases lt_or_ge z 0 with h1 | h1
  · exact one_before h hw h1
  · have h2 : 1 ≤ z := by by_contra h'; exact hz ⟨h1, not_le.mp h'⟩
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := (Chain.mem h hw e he).2.2
    exact ite_eq_right fun h' => by linarith [h'.2]

theorem Reg.cut1_mem (h : Reg f g c F K) (z : ℝ) : 0 ≤ cut1 f z ∧ cut1 f z ≤ F := by
  unfold cut1
  split_ifs with h1
  · have := h.low z ⟨h1.1, h1.2.le⟩; have := h.c_pos
    exact ⟨by linarith, h.high z ⟨h1.1, h1.2.le⟩⟩
  · exact ⟨le_rfl, h.F_pos.le⟩

theorem Reg.cut1_meas (h : Reg f g c F K) : Measurable (cut1 f) :=
  Measurable.ite ((measurableSet_Ici).inter measurableSet_Iio) h.dens.cont.measurable measurable_const

theorem hgt_meas {d : (Fin n → ℝ) → Fin (k+1) → ℝ} (hd : Measurable d) :
    Measurable (Function.uncurry fun X z => hgt X (d X) z) := by
  have hj (j) : Measurable fun X => d X j := (measurable_pi_apply j).comp hd
  have e : (Function.uncurry fun X z => hgt X (d X) z) = fun q : (Fin n → ℝ) × ℝ => ∑ j : Fin k,
      one q.1 q.2 (d q.1 j.castSucc, d q.1 j.succ) := rfl
  rw [e]
  refine Finset.measurable_sum _ fun j _ => ?_
  simp only [one]
  exact Measurable.ite ((measurableSet_le ((hj _).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((hj _).comp measurable_fst)))
    (((mass_meas (hj _) (hj _)).comp measurable_fst).div
      (((hj _).comp measurable_fst).sub ((hj _).comp measurable_fst))) measurable_const

/-- The mean of a function under the density f. -/
theorem law_mean (hf : Continuous f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h : ℝ → ℝ) :
    ∫ x, h x ∂densLaw f = ∫ x in (0:ℝ)..1, f x * h x := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    simp [ENNReal.toReal_ofReal (h0 x ⟨hx.1.le, hx.2⟩)]

/-- The mean square of the error of the heights under the density. -/
theorem Reg.mean_loss (h : Reg f g c F K) (hl : Chain w 0 1 l) (hw : 0 < w) (X : Fin n → ℝ) :
    ∫ z, (ShortBins.total (one X z) l - cut1 f z)^2 ∂densLaw f ≤
      F*(ShortBins.total (ShortBins.bias f) l + ShortBins.total (ShortBins.noise f X) l) := by
  obtain ⟨i1, i2⟩ := chain_loss hl hw h.dens.cont X
  have hF := h.F_pos
  rw [law_mean h.dens.cont fun x hx => h.c_pos.le.trans (h.low x hx), ← i2,
    ← intervalIntegral.integral_const_mul]
  have hb : ∀ᵐ x ∂volume, x ∈ Ioc (0:ℝ) 1 → f x*(ShortBins.total (one X x) l - cut1 f x)^2 ≤
      F*(ShortBins.total (one X x) l - f x)^2 := by
    filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx hx'
    rw [cut1, ite_eq_left ⟨hx'.1.le, lt_of_le_of_ne hx'.2 hx⟩]
    exact mul_le_mul_of_nonneg_right (h.high x ⟨hx'.1.le, hx'.2⟩) (sq_nonneg _)
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx =>
    mul_nonneg (h.c_pos.le.trans (h.low x ⟨hx.1.le, hx.2⟩)) (sq_nonneg _)))
    ((i1.const_mul F).1) ((ae_restrict_iff' measurableSet_Ioc).mpr hb)

theorem Reg.com_bound (h : Reg f g c F K) (hn : 0 < n) (X : Fin n → ℝ) : |com f X| ≤ F + F^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF := h.F_pos
  have e : com f X = ((∑ i, cut1 f (X i)) - n*∫ t in (0:ℝ)..1, f t*f t)/n := by
    simp [com, lin, Penalised.Extreme.Fast.localTerm, cut1]
  have h1 : 0 ≤ ∑ i, cut1 f (X i) := Finset.sum_nonneg fun i _ => (h.cut1_mem _).1
  have h2 : ∑ i, cut1 f (X i) ≤ n*F := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (h.cut1_mem (X i)).2
    simpa using this
  have h3 : 0 ≤ ∫ t in (0:ℝ)..1, f t*f t := intervalIntegral.integral_nonneg_of_forall zero_le_one
    fun t => mul_self_nonneg _
  have h4 : ∫ t in (0:ℝ)..1, f t*f t ≤ F^2 := by
    have := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one (α := ℝ))
      ((h.dens.cont.mul h.dens.cont).intervalIntegrable _ _) (intervalIntegrable_const (c := F^2)) fun x hx => by
        have := h.high x hx; have := h.low x hx; have := h.c_pos
        show f x*f x ≤ F^2
        nlinarith
    simpa using this
  rw [e, sub_div, mul_div_cancel_left₀ _ hn'.ne']
  have h5 : 0 ≤ (∑ i, cut1 f (X i))/n := by positivity
  have h6 : (∑ i, cut1 f (X i))/n ≤ F := by rw [div_le_iff₀ hn']; linarith
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg F]

/-- The bound on the effect of an observation. -/
def eff (f : ℝ → ℝ) (ρ : ℝ) (d : (Fin n → ℝ) → Fin (k+1) → ℝ) (i : Fin n) (X : Fin n → ℝ) (z : ℝ) : ℝ :=
  ρ + 2/n*(|hgt X (d X) (X i) - cut1 f (X i)| + |hgt X (d X) z - cut1 f z|)

/-- The sum of the squared effects. -/
theorem Reg.eff_sum (h : Reg f g c F K) (hn : 0 < n) (hw : 0 < w) {d : (Fin n → ℝ) → Fin (k+1) → ℝ}
    (hdm : Measurable d) (hl : Chain w 0 1 l)
    (hgl : ∀ z, hgt X (d X) z = ShortBins.total (one X z) l) (hlow : Low X w (F+1)) (ρ : ℝ) :
    ∑ i, ∫ z, eff f ρ d i X z^2 ∂densLaw f ≤ 3*n*ρ^2 + 12/n*((5*F+4)*(ShortBins.total (ShortBins.bias f) l +
      ShortBins.total (ShortBins.noise f X) l) + (F+1)*(16*K^2*w^2)) := by
  have hprob := h.dens.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF := h.F_pos
  set L := ShortBins.total (ShortBins.bias f) l + ShortBins.total (ShortBins.noise f X) l
  have hN : 0 ≤ ShortBins.total (ShortBins.noise f X) l := List.sum_nonneg fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ShortBins.noise_nonneg (by linarith [(Chain.mem hl hw e he).2.1])
  set A := fun i => (hgt X (d X) (X i) - cut1 f (X i))^2
  have hm : Measurable fun z => (hgt X (d X) z - cut1 f z)^2 :=
    (((hgt_meas hdm).comp measurable_prodMk_left).sub h.cut1_meas).pow_const 2
  have hbd : ∀ z, |hgt X (d X) z - cut1 f z| ≤ 1/w + F := fun z => by
    have h1 := one_total (X := X) (z := z) hl hw
    rw [← hgl] at h1
    have h2 := h.cut1_mem z
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hi : Integrable (fun z => (hgt X (d X) z - cut1 f z)^2) (densLaw f) :=
    Integrable.of_bound hm.aestronglyMeasurable ((1/w+F)^2) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd z) 2)
  have h1 : ∀ i, ∫ z, eff f ρ d i X z^2 ∂densLaw f ≤ 3*ρ^2 + 12/(n:ℝ)^2*A i +
      12/(n:ℝ)^2*∫ z, (hgt X (d X) z - cut1 f z)^2 ∂densLaw f := fun i => by
    have h2 : ∫ z, eff f ρ d i X z^2 ∂densLaw f ≤ ∫ z, ((3*ρ^2 + 12/(n:ℝ)^2*A i) +
        12/(n:ℝ)^2*(hgt X (d X) z - cut1 f z)^2) ∂densLaw f := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((integrable_const _).add (hi.const_mul _)) (ae_of_all _ fun z => ?_)
      simp only [eff, A]
      rw [← sq_abs (hgt X (d X) (X i) - cut1 f (X i)), ← sq_abs (hgt X (d X) z - cut1 f z)]
      set p := |hgt X (d X) (X i) - cut1 f (X i)|
      set q := |hgt X (d X) z - cut1 f z|
      have e : 3*ρ^2 + 12/(n:ℝ)^2*p^2 + 12/(n:ℝ)^2*q^2 =
          3*(ρ^2 + (2/n*p)^2 + (2/n*q)^2) := by ring
      rw [e, mul_add]
      nlinarith [sq_nonneg (ρ - 2/n*p), sq_nonneg (ρ - 2/n*q), sq_nonneg (2/n*p - 2/n*q)]
    refine h2.trans (le_of_eq ?_)
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]; simp
  have h3 : ∑ i, A i ≤ n*(F+1)*(4*L + 16*K^2*w^2) := by
    have h4 := h.obs_chain (l := l) hn hw (by positivity) hlow hl le_rfl le_rfl
    refine le_trans (le_of_eq ?_) (h4.trans ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [A, hgl]
      split_ifs with h5
      · rw [cut1, ite_eq_left h5]
      · rw [hgt_out hl hw h5, cut1, ite_eq_right h5]; ring
    · rw [sub_zero, mul_one]; gcongr; linarith
  have h5 := h.mean_loss hl hw X
  simp only [← hgl] at h5
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h6 : 12/(n:ℝ)^2*∑ i, A i ≤ 12/(n:ℝ)^2*(n*(F+1)*(4*L + 16*K^2*w^2)) := by gcongr
  have h7 : (n:ℝ)*(12/(n:ℝ)^2*∫ z, (hgt X (d X) z - cut1 f z)^2 ∂densLaw f) ≤ n*(12/(n:ℝ)^2*(F*L)) := by gcongr
  have h8 : 12/(n:ℝ)^2*(n*(F+1)*(4*L + 16*K^2*w^2)) + n*(12/(n:ℝ)^2*(F*L)) =
      12/n*((5*F+4)*L + (F+1)*(16*K^2*w^2)) := by field_simp; ring
  rw [Finset.mul_sum] at h6
  linarith

end OracleCount.ScanCount
