module

public import Information.Floor
public import CountClt.WindowMoments
import Mathlib.Tactic

@[expose] public section

/-! # The deterministic floor when bin counts are Poisson

The cost of a bin is its scaled bias plus the squared scaled error of its count, clipped at M.
The lower bound of `Floor` holds with a Poisson count in place of the binomial one. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {M l r : ℝ}

/-- Expected count of a bin. -/
def binRate (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) : ℝ≥0 := n * ((densLaw f) (Ico l r)).toNNReal

/-- Scaled error of the height of a bin with k observations. -/
def countErr (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) (k : ℕ) : ℝ :=
  widthScale n * ((k:ℝ)/n - ∫ x in l..r, f x) / (r-l)

/-- Scaled bias of a bin, per unit length. -/
def binBias (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) : ℝ :=
  widthScale n^2 * (SharpRisk.bias (ext f) l r / (r-l))

/-- Clipped scaled loss per unit length of a bin with k observations. -/
def countCost (f : ℝ → ℝ) (n : ℕ) (M l r : ℝ) (k : ℕ) : ℝ :=
  min (binBias f n l r + countErr f n l r k^2) M

def poisMean (f : ℝ → ℝ) (n : ℕ) (M l r : ℝ) : ℝ :=
  ∫ k, countCost f n M l r k ∂poissonMeasure (binRate f n l r)

theorem binBias_nonneg (f : ℝ → ℝ) (n : ℕ) (h : l ≤ r) : 0 ≤ binBias f n l r :=
  mul_nonneg (sq_nonneg _) (div_nonneg (bias_nonneg h) (sub_nonneg.mpr h))

theorem countCost_nonneg (f : ℝ → ℝ) (n : ℕ) (hM : 0 ≤ M) (h : l ≤ r) (k : ℕ) :
    0 ≤ countCost f n M l r k :=
  le_min (add_nonneg (binBias_nonneg f n h) (sq_nonneg _)) hM

theorem countCost_int (f : ℝ → ℝ) (n : ℕ) (hM : 0 ≤ M) (h : l ≤ r) (s : ℝ≥0) :
    Integrable (countCost f n M l r) (poissonMeasure s) :=
  Integrable.of_mem_Icc 0 M (measurable_of_countable _).aemeasurable
    (ae_of_all _ fun k => ⟨countCost_nonneg f n hM h k, min_le_right _ _⟩)

theorem poisMean_nonneg (f : ℝ → ℝ) (n : ℕ) (hM : 0 ≤ M) (h : l ≤ r) :
    0 ≤ poisMean f n M l r := integral_nonneg fun k => countCost_nonneg f n hM h k

theorem poisMean_mono (f : ℝ → ℝ) (n : ℕ) {N : ℝ} (hM : 0 ≤ M) (hMN : M ≤ N) (h : l ≤ r) :
    poisMean f n M l r ≤ poisMean f n N l r :=
  integral_mono (countCost_int f n hM h _) (countCost_int f n (hM.trans hMN) h _)
    fun _ => min_le_min le_rfl hMN

theorem binRate_eq (hf : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    (binRate f n l r : ℝ) = n * ∫ x in l..r, f x := by
  rw [binRate, NNReal.coe_mul, NNReal.coe_natCast, ← ext_mass hf hl hlr hr, ← hf.law_ext]
  exact congrArg ((n:ℝ) * ·) (densLaw_Ico hf.dens hl hlr.le hr)

/-- Second and fourth moment of the scaled count error. -/
theorem countErr_moments (hf : H1Density f) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) :
    let v := (∫ x in l..r, f x) / (widthScale n * (r-l)^2)
    let μ := poissonMeasure (binRate f n l r)
    Integrable (fun k => countErr f n l r k^2) μ ∧ Integrable (fun k => countErr f n l r k^4) μ ∧
    (∫ k, countErr f n l r k^2 ∂μ) = v ∧
    (1/2 ≤ (n:ℝ) * (∫ x in l..r, f x) → (∫ k, countErr f n l r k^4 ∂μ) ≤ 5*v^2) := by
  intro v μ
  set p := ∫ x in l..r, f x
  have hp : (binRate f n l r : ℝ) = n*p := binRate_eq hf hl hlr hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have hc := scale_cube n
  have hh : 0 < r-l := sub_pos.mpr hlr
  let t := widthScale n/(n*(r-l))
  have e (k : ℕ) : countErr f n l r k = t * ((k:ℝ) - binRate f n l r) := by
    rw [hp]; unfold countErr; change widthScale n * ((k:ℝ)/n - p)/(r-l) = _
    unfold t; field_simp
  obtain ⟨-,i2,-,e2⟩ := poisson_centered (binRate f n l r)
  obtain ⟨i4,e4⟩ := CLT.poisson_centered_four (binRate f n l r)
  simp only [e, mul_pow]
  have ht : t^2 * (n*p) = v := by unfold t v; rw [← hc]; field_simp; rfl
  refine ⟨i2.const_mul _, i4.const_mul _, ?_, fun h => ?_⟩
  · rw [integral_const_mul, e2, hp, ht]
  · rw [integral_const_mul, e4, hp, ← ht]
    have : (n:ℝ)*p ≤ 2*((n*p)^2) := by nlinarith
    calc t^4*(3*(n*p)^2+n*p) ≤ t^4*(3*(n*p)^2+2*(n*p)^2) := by gcongr
      _ = _ := by ring

theorem countErr_tiny (hn : 0 < n) (hlr : l < r) (hp0 : 0 ≤ ∫ x in l..r, f x)
    (hp : (n:ℝ) * (∫ x in l..r, f x) ≤ 1/2) (k : ℕ) :
    widthScale n^2 * ((∫ x in l..r, f x)/(r-l))^2 ≤ countErr f n l r k^2 := by
  set p := ∫ x in l..r, f x
  have h : p^2 ≤ ((k:ℝ)/n - p)^2 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    have hk : (1:ℝ) ≤ k := by exact_mod_cast h
    have hu : 2*p ≤ (k:ℝ)/n := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    nlinarith
  change _ ≤ (widthScale n * ((k:ℝ)/n - p)/(r-l))^2
  rw [mul_div_assoc, mul_pow, div_pow, div_pow]
  gcongr

theorem poisMean_const {b : ℝ} (hM : 0 ≤ M) (hbM : b ≤ M) (hlr : l ≤ r)
    (h : ∀ k, b ≤ binBias f n l r + countErr f n l r k^2) : b ≤ poisMean f n M l r := by
  have := integral_mono (μ := poissonMeasure (binRate f n l r)) (integrable_const b)
    (countCost_int f n hM hlr _) fun k => le_min (h k) hbM
  rw [integral_const, probReal_univ, one_smul] at this
  exact this

theorem poisson_local (hf : H1Density f) :
    ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ l r : ℝ, 0 ≤ l → l ≤ x → x < r → r ≤ 1 →
        target (deriv f x) (f x) - ε ≤ poisMean f n M l r := by
  filter_upwards [ext_ae_deriv hf, ae_restrict_mem measurableSet_Ico] with x hd hx
  intro ε he
  let g := target (deriv f x) (f x)
  change ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ l r : ℝ, 0 ≤ l → l ≤ x → x < r → r ≤ 1 →
    g - ε ≤ poisMean f n M l r
  by_cases hsmall : g ≤ ε
  · refine ⟨1,one_pos,Eventually.of_forall fun n l r _ hl hr _ => ?_⟩
    exact (sub_nonpos.mpr hsmall).trans (poisMean_nonneg f n zero_le_one (hl.trans hr.le))
  have hg := lt_of_not_ge hsmall
  have hx' := Ico_subset_Icc_self hx
  have ha : deriv f x ≠ 0 := by
    intro h
    simp [g, target,h,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] at hg
    linarith
  have hb : 0 < f x := (hf.nonneg x hx').lt_of_ne fun h => by
    simp [g,target,← h,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] at hg
    linarith
  obtain ⟨η,hη,hmn⟩ := robust_min ha hb (half_pos he)
  obtain ⟨ρ,hρ,hbias⟩ := bias_small_ratio hf.dens.cont hd hη
  obtain ⟨σ,hσ,hmass⟩ := mass_small_ratio hf.dens.cont
    (show 0 < ext f x by rwa [ext_eq hx']) hη
  obtain ⟨κ,hκ,hbig⟩ := bias_large_ratio hf.dens.cont hd ha (lt_min hρ hσ)
  let b := g-ε/2
  have hb' : 0 < b := by unfold b; linarith
  have hbg : g - ε ≤ b := by unfold b; linarith
  let M := max b (7*b^2/(ε/2))
  have hMb : b ≤ M := le_max_left _ _
  have hM := hb'.trans_le hMb
  have hcut : 7*b^2/M ≤ ε/2 := by
    rw [div_le_iff₀ hM, mul_comm (ε/2)]
    exact (div_le_iff₀ (half_pos he)).mp (le_max_right _ _)
  have hlim : Tendsto (fun n => widthScale n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp scale_top
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_gt_atTop 0, (hlim.atTop_mul_const hκ).eventually_ge_atTop b,
    (hlim.atTop_mul_const (show 0 < (f x/2)^2 by positivity)).eventually_ge_atTop b]
    with n hn hn1 hn2
  intro l r hl hlx hxr hr
  have hlr := hlx.trans_lt hxr
  have hh := sub_pos.mpr hlr
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have hb0 : 0 ≤ binBias f n l r := binBias_nonneg f n hlr.le
  rcases le_total (min ρ σ) (r-l) with hw | hw
  · refine hbg.trans (poisMean_const hM.le hMb hlr.le fun k => ?_)
    exact (hn1.trans (mul_le_mul_of_nonneg_left (hbig l r hl hlx hxr.le hr hw)
      (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hρ',hσ'⟩ := le_min_iff.mp hw
  have hp := hmass l r hlx hxr.le hlr hσ'
  rw [ext_eq hx',ext_mass hf hl hlr hr] at hp
  obtain ⟨-,hp2,hp3⟩ := hp
  have hp0 : 0 ≤ ∫ t in l..r, f t := by
    have := (div_nonneg hb.le zero_le_two).trans hp2
    simpa [div_mul_cancel₀ _ hh.ne'] using mul_nonneg this hh.le
  rcases le_total ((n:ℝ)*(∫ t in l..r, f t)) (1/2) with hn3 | hn3
  · refine hbg.trans (poisMean_const hM.le hMb hlr.le fun k => ?_)
    refine (hn2.trans ?_).trans (le_add_of_nonneg_left hb0)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp2 2)
      (sq_nonneg _)).trans (countErr_tiny hn hlr hp0 hn3 k)
  obtain ⟨i2,i4,e2,e4⟩ := countErr_moments hf hn hl hlr hr
  refine le_trans (show g-ε ≤ b-7*b^2/M by unfold b at *; linarith only [hcut])
    (truncate_lower i2 i4 e2 ((e4 hn3).trans ?_) hb0 hb' ?_ hM)
  · nlinarith [sq_nonneg ((∫ x in l..r, f x) / (widthScale n * (r-l)^2))]
  refine (hmn _ (mul_pos hm hh)).trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_right (hbias l r hlx hxr.le hlr hρ')
      (sq_nonneg (widthScale n*(r-l)))).trans_eq ?_
    unfold binBias; field_simp
  · have h1 : f x - η ≤ (∫ t in l..r, f t)/(r-l) :=
      hp3.trans (div_le_div_of_nonneg_right (by nlinarith) hh.le)
    refine (div_le_div_of_nonneg_right h1 (mul_pos hm hh).le).trans_eq ?_
    field_simp

/-- The classical constant is a uniform floor for the Poisson mean of every partition. -/
theorem poisson_floor (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ B : Bins, PartitionOn (fun _ => True) B →
      classicalK * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) - ε ≤
        ∑ e ∈ B, (e.2-e.1) * poisMean f n M e.1 e.2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine floor_of_cells (c := poisMean f) ((riskDensity_integrable hf).const_mul classicalK) ?_
    (fun n _ _ _ hM hlr => poisMean_nonneg f n hM hlr)
    (fun n _ _ _ _ hM hMN _ hlr _ => poisMean_mono f n hM hMN hlr.le) (poisson_local hf) ε hε
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  have := hf.nonneg x (Ico_subset_Icc_self hx)
  unfold classicalK
  positivity

end OracleCount.Information
