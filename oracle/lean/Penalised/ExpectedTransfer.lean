module
public import Penalised.ProfileLimit
public import Penalised.EmpInf
public import Penalised.EmpiricalCell
public import Penalised.Estimator
import Mathlib.Tactic

/-! Transfer via expected tilted optima. No random choice of a minimiser
at a nonzero tilt enters this argument. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

def empMean (f : ℝ → ℝ) (w p q : ℝ) (n : ℕ) :=
  w * ∫ X, empiricalBase f X + empValue f w p q X ∂iidLaw (densLaw f) n

def mise (f : ℝ → ℝ) {n : ℕ} (fit : (Fin n → ℝ) → Bins) :=
  ∫ X, histLoss f X (fit X) ∂iidLaw (densLaw f) n

variable {f : ℝ → ℝ} {p c : ℝ}

/-- All valid partitions, with the empirical centring calculated binwise. -/
theorem empMean_cells (hf : H1Density f) (n : ℕ) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (p q : ℝ) :
    empMean f w p q n = w * ∫ X, sInf ((fun B : Bins =>
      ∑ e ∈ B, empiricalCell f X p q e.1 e.2) '' {B | Valid w B}) ∂iidLaw (densLaw f) n := by
  unfold empMean
  congr 1
  apply integral_congr_ae
  filter_upwards [empirical_support hf n] with X hx
  have hu : Valid w {(0,1)} := ⟨(unit_partition (G := 1) (by decide)).free,by simpa using hw'⟩
  let S := (fun B : Bins => ∑ e ∈ B, empiricalCell f X p q e.1 e.2) '' {B | Valid w B}
  have hl : ∀ z ∈ S, empiricalBase f X + empValue f w p q X ≤ z := by
    rintro _ ⟨B,hB,rfl⟩
    dsimp only
    rw [empirical_sum hf hx hB.1]
    linarith [empValue_le (p := p) (X := X) hf hw hB q]
  apply le_antisymm (le_csInf (image_nonempty.mpr ⟨_,hu⟩) hl)
  rw [← sub_le_iff_le_add',empValue]
  apply le_csInf (image_nonempty.mpr ⟨_,hu⟩)
  rintro _ ⟨B,hB,rfl⟩
  have h := csInf_le (s := S) ⟨_,hl⟩ (mem_image_of_mem _ hB)
  rw [empirical_sum hf hx hB.1] at h
  change sInf S - _ ≤ _
  linarith

theorem empMean_secant (hf : H1Density f) {n : ℕ} {w δ : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (fit : (Fin n → ℝ) → Bins)
    (hi : Integrable (fun X => histLoss f X (fit X)) (iidLaw (densLaw f) n))
    (hfit : ∀ᵐ X ∂iidLaw (densLaw f) n, NearMax w δ (lsScore X p) (fit X)) (q : ℝ) :
    empMean f w p q n ≤ empMean f w p 0 n + w*δ + q * (w * (n * mise f fit)) := by
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  have ij (t : ℝ) : Integrable (fun X => empiricalBase f X + empValue f w p t X)
      (iidLaw (densLaw f) n) := (empiricalBase_int hf n).add (empValue_int hf n hw hw' p t)
  have ik : Integrable (fun X => empiricalBase f X + empValue f w p 0 X + δ)
      (iidLaw (densLaw f) n) := (ij 0).add (integrable_const _)
  have h := integral_mono_ae (ij q) (ik.add ((hi.const_mul (n:ℝ)).const_mul q)) (by
    filter_upwards [hfit] with X hx
    simp only [Pi.add_apply]
    linarith [empValue_secant hf hw hx q])
  simp only [Pi.add_apply] at h
  rw [integral_add ik ((hi.const_mul (n:ℝ)).const_mul q), integral_add (ij 0) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at h
  unfold empMean mise
  linarith only [mul_le_mul_of_nonneg_left h hw.le]

theorem eventual_secant {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {a : ℝ} {L d : ℕ → ℝ}
    (hF : ∀ q : ℝ, |q| ≤ 1/2 → Tendsto (fun n => F n q) atTop (𝓝 (G q)))
    (hG : HasDerivAt G a 0) (hd : Tendsto d atTop (𝓝 0))
    (hL : ∀ᶠ n in atTop, ∀ q : ℝ, F n q ≤ F n 0 + d n + q * L n) :
    Tendsto L atTop (𝓝 a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hL
  apply (tendsto_add_atTop_iff_nat N).mp
  exact Local.secant_limit (F := fun n => F (n+N))
    (fun q h => (hF q h).comp (tendsto_add_atTop_nat N)) hG
    (hd.comp (tendsto_add_atTop_nat N)) (fun n q _ => hN _ (by omega) q)

/-- Remaining comparison of expected optimal values, with the block
length held fixed when taking the sample limit. -/
def BlockApprox (f : ℝ → ℝ) (w : ℕ → ℝ) (c p : ℝ) : Prop :=
  ∀ q : ℝ, |q| ≤ 1/2 → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |empMean f (w n) p q n - finiteProfile f c p q J| ≤ ε

variable {w δ : ℕ → ℝ}

theorem BlockApprox.tendsto (ha : BlockApprox f w c p) (hf : H1Density f) (hp : 0 ≤ p)
    (q : ℝ) (hq : |q| ≤ 1/2) :
    Tendsto (fun n => empMean f (w n) p q n) atTop (𝓝 (profile f c p q)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h := Metric.tendsto_nhds.mp (finiteProfile_limit hf c hp hq) (ε/2) (by positivity)
  obtain ⟨J,hJ,hJ'⟩ := ((ha q hq (ε/2) (by positivity)).and_eventually h).exists
  filter_upwards [hJ] with n hn
  rw [← Real.dist_eq] at hn
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hn hJ').trans_eq (by ring))

theorem width_convert {R : ℕ → ℝ} {a : ℝ} (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c))
    (h : Tendsto (fun n : ℕ => w n * (n * R n)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * R n) atTop (𝓝 (a/c)) := by
  apply (h.div hw hc.ne').congr'
  filter_upwards [width_window hc zero_lt_one hw] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by linarith [hn.1])
  have h₁ : (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) = n := by
    rw [← Real.rpow_add hn']; norm_num
  simp only [Pi.div_apply]
  rw [div_eq_iff (by have := hn.2.1; positivity : (n:ℝ)^(1/3:ℝ) * w n ≠ 0)]
  linear_combination -w n * R n * h₁

/-- Conditional exact expected-risk limit for every measurable approximate
least-squares fit. The only localisation input is a comparison of values. -/
theorem mise_of_block_approx (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c))
    (hd : Tendsto (fun n => w n * δ n) atTop (𝓝 0))
    (ha : BlockApprox f w c p)
    (fit : ∀ n : ℕ, (Fin n → ℝ) → Bins)
    (hfit : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧
      AEStronglyMeasurable (fun X => histLoss f X (fit n X)) (iidLaw (densLaw f) n) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, NearMax (w n) (δ n) (lsScore X p) (fit n X))) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * mise f (fit n)) atTop (𝓝 (miseConstant f c p)) := by
  apply width_convert hc hw
  apply eventual_secant (F := fun n q => empMean f (w n) p q n)
    (ha.tendsto hf hp) (profile_deriv hf c hp) hd
  obtain ⟨_,_,ε,he,hi⟩ := h1_mise_bound hf
  filter_upwards [width_window hc (lt_min he zero_lt_one) hw,hfit] with n h hn
  obtain ⟨hn₂,h₁,h₂,h₃,_⟩ := h
  obtain ⟨_,hm,hnear⟩ := hn
  exact empMean_secant hf h₁ (le_min_iff.mp h₂).2 _ (hi n hn₂ _ _ _ h₁
    (le_min_iff.mp h₂).1 h₃ hp _ hm hnear).1 hnear

end OracleCount.Penalised
