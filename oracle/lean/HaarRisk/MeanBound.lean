module
public import HaarRisk.NodalTransfer
import Mathlib.Tactic

/-! Uniform bound on expected Gaussian risk using a deterministic tree. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ℝ → ℝ → Finset ℝ} {η m a b l r : ℝ} {f g : ℝ → ℝ}
    {X : ℝ → Ω → ℝ} {A : ℝ → ℝ} {T : Tree}

theorem fixed_mean (hf : SobolevSignal f g) (hx : GaussianClock μ X A)
    (hv : T.Valid η l r) (ha : 0 < a)
    (hw : ∀ e ∈ T.bins l r, a ≤ e.2-e.1 ∧ e.2-e.1 ≤ b) :
    Integrable (fun ω => T.fold (fun _ _ _ => 0) (treeCost f (fun x => X x ω) m) l r) μ ∧
    (∫ ω, T.fold (fun _ _ _ => 0) (treeCost f (fun x => X x ω) m) l r ∂μ) ≤
      treeEnergy g m b l r + (A r-A l)/a := by
  induction T generalizing l r with
  | leaf =>
    obtain ⟨hl,hr⟩ : a ≤ r-l ∧ r-l ≤ b := hw (l,r) (by simp [Tree.bins])
    have hi := (hx.integrable_sq l r).div_const (r-l)
    simp only [Tree.fold,treeCost]
    refine ⟨(integrable_const _).add hi,?_⟩
    rw [integral_add (integrable_const _) hi,integral_const,integral_div,hx.second hv.lt.le,
      probReal_univ,one_smul]
    apply add_le_add
    · unfold treeEnergy
      rw [mul_assoc]
      have he : 0 ≤ ∫ x in l..r, g x ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall hv.lt.le fun _ => sq_nonneg _
      exact mul_le_mul_of_nonneg_left ((hf.bias_le_energy hv.lt.le).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hv.lt.le) hr 2) he))
        (sq_nonneg _)
    · exact div_le_div_of_nonneg_left (by
        rw [← hx.second hv.lt.le]
        exact integral_nonneg fun _ => sq_nonneg _) ha hl
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.bins] at hw
    obtain ⟨il,hl⟩ := ih hv.2.2.2.2.1 (fun e he => hw e (Finset.mem_union_left _ he))
    obtain ⟨ir,hr⟩ := jh hv.2.2.2.2.2 (fun e he => hw e (Finset.mem_union_right _ he))
    simp only [Tree.fold,zero_add]
    refine ⟨il.add ir,?_⟩
    rw [integral_add il ir,← treeEnergy_add hf l t r]
    exact (add_le_add hl hr).trans_eq (by ring)

theorem mean_bound (h : BandData D η (1/m) (1/m)) (hf : SobolevSignal f g)
    (hx : GaussianClock μ X A) (ha : A 1-A 0 ≤ 1/m) (hm : 0 < m) :
    meanValue μ D f X m ≤ slopeEnergy g + 1/η := by
  have hv : Tree.leaf.Valid η 0 1 := zero_lt_one
  have hw : ∀ e ∈ Tree.leaf.bins 0 1, η*(1/m) ≤ e.2-e.1 := by
    simpa [Tree.bins] using h.root
  obtain ⟨T,_,ht,hd,hb,_⟩ := refine_band h.pos h.small le_rfl h.split
    le_rfl le_rfl hv (by trivial) hw
  obtain ⟨hi,he⟩ := fixed_mean (m := m) hf hx ht (mul_pos h.pos h.small) hb
  have hη := h.pos
  refine (integral_mono (oracle_integrable D f m hx.measurable (hx.integrable_sq 0 1))
    hi (fun ω => oracle_le f (fun x => X x ω) m ht hd)).trans (he.trans ?_)
  apply add_le_add
  · unfold treeEnergy slopeEnergy
    exact le_of_eq (by field_simp)
  · exact (div_le_div_of_nonneg_right ha (mul_pos hη h.small).le).trans_eq (by field_simp)

private theorem unroot {x y K ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : x ≤ K)
    (_he : 0 < ε) (h : |√x - √y| ≤ min 1 (ε/(2*√K+1))) : |x-y| ≤ ε := by
  have hs : √x + √y ≤ 2*√K+1 := by
    linarith [(abs_le.mp (h.trans (min_le_left _ _))).1,Real.sqrt_le_sqrt hk]
  rw [show x-y = (√x - √y)*(√x + √y) by
    nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy], abs_mul,
    abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
    ((le_div_iff₀ (by positivity : 0 < 2*√K+1)).mp (h.trans (min_le_right _ _)))

/-- Direct mean-risk approximation for all scales m ≥ 1, including
densities that vanish on intervals. -/
theorem nodal_mean_menu (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : H1Density f) {D : ℝ → ℝ → Finset ℝ} {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1)
    (hb : ∀ d b, 0 < d → η*d ≤ 1 → d ≤ b → BandData D η d b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ m : ℝ, 1 ≤ m →
      ∀ (X Y : ℝ → Ω → ℝ) (A C H : ℝ → ℝ),
      GaussianClock μ X A → GaussianClock μ Y C →
      GaussianClock μ (fun t ω => X t ω - Y t ω) H →
      A 1 - A 0 ≤ 1/m →
      H 1 - H 0 ≤ (∫ x in (0:ℝ)..1, (√(ext f x)-nodalNoise J f x)^2)/m →
      |meanValue μ D (ext f) X m -
        meanValue μ D (nodal J f) Y m| ≤ ε := by
  let K := slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) + 1/η
  have hd : 0 < min 1 (ε/(2*√K+1)) := by positivity
  filter_upwards [nodal_transfer_menu μ hf hη hη' hb hd] with J hj
  intro m hm X Y A C H hx hy hxy ha hh
  have hm' := zero_lt_one.trans_le hm
  have h := hb (1/m) (1/m) (by positivity) (by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hm',one_mul]
    exact hη'.trans hm) le_rfl
  exact unroot (integral_nonneg fun _ => oracle_nonneg _ _ _ _)
    (integral_nonneg fun _ => oracle_nonneg _ _ _ _)
    (mean_bound h hf.dens.toSignal hx ha hm') he (hj m hm X Y A C H hx hy hxy ha hh).2

/-- Specialization to exact split fractions. -/
theorem nodal_mean_transfer (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : H1Density f) (S : Finset ℝ) (hne : S.Nonempty)
    (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ m : ℝ, 1 ≤ m →
      ∀ (X Y : ℝ → Ω → ℝ) (A C H : ℝ → ℝ),
      GaussianClock μ X A → GaussianClock μ Y C →
      GaussianClock μ (fun t ω => X t ω - Y t ω) H →
      A 1 - A 0 ≤ 1/m →
      H 1 - H 0 ≤ (∫ x in (0:ℝ)..1, (√(ext f x)-nodalNoise J f x)^2)/m →
      |meanValue μ (fractionCuts S) (ext f) X m -
        meanValue μ (fractionCuts S) (nodal J f) Y m| ≤ ε := by
  obtain ⟨η,hη,hb⟩ := fraction_band S hne hs
  have hη' : η ≤ 1 := by
    have h := hb (1/η) (1/η) (by positivity) (by field_simp; exact le_rfl) le_rfl
    obtain ⟨t,_,_,ht,h₁,_⟩ := h.split 0 1 le_rfl zero_lt_one le_rfl
    linarith
  exact nodal_mean_menu μ hf hη hη' hb he

end OracleCount.HaarRisk
