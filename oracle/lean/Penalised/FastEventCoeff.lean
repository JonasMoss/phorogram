module
public import Penalised.FastEventTile
import Mathlib.Tactic

/-! Uniform scan coefficients near a regular spacing. The two choices
of coefficient use the opposite endpoints of the admissible span of
the actual anchors. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventCoeff
open Real Set Filter Topology ScanBlocks

variable {ρ r a η : ℝ}

def kappa (r : ℝ) := r/(3*√(2*π))

theorem kappa_eq (r : ℝ) : kappa r = (2*r/3)*cStar := by
  unfold kappa cStar
  ring

theorem star_pos : 0 < cStar := by unfold cStar; positivity

private theorem ratio {x : ℝ} (hρ : 0 < ρ) (he : a^2*ρ^3 = 6) (hx : 0 < x) :
    16*cStar/(a*x)^2 = 8*ρ^3/(3*x^2)*cStar := by
  rw [mul_pow,(eq_div_iff (pow_pos hρ 3).ne').mpr he]
  field_simp
  ring

theorem upper (hη : 0 < η) (hρ : 10*η ≤ ρ) (he : a^2*ρ^3 = 6) :
    16*cStar/(a*(2*ρ-3*η))^2 ≤ kappa ρ + 4*cStar*η := by
  have hp : 0 < ρ := by linarith
  have hm : 0 < 2*ρ-3*η := by linarith
  rw [ratio hp he hm,kappa_eq]
  have hu : 8*ρ^3/(3*(2*ρ-3*η)^2) ≤ (2*ρ+12*η)/3 := by
    rw [div_le_iff₀ (by positivity)]
    have hs : 0 ≤ 4*ρ^2-21*η*ρ+18*η^2 := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ 4*ρ-21*η) hp.le,sq_nonneg η]
    linarith only [mul_nonneg hη.le hs]
  exact (mul_le_mul_of_nonneg_right hu star_pos.le).trans_eq (by ring)

theorem lower (hη : 0 < η) (hρ : 10*η ≤ ρ) (he : a^2*ρ^3 = 6) :
    kappa ρ - 4*cStar*η ≤ 16*cStar/(a*(2*ρ+3*η))^2 := by
  have hp : 0 < ρ := by linarith
  rw [ratio hp he (by positivity : 0 < 2*ρ+3*η),kappa_eq]
  have hu : (2*ρ-12*η)/3 ≤ 8*ρ^3/(3*(2*ρ+3*η)^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ η*(4*ρ^2+21*η*ρ+18*η^2) by positivity]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hu star_pos.le)

/-- The price comparisons are strict at fixed coefficients even when
the central spacing equals the smallest allowed spacing. -/
theorem neighborhood (hη : 0 < η) (hr : 10*η ≤ r) :
    ∃ lo up a₁ a₂ : ℝ, 0 < lo ∧ 0 < up ∧ 0 ≤ a₁ ∧ a₁ < 16*cStar/up^2 ∧
      16*cStar/lo^2 < a₂ ∧ ∀ᶠ ρ in 𝓝 r, ∀ a > (0:ℝ), a^2*ρ^3 = 6 →
        lo ≤ a*(2*ρ-3*η) ∧ a*(2*ρ+3*η) ≤ up ∧
        kappa ρ - 6*cStar*η ≤ a₁ ∧ a₂ ≤ kappa ρ + 6*cStar*η := by
  have hp : 0 < r := by linarith
  let f := fun ρ : ℝ => √(6/ρ^3)*(2*ρ-3*η)
  let g := fun ρ : ℝ => √(6/ρ^3)*(2*ρ+3*η)
  have hf : 0 < f r := mul_pos (by positivity) (by linarith)
  have hg : 0 < g r := by unfold g; positivity
  have he : (√(6/r^3))^2*r^3 = 6 := by
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (pow_pos hp 3).ne']
  let a₁ := kappa r - 5*cStar*η
  let a₂ := kappa r + 5*cStar*η
  have hc := star_pos
  have hs := mul_pos hc hη
  have h₁ : 0 < a₁ := by
    unfold a₁
    rw [kappa_eq]
    linarith only [mul_le_mul_of_nonneg_left hr hc.le,hs]
  have h₂ : 0 < a₂ := by unfold a₂; rw [kappa_eq]; positivity
  have h₃ : a₁ < 16*cStar/(g r)^2 :=
    lt_of_lt_of_le (by unfold a₁; linarith only [hs]) (lower hη hr he)
  have h₄ : 16*cStar/(f r)^2 < a₂ :=
    lt_of_le_of_lt (upper hη hr he) (by unfold a₂; linarith only [hs])
  have hlo : √(16*cStar/a₂) < f r := by
    rw [sqrt_lt' hf,div_lt_iff₀ h₂,mul_comm _ a₂]
    exact (div_lt_iff₀ (pow_pos hf _)).mp h₄
  have hup : g r < √(16*cStar/a₁) := by
    rw [lt_sqrt hg.le,lt_div_iff₀ h₁,mul_comm]
    exact (lt_div_iff₀ (pow_pos hg _)).mp h₃
  obtain ⟨lo,h₅,h₆⟩ := exists_between hlo
  obtain ⟨up,h₇,h₈⟩ := exists_between hup
  have hl := (sqrt_nonneg _).trans_lt h₅
  have hu := hg.trans h₇
  refine ⟨lo,up,a₁,a₂,hl,hu,h₁.le,?_,?_,?_⟩
  · rw [lt_div_iff₀ (pow_pos hu _),mul_comm]
    exact (lt_div_iff₀ h₁).mp ((lt_sqrt hu.le).mp h₈)
  · rw [div_lt_iff₀ (pow_pos hl _),mul_comm a₂]
    exact (div_lt_iff₀ h₂).mp ((sqrt_lt' hl).mp h₅)
  have hf' : ContinuousAt f r := by unfold f; fun_prop (disch := positivity)
  have hg' : ContinuousAt g r := by unfold g; fun_prop (disch := positivity)
  have hk : ContinuousAt kappa r := by unfold kappa; fun_prop
  have hkl : a₂-6*cStar*η < kappa r := by unfold a₂; linarith only [hs]
  have hku : kappa r < a₁+6*cStar*η := by unfold a₁; linarith only [hs]
  filter_upwards [lt_mem_nhds hp,hf'.eventually (lt_mem_nhds h₆),
    hg'.eventually (gt_mem_nhds h₇),hk.eventually (lt_mem_nhds hkl),
    hk.eventually (gt_mem_nhds hku)] with ρ hρ hf₀ hg₀ hk₀ hk₁ a ha heq
  have he' : √(6/ρ^3) = a := by
    rw [← (eq_div_iff (pow_pos hρ 3).ne').mpr heq,sqrt_sq ha.le]
  unfold f at hf₀
  unfold g at hg₀
  rw [he'] at hf₀ hg₀
  exact ⟨hf₀.le,hg₀.le,by linarith only [hk₁],by linarith only [hk₀]⟩

/-- Finitely many fixed coefficient quadruples suffice on an entire
compact set of spacings. Selection of the quadruple only uses ρ. -/
theorem finite_cover {K : Set ℝ} (hη : 0 < η) (hK : IsCompact K)
    (hmin : ∀ r ∈ K, 10*η ≤ r) :
    ∃ (s : Finset ℝ) (lo up a₁ a₂ : ℝ → ℝ),
      (∀ r ∈ s, 0 < lo r ∧ 0 < up r ∧ 0 ≤ a₁ r ∧ a₁ r < 16*cStar/(up r)^2 ∧
        16*cStar/(lo r)^2 < a₂ r) ∧
      ∀ ρ ∈ K, ∃ r ∈ s, ∀ a > (0:ℝ), a^2*ρ^3 = 6 →
        lo r ≤ a*(2*ρ-3*η) ∧ a*(2*ρ+3*η) ≤ up r ∧
        kappa ρ-6*cStar*η ≤ a₁ r ∧ a₂ r ≤ kappa ρ+6*cStar*η := by
  choose! lo up a₁ a₂ hl hu h₁ h₂ h₃ he using
    fun r hr => neighborhood hη (hmin r hr)
  let U := fun r => {ρ : ℝ | ∀ a > (0:ℝ), a^2*ρ^3 = 6 →
    lo r ≤ a*(2*ρ-3*η) ∧ a*(2*ρ+3*η) ≤ up r ∧
    kappa ρ-6*cStar*η ≤ a₁ r ∧ a₂ r ≤ kappa ρ+6*cStar*η}
  obtain ⟨s,hs,hcov⟩ := hK.elim_nhds_subcover U he
  refine ⟨s,lo,up,a₁,a₂,fun r hr => ?_,fun ρ hρ => ?_⟩
  · have h := hs r hr
    exact ⟨hl r h,hu r h,h₁ r h,h₂ r h,h₃ r h⟩
  obtain ⟨r,hr,hm⟩ := mem_iUnion₂.mp (hcov hρ)
  exact ⟨r,hr,hm⟩

end OracleCount.Penalised.Extreme.Fast.EventCoeff
