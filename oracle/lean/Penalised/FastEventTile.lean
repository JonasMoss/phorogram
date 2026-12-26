module
public import Penalised.FastEventApply
import Mathlib.Tactic

/-! Two-sided probability inequalities for marks of the empirical
one-unit fit. All counts here are events for the original observations.
The error for locally suboptimal cuts is kept separate, because the
sum of these failures over disjoint tiles is controlled pathwise. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventTile
open Real Set Filter Topology MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open EventApply EventMeas ScanPooled ScanBlocks

variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f : ℝ → ℝ}
  {α b U s T M β R η τ d γ tol : ℝ}

theorem shift_one (hL : Tendsto V atTop atTop) :
    Tendsto (fun i => EventApply.shift (V i)) atTop (𝓝 1) := by
  simpa only [EventApply.shift,EventRamp.bound,ScanTile.penalty,abs_neg,neg_sq]
    using ScanMargin.translation hL 16

def constant (κ τ C J : ℝ) := C+J+(κ+10*τ+12)+8*(τ+2)+2

theorem charge_le {κ L C J m : ℝ} (hτ : 0 < τ) (hL : 1 ≤ L) (hm : m ≤ (C+J)/L^6) :
    m + charge κ τ L + 2/L^6 ≤ constant κ τ C J/L^6 := by
  have hp := zero_lt_one.trans_le hL
  have he : 8*(τ+2)/L^7 ≤ 8*(τ+2)/L^6 := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hL (by decide))
  unfold charge constant ScanPooled.cost OuterPool.extra
  rw [add_div _ 2,add_div _ (8*(τ+2)),add_div (C+J)]
  linarith only [hm,he]

/-- The rare level is L + (5/3) log L + x. The lower comparison uses
the larger scan coefficient and the upper one uses the smaller. -/
def Bounds {n : ℕ} {ι : Type} (μ : Measure (Fin n → ℝ)) (fit : (Fin n → ℝ) → Bins)
    (w y h τ L x α δ γ a₁ a₂ D : ℝ) (o : ι → ℝ) : Prop :=
  let cut := h/L^6
  let fail := μ.real (failure fit cut y h (Ioo 0 τ) w δ α (ScanBlocks.threshold L x 0))
  let M := fun I => μ.real (marks fit cut y h I)
  let N := fun I => μ.real (cuts fit cut y h I)
  let bad := D/L^6
  let S := interior L o
  M S ≤ a₂ * rare (x-γ) / EventApply.shift L * (N (Ioo 0 τ) + bad) + fail + bad ∧
    a₁ * rare (x+γ) * EventApply.shift L * (N S - bad) - fail - bad ≤ M (Ioo 0 τ)

theorem uniform (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atTop) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η)
    (ht : 0 < τ) (hd : 0 < d) (htol : 0 < tol) (hγ : tol < γ) :
    ∃ B, 1 ≤ B ∧ ∃ P > (0:ℝ), ∀ K : ℝ, 0 ≤ K → ∃ D > (0:ℝ),
    ∀ {lo up : ℕ → ℝ} {c₁ c₂ a₁ a₂ : ℝ}, 0 < c₁ → 0 < c₂ →
    Tendsto lo atTop (𝓝 c₁) → Tendsto up atTop (𝓝 c₂) →
    0 ≤ a₁ → a₁ < 16*cStar/c₂^2 → 16*cStar/c₁^2 < a₂ →
    ∀ᶠ i in atTop, ∀ {p q y σ ρ : ℝ} {F : ℝ → ℝ}, 0 ≤ p → q ≤ 1 → q-p ≤ K*Y i →
      ShapeSeparation.Steep (ext f) p q s →
      ShapeSpacing.Smooth (ext f) F p q y b T M β →
      ScanActual.Smooth f F y (Y i) τ σ b U M (3*R) β →
      10*η ≤ ρ → ρ ≤ R → (F y)^2/ext f y*ρ^3 = 6 → 10*τ ≤ ρ → d ≤ ρ/2 →
      p ≤ y-32*(B*Y i) → y+Y i*τ+32*(B*Y i) ≤ q →
      p ≤ y-(P+η)*Y i → y+τ*Y i+(P+η)*Y i ≤ q →
      p ≤ y-(3*R)*Y i → y+(3*R)*Y i ≤ q →
      lo i ≤ |F y|/√(ext f y)*(2*ρ-3*η) → |F y|/√(ext f y)*(2*ρ+3*η) ≤ up i →
      ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
      (∀ᵐ X ∂data f (N i),
        NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
        Bounds (data f (N i)) fit (W i) y (Y i) τ (V i) (x i) α (tol*b^α) γ a₁ a₂ D o := by
  obtain ⟨κ,c,J,hκ,_,hJ,err,he,he',B,hB,P,hP,hjoint⟩ :=
    OuterJoint.uniform reg hz (hx.eventually (eventually_ge_atTop 0))
      ha hb hu hs hf hfu hT hM hβ hR hη ht hd
  refine ⟨B,hB,P,hP,fun K hK => ?_⟩
  obtain ⟨δ,_,C,hC,Q,hj⟩ := hjoint K hK
  let a₀ := √(6/R^3)
  let hi := √(6/(2*d)^3)
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  obtain ⟨J',H,K',_,_,_,_,hrd⟩ := EventBounds.prepare reg he (Eventually.of_forall he')
    ha hb hu hC hK hM hβ hd ha₀ τ T R hi
  refine ⟨constant κ τ C J,by unfold constant; positivity,?_⟩
  intro lo up c₁ c₂ a₁ a₂ hc₁ hc₂ hlo hup h₁ h₁' h₂
  filter_upwards [hj,hrd,EventBounds.allowance_small reg.level he hγ hi K' d,reg.pos_w,
    EventApply.upper reg.level hx hz hc₁ hlo h₂ H γ,
    EventApply.lower reg.level hx hz hc₂ hup h₁ h₁' H γ]
    with i hj' rd hsmall hw hUpper hLower p q y σ ρ F hp hq hk hst sm st
      hη' hρ heq ht' hd' hl₁ hr₁ hl₂ hr₂ hl₃ hr₃ hl hr fit obs hfit ι hι o pack
  obtain ⟨s₀,E,hE,hprob,joined⟩ := hj' hp hq hk hst sm st hη' hρ heq ht' hd'
    hl₁ hr₁ hl₂ hr₂
  obtain ⟨hlow,hhigh⟩ := EventBounds.slope_bounds (hb.trans_le sm.pos) hd hd' hρ heq
  have cv := EventJoint.cover joined rd hfit sm st.orient hk hl₃ hr₃ hρ hd' hlow hhigh htol.le hl hr
  have hrdy := rd.quartic
  have habs := (le_add_of_nonneg_right rd.positive.le).trans hrdy.absorb
  have hu' := hUpper cv hw hd hrdy.margin habs hsmall obs hE pack
  have hl' := hLower cv hw hrdy.margin hrdy.room.le hsmall.le obs hE pack
  have hbad := charge_le (κ := κ) ht hrdy.level.le hprob
  have hpos : 0 ≤ 2/(V i)^6 := by positivity
  have hbad' := (le_add_of_nonneg_right hpos).trans hbad
  have hpos' : 0 < a₂ := lt_trans (by unfold cStar; positivity) h₂
  have hnon : 0 ≤ a₂ * rare (x i-γ) / EventApply.shift (V i) := by
    unfold rare EventApply.shift ScanTile.penalty
    positivity
  have hnon' : 0 ≤ a₁ * rare (x i+γ) * EventApply.shift (V i) := by
    unfold rare EventApply.shift ScanTile.penalty
    positivity
  dsimp only [Bounds] at hu' hl' ⊢
  constructor
  · linarith only [hu',hbad,mul_le_mul_of_nonneg_left hbad' hnon]
  · linarith only [hl',hbad',mul_le_mul_of_nonneg_left hbad hnon']

end OracleCount.Penalised.Extreme.Fast.EventTile
