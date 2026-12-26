module
public import Penalised.FastEventCoeff
import Mathlib.Tactic

/-! Uniformity over the local spacing. The sharp probability constant
varies with this spacing even though the spatial density of cuts will
ultimately cancel that dependence. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventSharp
open Real Set Filter Topology MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open EventApply EventMeas ScanPooled ScanBlocks EventTile

theorem bracket {n : ℕ} {ι : Type} {μ : Measure (Fin n → ℝ)}
    {fit : (Fin n → ℝ) → Bins} {w y h τ L x α δ γ a₁ a₂ D u v : ℝ} {o : ι → ℝ}
    (he : Bounds μ fit w y h τ L x α δ γ a₁ a₂ D o) (hD : 0 ≤ D)
    (hu : 0 ≤ u) (hu' : u ≤ a₁) (hv : a₂ ≤ v) :
    Bounds μ fit w y h τ L x α δ γ u v D o := by
  have hq : 0 ≤ EventApply.shift L := (exp_pos _).le
  have ht : 0 ≤ D/L^6 := by positivity
  dsimp only [Bounds] at he ⊢
  constructor
  · refine he.1.trans ?_
    have : 0 ≤ rare (x-γ) := (exp_pos _).le
    gcongr
  let R := μ.real (cuts fit (h/L^6) y h (interior L o)) - D/L^6
  rcases le_total 0 R with hp|hp
  · refine le_trans ?_ he.2
    have : 0 ≤ rare (x+γ) := (exp_pos _).le
    gcongr
  have hnon := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hu (show 0 ≤ rare (x+γ) from (exp_pos _).le)) hq) hp
  exact ((sub_le_self _ ht).trans ((sub_le_self _ measureReal_nonneg).trans hnon)).trans
    measureReal_nonneg

open EventCoeff
variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f : ℝ → ℝ}
  {α b U s T M β R η τ d γ tol : ℝ}

theorem uniform (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atTop) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η)
    (ht : 0 < τ) (hd : 0 < d) (htol : 0 < tol) (hγ : tol < γ) :
    ∃ B, 1 ≤ B ∧ ∃ P > (0:ℝ), ∀ K : ℝ, 0 ≤ K → ∃ D > (0:ℝ),
    ∀ᶠ i in atTop, ∀ {p q y σ ρ : ℝ} {F : ℝ → ℝ}, 0 ≤ p → q ≤ 1 → q-p ≤ K*Y i →
      ShapeSeparation.Steep (ext f) p q s →
      ShapeSpacing.Smooth (ext f) F p q y b T M β →
      ScanActual.Smooth f F y (Y i) τ σ b U M (3*R) β →
      10*η ≤ ρ → ρ ≤ R → (F y)^2/ext f y*ρ^3 = 6 → 10*τ ≤ ρ → d ≤ ρ/2 →
      p ≤ y-32*(B*Y i) → y+Y i*τ+32*(B*Y i) ≤ q →
      p ≤ y-(P+η)*Y i → y+τ*Y i+(P+η)*Y i ≤ q →
      p ≤ y-(3*R)*Y i → y+(3*R)*Y i ≤ q →
      ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
      (∀ᵐ X ∂data f (N i),
        NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
      ∀ {ι : Type} [Fintype ι] {o : ι → ℝ}, Packing τ (V i) o →
        Bounds (data f (N i)) fit (W i) y (Y i) τ (V i) (x i) α (tol*b^α) γ (kappa ρ - 6*cStar*η) (kappa ρ + 6*cStar*η) D o := by
  obtain ⟨B,hB,P,hP,htile⟩ :=
    EventTile.uniform reg hx hz ha hb hu hs hf hfu hT hM hβ hR hη ht hd htol hγ
  refine ⟨B,hB,P,hP,fun K hK => ?_⟩
  obtain ⟨D,hD,hd'⟩ := htile K hK
  refine ⟨D,hD,?_⟩
  obtain ⟨S,lo,up,a₁,a₂,hpos,hcover⟩ :=
    finite_cover hη (isCompact_Icc (a := 10*η) (b := R)) (fun _ hr => hr.1)
  have hgr := (eventually_all_finset S).mpr (fun r hr =>
    hd' (hpos r hr).1 (hpos r hr).2.1 tendsto_const_nhds tendsto_const_nhds
      (hpos r hr).2.2.1 (hpos r hr).2.2.2.1 (hpos r hr).2.2.2.2)
  filter_upwards [hgr] with i hi p q y σ ρ F hp hq hk hst sm st hη' hρ heq ht' hdd
    hl₁ hr₁ hl₂ hr₂ hl₃ hr₃ fit obs hfit ι hι o pack
  obtain ⟨r,hr,hc⟩ := hcover ρ ⟨hη',hρ⟩
  have hv := hb.trans_le sm.pos
  have hsp : (|F y|/√(ext f y))^2*ρ^3 = 6 := by
    rw [div_pow,sq_abs,sq_sqrt hv.le,heq]
  have hsl : 0 < |F y|/√(ext f y) := by
    refine lt_of_le_of_ne (by positivity) ?_
    intro he
    rw [← he] at hsp
    norm_num at hsp
  obtain ⟨hl,hu,h₁,h₂⟩ := hc _ hsl hsp
  have hmin : 0 ≤ kappa ρ - 6*cStar*η := by
    rw [kappa_eq]
    linarith only [mul_le_mul_of_nonneg_left hη' star_pos.le,mul_pos star_pos hη]
  exact bracket (hi r hr hp hq hk hst sm st hη' hρ heq ht' hdd hl₁ hr₁ hl₂ hr₂ hl₃ hr₃
    hl hu fit obs hfit pack) hD.le hmin h₁ h₂

end OracleCount.Penalised.Extreme.Fast.EventSharp
