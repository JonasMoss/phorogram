module
public import Penalised.FastSlopeSumScanCover
public import Penalised.FastSlopeSumScanPoolKeep
public import Penalised.FastSlopeSumScanWitnessLevel
public import Penalised.FastSlopeSumScanWitnessAnchor
public import Penalised.FastRawSmooth
import Mathlib.Tactic

/-! Uniform marked and empty scan bounds on buffered windows. See oracle/notes/rare-exterior.md, Tilted fits on an interior window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanWindow
open Real Set Filter Topology MeasureTheory ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumFit
  SlopeSumRunKeep SlopeSumTrial SlopeSumMarked SlopeSumOffer SlopeSumCapMean SlopeSumSelector
  GeneralPilot HaarRisk ScanSlice ScanPhysical ScanHungarian ScanTransfer ScanPooled ScanWinShift
  SlopeSumOuterJoint SlopeSumScanPool PressureIntegral
  SlopeSumScanCover EventCoeff ScanBlocks
open scoped Classical

variable {n k : ℕ} {f F : ℝ → ℝ} {D S : Bins}
  {l U α γ K v T c δ R M J η ε H b r τ σ κ c₀ y x p h w L q z β m : ℝ}
  {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}
  {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)} {E G : Set (Fin n → ℝ)}
  {fit : (Fin n → ℝ) → Bins} {a₀ hi C B d θ a e tol u Δ ε' x' : ℝ}
  {s : ScanPooled.Setup f F y h τ σ κ c₀ L n}

variable {D₀ : ℝ × ℝ} {s₀ U₀ T₀ M₀ t₀ B₀ C₀ ζ ρ : ℝ}

def Window (f : ℝ → ℝ) (E : Set (Fin n → ℝ))
    (α γ w h L K p x y l c δ R τ z η ζ e tol C : ℝ) : Prop :=
  ∀ θ, |θ| ≤ 1 → ∀ q ∈ Icc 0 (c*log L), ∀ Δ ≤ (1:ℝ),
  ∀ fit, Pick (ScanPooled.data f n) f α γ w h L K p θ q x Δ fit →
  Slack f E α γ h L K x δ R Δ (ext f y) tol →
  ∀ u ∈ Icc z (z+c/l^α*log L), |z+q/(ext f y)^α-u| ≤ e/2 →
    let ρ := PressureIntegral.radius f y
    SlopeSumScanPoolSharp.Bounds ((ScanPooled.data f n).restrict E) fit y h τ L u ζ
      (kappa ρ - 6*cStar*η) (kappa ρ + 6*cStar*η) C (EventGrid.origin τ L)

structure Range (f : ℝ → ℝ) (S : Bins) (d M a₀ hi : ℝ) : Prop where
  small : 0 < d
  large : 0 < M
  lower : 0 < a₀
  bounds : ∀ D₀ ∈ S, ∀ y ∈ Ioo D₀.1 D₀.2,
    PressureIntegral.radius f y ∈ Icc (2*d) M ∧
    |deriv f y|/√(ext f y) ∈ Icc a₀ hi ∧
    (|deriv f y|/√(ext f y))^2 * (PressureIntegral.radius f y)^3 = 6

theorem limits (hf : H1Density f) (P : Conditions f D S l U) (hs : S.Nonempty) :
    ∃ d M a₀ hi, Range f S d M a₀ hi := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hl := P.pos
  have hu := hl.trans_le hm.ordered
  choose! F s T M β h₁ h₂ h₃ h₄ Q using P.slope
  obtain ⟨d₀,hd₀,hmin⟩ := S.exists_min_image s hs
  obtain ⟨d₁,hd₁,hmax⟩ := S.exists_max_image T hs
  have h₀ := h₁ d₀ hd₀
  have hT := add_pos_of_nonneg_of_pos (h₂ d₁ hd₁) zero_lt_one
  have hr := SlopeBlockSlope.radius_pos hl (abs_pos.mpr hT.ne')
  refine ⟨SlopeBlockSlope.lower l (T d₁+1)/2,SlopeBlockSlope.upper U (s d₀),
    s d₀/√U,(T d₁+1)/√l,half_pos hr,
    SlopeBlockSlope.radius_pos hu (abs_pos.mpr h₀.ne'),by positivity,?_⟩
  intro D₀ hd y hy
  have hq := Q D₀ hd
  have hy' := Ioo_subset_Icc_self hy
  have hv := hq.lower y hy'
  have hv' := hq.upper y hy'
  have hs₁ := (hmin _ hd).trans (hq.steep _ hy')
  have hs₂ := (hq.slope _ hy').trans ((hmax _ hd).trans (le_add_of_nonneg_right zero_le_one))
  have hpos := hl.trans_le hv
  have hne := abs_pos.mp (h₀.trans_le hs₁)
  have hb := SlopeBlockSlope.bounds hl ⟨hv,hv'⟩ h₀ ⟨hs₁,hs₂⟩
  unfold PressureIntegral.radius
  rw [(hq.deriv _ hy).deriv]
  refine ⟨⟨by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact hb.1,hb.2⟩,
    ⟨?_,?_⟩,?_⟩
  · exact (div_le_div_of_nonneg_right hs₁ (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos_of_pos hpos) (sqrt_le_sqrt hv'))
  · exact (div_le_div_of_nonneg_right hs₂ (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hT.le (sqrt_pos_of_pos hl) (sqrt_le_sqrt hv))
  have hc : ((6*ext f y/(F D₀ y)^2)^((1:ℝ)/3))^3 = 6*ext f y/(F D₀ y)^2 :=
    PressureBase.cube (by positivity)
  rw [div_pow,sq_abs,sq_sqrt hpos.le,hc]
  field_simp


def buffer (R M : ℝ) := 3*R+3*M

def Available (f : ℝ → ℝ) (S : Bins) (α γ l U : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ)
    (K c δ R d M : ℝ) (I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)) : Prop :=
  ∀ τ ∈ Ioc (0:ℝ) 1, 10*τ ≤ 2*d → ∀ η > (0:ℝ), 10*η ≤ 2*d →
    ∀ e > (0:ℝ), ∀ tol ζ, tol+3*e < ζ → ∃ C > (0:ℝ), ∀ᶠ i in atTop,
      ∀ x, Interior S (W i) (V i) x →
      ∀ y, x+buffer R M*W i ≤ y → y+W i*τ+buffer R M*W i ≤ x+tileWidth (W i) (V i) →
        Window f (I i x) α γ (A i) (W i) (V i) K (Z i) x y l (c*U^α) δ R τ
          (LocateProbe.offset Z V i) η ζ e tol C

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanWindow
