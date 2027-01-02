module
public import Penalised.FastStationaryGrowing
import Mathlib.Tactic

/-! Time change conditional on the terminal height, minimum and minimising time. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryGiven
open MeasureTheory ProbabilityTheory Filter Topology Set Real ScanBlocks StationaryClock
open ScanCell ScanRescale ScanRebuild ScanMarkScale ScanTrim OracleCount.Penalised.Local

variable {L A D T o q x c H p : ℝ} {m : Mark}

/-- A duration cutoff under the radial bridge representation. -/
def clipped (T L x o c B q : ℝ) (m : Mark) : Set (ScanPin.Pair × Path) :=
  {p | ∃ t ∈ Icc (0:ℝ) T, L*t ∈ Icc B (L*T-B) ∧
    ∃ d ∈ Icc (width L) q,
      ScanBlocks.threshold L x (c*(√L*(result T 0 (m,p.1) t - m.2.1))) <
      (p.2 (o+t+d) - p.2 (o+t))^2/d}

theorem given_eq (T L x o c B : ℝ) (m : Mark) :
    given T L x o c B m = clipped T L x o c B (1/L^6) m := by
  ext p
  constructor
  · rintro ⟨t,h,d,hd,he⟩
    exact ⟨t.val,t.property,h,d,hd,he⟩
  rintro ⟨t,ht,h,d,hd,he⟩
  exact ⟨⟨t,ht⟩,h,d,hd,he⟩

theorem centre (hd : 0 < D) (hz : m.2.2 ∈ Icc 0 T) (X : ScanPin.Pair) (t : ℝ) :
    result (D*T) 0 (stretch D m,scalePair D X) (D*t) - (stretch D m).2.1 =
      √D * (result T 0 (m,X) t - m.2.1) := by
  unfold result
  rw [scaled_value hd hz 0 m.1 m.2.1 X t]
  simp only [stretch,ScanJoin.path,ContinuousMap.coe_mk,scaledEnds,mul_sub,
    mul_zero,add_sub_cancel_left]

theorem test_iff (L : ℝ) (ha : 0 < A) (hd : 0 < D) (hz : m.2.2 ∈ Icc 0 T)
    (ho : 0 ≤ o) (x c : ℝ) (X : ScanPin.Pair) (U : Path) {t d : ℝ} (ht' : 0 ≤ t) (hd' : 0 ≤ d) :
    (ScanBlocks.threshold L x (c*(√L*(result (D*T) 0 (stretch D m,scalePair D X) (D*t) - (stretch D m).2.1))) <
      (scale D U (D*o+D*t+D*d) - scale D U (D*o+D*t))^2/(D*d)) ↔
    ScanBlocks.threshold A (adjust L A x) (coeff L A D c*(√A*(result T 0 (m,X) t - m.2.1))) <
      (U (o+t+d) - U (o+t))^2/d := by
  rw [← mul_add D o t,score hd U (add_nonneg ho ht') hd',centre hd hz]
  have hp := sqrt_pos.mpr ha
  have he : coeff L A D c*(√A*(result T 0 (m,X) t - m.2.1)) =
      c*(√L*(√D * (result T 0 (m,X) t - m.2.1))) := by
    unfold coeff
    field_simp
    <;> ring
  rw [he]
  unfold ScanBlocks.threshold adjust
  constructor <;> intro h <;> linarith only [h]

theorem transport (hl : 0 < L) (ha : 0 < A) (hd : 0 < D)
    (hw : D*width A = width L) (hz : m.2.2 ∈ Icc 0 T) (ho : 0 ≤ o) (x c B : ℝ) :
    law2.real (given (D*T) L x (D*o) c (StationaryClock.trim L A D B) (stretch D m)) =
    law2.real (clipped T A (adjust L A x) o (coeff L A D c) B ((1/L^6)/D) m) := by
  have h := (scalePair_law hd).prod (scale_law hd)
  rw [← h.measureReal_preimage (given_meas (D*T) L x (D*o) c (StationaryClock.trim L A D B)
    (stretch D m)).nullMeasurableSet,StationaryGiven.given_eq]
  apply congrArg (fun E : Set (ScanPin.Pair × Path) => law2.real E)
  ext p
  change (scalePair D p.1,scale D p.2) ∈
    clipped (D*T) L x (D*o) c (StationaryClock.trim L A D B) (1/L^6) (stretch D m) ↔ _
  constructor
  · rintro ⟨s,hs,hs',u,hu,he⟩
    have ht' : s/D ∈ Icc 0 T :=
      ⟨div_nonneg hs.1 hd.le,(div_le_iff₀ hd).mpr (hs.2.trans_eq (mul_comm ..))⟩
    have hv : width A ≤ u/D :=
      (le_div_iff₀ hd).mpr (by rw [mul_comm,hw];exact hu.1)
    have hp := (show 0 < width A from exp_pos _).le.trans hv
    refine ⟨s/D,ht',?_,u/D,⟨hv,div_le_div_of_nonneg_right hu.2 hd.le⟩,?_⟩
    · apply (trim_iff hl ha hd _ _ _).mp
      rw [mul_div_cancel₀ _ hd.ne']
      exact hs'
    apply (StationaryGiven.test_iff L ha hd hz ho x c p.1 p.2 ht'.1 hp).mp
    rw [mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne']
    exact he
  rintro ⟨s,hs,hs',u,hu,he⟩
  have hp := (show 0 < width A from exp_pos _).le.trans hu.1
  refine ⟨D*s,⟨mul_nonneg hd.le hs.1,mul_le_mul_of_nonneg_left hs.2 hd.le⟩,
    (trim_iff hl ha hd _ _ _).mpr hs',D*u,⟨?_,?_⟩,
    (StationaryGiven.test_iff L ha hd hz ho x c p.1 p.2 hs.1 hp).mpr he⟩
  · exact hw.ge.trans (mul_le_mul_of_nonneg_left hu.1 hd.le)
  rw [mul_comm]
  exact (le_div_iff₀ hd).mp hu.2

/-- All starts in the cell with a duration above 1/H can be charged to a
single scan of length 2H on a Wiener path run H times faster. -/
theorem compare (hH : 0 < H) (ho : 0 ≤ o) (ht : T ≤ 1) (hc : 0 ≤ c)
    (hp : 1/H ≤ p) (hq : q ≤ 1) (hv : 4 ≤ ScanBlocks.threshold L x 0) (B : ℝ) (m : Mark) :
    law2.real (clipped T L x o c B q m) ≤
      law2.real (clipped T L x o c B p m) +
        8*scanConst*H*kernel (ScanBlocks.threshold L x 0) := by
  let v := ScanBlocks.threshold L x 0
  have hv' : 0 ≤ v := by unfold v; linarith
  have hu : 2 ≤ √v := (le_sqrt (by norm_num) hv').mpr
    (by change (2:ℝ)^2 ≤ ScanBlocks.threshold L x 0; linarith only [hv])
  let E := scan (hit (√v)) (H*o) (2*H) 1
  let F := scale H ∘ (@Prod.snd ScanPin.Pair Path)
  have hF : MeasurePreserving F law2 wiener :=
    (scale_law hH).comp measurePreserving_snd
  have hm : law2.real (F ⁻¹' E) ≤ 8*scanConst*H*kernel v := by
    have hE : MeasurableSet E := ScanCapped.scan_meas ..
    rw [hF.measureReal_preimage hE.nullMeasurableSet]
    unfold E
    refine (wiener_scan hu _ _ _ (mul_nonneg hH.le ho) (by positivity : 0 < 2*H)
      (le_refl 1)).trans_eq ?_
    rw [sq_sqrt hv',kernel]
    ring
  have hs : clipped T L x o c B q m ⊆ clipped T L x o c B p m ∪ (F ⁻¹' E) := by
    rintro W ⟨t,ht',hb,d,hd,hw⟩
    by_cases hd' : d ≤ p
    · exact Or.inl ⟨t,ht',hb,d,⟨hd.1,hd'⟩,hw⟩
    have h₁ : 1 ≤ H*d := by
      rw [mul_comm]
      exact (div_le_iff₀ hH).mp (hp.trans (le_of_not_ge hd'))
    have hd₀ := (show 0 < width L from exp_pos _).le.trans hd.1
    have hs₀ := add_nonneg ho ht'.1
    have he : m.2.1 ≤ result T 0 (m,W.1) t :=
      (ScanJoin.minimum T 0 m.1 m.2.1 m.2.2 W.1).2 t
    have hy := mul_nonneg hc (mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr he))
    have hx : v < (W.2 (o+t+d)-W.2 (o+t))^2/d :=
      lt_of_le_of_lt (add_le_add_right hy (L + 5/3 * log L + x)) hw
    right
    refine ⟨H*(o+t),H*d,mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right ht'.1) hH.le,h₁,?_,?_⟩
    · have h₂ : o+t+d ≤ o+2 := by linarith [ht'.2,hd.2]
      linarith only [mul_le_mul_of_nonneg_left h₂ hH.le]
    apply (ScanCapped.hit_iff (scale H W.2) (H*(o+t)) hv' h₁).mpr
    rw [StationaryClock.score hH _ hs₀ hd₀]
    exact hx
  exact (measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hm))

/-- The cutoff error is independent of all three conditioning values. -/
theorem bracket (hl : 1 ≤ L) (ht : T ≤ 1) (ho : 0 ≤ o) (hc : 0 ≤ c)
    (hq : q ∈ Icc (1/L^8) 1) (hv : 4 ≤ ScanBlocks.threshold L x 0)
    {B : ℝ} (hb : 0 ≤ B) (hz : m.2.2 ∈ Icc 0 T) :
    let a := ScanCore.prob L x (o+m.2.2) c (L*m.2.2) (L*(T-m.2.2))
      (scaledEnds L 0 m.1 m.2.1) B
    let e := 8*scanConst*L^8*kernel (ScanBlocks.threshold L x 0)
    law2.real (clipped T L x o c B q m) ∈ Icc (a-e) (a+e) := by
  have hp := zero_lt_one.trans_le hl
  have hk : 1/L^6 ∈ Icc (1/L^8) 1 :=
    ⟨div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ hl (by decide : (6:ℕ) ≤ 8)),div_le_self zero_le_one (one_le_pow₀ hl)⟩
  have he := mass_eq hp hb hz x o c
  unfold mass at he
  rw [StationaryGiven.given_eq] at he
  change law2.real (clipped T L x o c B (1/L^6) m) = _ at he
  dsimp only
  rw [← he]
  exact ⟨sub_le_iff_le_add.mpr (StationaryGiven.compare (pow_pos hp 8) ho ht hc hq.1 hk.2 hv B m),
    StationaryGiven.compare (pow_pos hp 8) ho ht hc hk.1 hq.2 hv B m⟩

end OracleCount.Penalised.Extreme.Fast.StationaryGiven
