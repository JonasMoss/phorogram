module
public import Penalised.FastScanCellLimit
import Mathlib.Tactic

/-! Exact change of time for a cell at a Wiener minimum, including both duration cutoffs. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryClock
open MeasureTheory ProbabilityTheory Filter Topology Set Real ScanBlocks
open ScanCell ScanRescale ScanArgmin OracleCount.Penalised.Local

variable {L A D T q o : ℝ}

def floorAt (T : ℝ) (W : Path) := ScanArgmin.level (ScanExtend.restrict T W)

/-- The version with a free upper duration cutoff. Times are absolute on
the scan path and relative to the beginning of the cell on the first path. -/
def capped (T L x o c B q : ℝ) : Set (Path × Path) :=
  {p | ∃ t ∈ Icc (0:ℝ) T, L*t ∈ Icc B (L*T-B) ∧
    ∃ d ∈ Icc (width L) q, ScanBlocks.threshold L x (c*(√L*(p.1 t - floorAt T p.1))) <
      (p.2 (o+t+d) - p.2 (o+t))^2/d}

theorem raw_eq (ht : 0 < T) (L x o c B : ℝ) :
    raw ht L x o c B = capped T L x o c B (1/L^6) := by
  ext p
  constructor
  · rintro ⟨t,ht',d,hd,he⟩
    exact ⟨t.val,t.property,ht',d,hd,he⟩
  rintro ⟨t,ht',h,d,hd,he⟩
  exact ⟨⟨t,ht'⟩,h,d,hd,he⟩

theorem shift (hD : 0 < D) (W : Path) {s : ℝ} (hs : 0 ≤ s) :
    scale D W (D*s) = √D * (W s - W 0) := by
  simp [scale,max_eq_left (mul_nonneg hD.le hs),mul_div_cancel_left₀ _ hD.ne']

theorem minimum (hD : 0 < D) (hT : 0 < T) (W : Path) :
    floorAt (D*T) (scale D W) = √D * (floorAt T W - W 0) := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hT.le) W.continuous.continuousOn
  have hd : D*z ∈ Icc 0 (D*T) :=
    ⟨mul_nonneg hD.le hz.1,mul_le_mul_of_nonneg_left hz.2 hD.le⟩
  have hmin : IsMinOn (scale D W) (Icc 0 (D*T)) (D*z) := by
    refine isMinOn_iff.mpr fun s hs => ?_
    have hs' : s/D ∈ Icc 0 T :=
      ⟨div_nonneg hs.1 hD.le,(div_le_iff₀ hD).mpr (hs.2.trans_eq (mul_comm ..))⟩
    have he := shift hD W hs'.1
    rw [mul_div_cancel₀ _ hD.ne'] at he
    rw [shift hD W hz.1,he]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (isMinOn_iff.mp hm _ hs') _) (sqrt_nonneg _)
  unfold floorAt
  rw [level_eq _ hd hmin,level_eq _ hz hm,shift hD W hz.1]

theorem score (hD : 0 < D) (W : Path) {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    (scale D W (D*s+D*d) - scale D W (D*s))^2/(D*d) =
      (W (s+d) - W s)^2/d := by
  rw [← mul_add,shift hD W (add_nonneg hs hd),shift hD W hs,
    ← mul_sub,sub_sub_sub_cancel_right,mul_pow,sq_sqrt hD.le,
    mul_div_mul_left _ _ hD.ne']

def adjust (L A x : ℝ) := x + (L-A) + (5:ℝ)/3*(log L-log A)
def coeff (L A D c : ℝ) := c*√L*√D/√A
def trim (L A D B : ℝ) := (L*D/A)*B

theorem trim_iff (hl : 0 < L) (ha : 0 < A) (hd : 0 < D) (t T B : ℝ) :
    L*(D*t) ∈ Icc (trim L A D B) (L*(D*T)-trim L A D B) ↔
      A*t ∈ Icc B (A*T-B) := by
  have h : 0 < L*D/A := by positivity
  rw [show L*(D*t) = L*D/A*(A*t) by field_simp <;> ring,
    show L*(D*T)-trim L A D B = L*D/A*(A*T-B) by unfold trim; field_simp <;> ring,
    trim]
  simp only [mem_Icc]
  exact and_congr
    ⟨fun e => le_of_mul_le_mul_left e h,fun e => mul_le_mul_of_nonneg_left e h.le⟩
    ⟨fun e => le_of_mul_le_mul_left e h,fun e => mul_le_mul_of_nonneg_left e h.le⟩

theorem test_iff (L : ℝ) (ha : 0 < A) (hd : 0 < D) (ht : 0 < T)
    (ho : 0 ≤ o) (x c : ℝ) (W U : Path) {t d : ℝ} (ht' : 0 ≤ t) (hd' : 0 ≤ d) :
    (ScanBlocks.threshold L x (c*(√L*(scale D W (D*t) - floorAt (D*T) (scale D W)))) <
      (scale D U (D*o+D*t+D*d) - scale D U (D*o+D*t))^2/(D*d)) ↔
    ScanBlocks.threshold A (adjust L A x) (coeff L A D c*(√A*(W t - floorAt T W))) <
      (U (o+t+d) - U (o+t))^2/d := by
  rw [← mul_add D o t,score hd U (add_nonneg ho ht') hd',shift hd W ht',minimum hd ht W]
  have hp := sqrt_pos.mpr ha
  have he : coeff L A D c*(√A*(W t - floorAt T W)) =
      c*(√L*(√D*(W t-W 0) - √D*(floorAt T W-W 0))) := by
    unfold coeff
    field_simp
    <;> ring
  rw [he]
  unfold ScanBlocks.threshold adjust
  constructor <;> intro h <;> linarith only [h]

/-- No limiting step here. The upper duration in the new coordinates is
1/(L^6 D), which need not be the canonical 1/A^6. -/
theorem transport (hl : 0 < L) (ha : 0 < A) (hd : 0 < D)
    (hw : D*width A = width L) (ht : 0 < T) (ho : 0 ≤ o) (x c B : ℝ) :
    (wiener.prod wiener).real
      (raw (mul_pos hd ht) L x (D*o) c (trim L A D B)) =
    (wiener.prod wiener).real
      (capped T A (adjust L A x) o (coeff L A D c) B ((1/L^6)/D)) := by
  have h := (scale_law hd).prod (scale_law hd)
  rw [← h.measureReal_preimage (raw_meas (mul_pos hd ht) L x (D*o) c
    (trim L A D B)).nullMeasurableSet,raw_eq]
  apply congrArg (fun E : Set (Path × Path) => (wiener.prod wiener).real E)
  ext p
  change (scale D p.1,scale D p.2) ∈ capped (D*T) L x (D*o) c (trim L A D B) (1/L^6) ↔ _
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
    apply (test_iff L ha hd ht ho x c p.1 p.2 ht'.1 hp).mp
    rw [mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne']
    exact he
  rintro ⟨s,hs,hs',u,hu,he⟩
  have hp := (show 0 < width A from exp_pos _).le.trans hu.1
  refine ⟨D*s,⟨mul_nonneg hd.le hs.1,mul_le_mul_of_nonneg_left hs.2 hd.le⟩,
    (trim_iff hl ha hd _ _ _).mpr hs',D*u,⟨?_,?_⟩,
    (test_iff L ha hd ht ho x c p.1 p.2 hs.1 hp).mpr he⟩
  · exact hw.ge.trans (mul_le_mul_of_nonneg_left hu.1 hd.le)
  rw [mul_comm]
  exact (le_div_iff₀ hd).mp hu.2

end OracleCount.Penalised.Extreme.Fast.StationaryClock
