module
public import Penalised.FastStationaryEmpirical
public import Penalised.FastStationaryPolynomial
import Mathlib.Tactic

/-! Polynomial instances of the growing-anchor empirical probability estimate. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryTiles
open MeasureTheory Filter Topology Set Real GeneralPilot HaarRisk ScanPooled
open ScanHungarian ScanPhysical ScanTransfer ScanDensityClock ScanActual

variable {P : Polynomial ℝ} {b B M R τ α r y h d σ L : ℝ}

def curve (P : Polynomial ℝ) (t : ℝ) := P.eval t

structure Bounds (P : Polynomial ℝ) (b B M : ℝ) : Prop where
  floor : 0 < b
  upper : 0 ≤ B
  pos : 0 ≤ M
  range : ∀ z ∈ Icc (0:ℝ) 1, curve P z ∈ Icc b B
  slope : ∀ z ∈ Icc (0:ℝ) 1, |curve P.derivative z| ≤ M
  lip : MarkedBias.Lip (curve P.derivative) M

theorem bounds (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < curve P t) :
    ∃ b B M, Bounds P b B M := by
  have hI := nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn hI P.continuous.continuousOn
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn hI P.continuous.continuousOn
  obtain ⟨z,_,hder⟩ := isCompact_Icc.exists_isMaxOn hI
    P.derivative.continuous.abs.continuousOn
  obtain ⟨K,hK,hlip,_⟩ := StationaryGeometry.polynomial
    (P:=P.derivative) (f:=curve P.derivative) (fun _ _ => rfl)
  let M := max K |P.derivative.eval z|
  refine ⟨curve P a,curve P b,M,hp _ ha,(hp _ hb).le,hK.le.trans (le_max_left ..),
    fun t ht => ⟨hmin ht,hmax ht⟩,?_,?_⟩
  · intro t ht
    exact (show |P.derivative.eval t| ≤ |P.derivative.eval z| from hder ht).trans
      (le_max_right ..)
  intro v hv w hw
  exact (hlip v hv w hw).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))

theorem smooth (hf : H1Density (curve P)) (H : Bounds P b B M)
    (hh : 0 < h) (ht : τ ∈ Ioc (0:ℝ) 1) (hy : 0 < y) (hu : y+h*τ < 1)
    (hs : |σ| = 1) (ho : σ * curve P.derivative y = |curve P.derivative y|) (R : ℝ) :
    Smooth (curve P) (curve P.derivative) y h τ σ b B M R 1 := by
  have hi : Icc y (y+h*τ) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hy.le hu.le
  have hbound (t) (h : t ∈ Icc y (y+h*τ)) : ext (curve P) t ∈ Icc b B := by
    rw [ext_eq (hi h)]
    exact H.range t (hi h)
  have hd : ∀ t ∈ Icc y (y+h*τ), HasDerivAt (ext (curve P)) (curve P.derivative t) t := by
    intro t h
    refine (P.hasDerivAt t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (hy.trans_le h.1) (h.2.trans_lt hu)] with z hz
    exact ext_eq (Ioo_subset_Icc_self hz)
  refine ⟨⟨hh,ht.1,hf.dens.cont,fun t h => H.floor.trans_le (hbound t h).1,hd,
    P.derivative.continuous.continuousOn⟩,hy.le,hu.le,hs,ho,fun t h => (hbound t h).1,
    fun t h => (hbound t h).2,fun t h => H.slope t (hi h),?_,?_⟩
  · intro t h
    have hy' : y ∈ Icc (0:ℝ) 1 := hi (left_mem_Icc.mpr
      (le_add_of_nonneg_right (mul_nonneg hh.le ht.1.le)))
    refine (H.lip t (hi h) y hy').trans (mul_le_mul_of_nonneg_left ?_ H.pos)
    rw [rpow_one,abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith only [h.2,mul_le_of_le_one_right hh.le ht.2]
  refine ae_of_all _ fun z hz => ?_
  have hder : deriv (curve P) z = curve P.derivative z := (P.hasDerivAt z).deriv
  rw [hder]
  exact H.slope z (ScanLongEnvelope.mem_window.mp hz).1

/-- A radius solving the nominal cubic equation automatically supplies a
bounded local derivative budget, uniformly up to the full level L. -/
theorem local_budget (H : Bounds P b B M) (hh : 0 < h) (hR : 0 ≤ R)
    (hy : y ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (1:ℝ) L)
    (he : (P.derivative.eval y)^2*d^3 = 6*P.eval y) (hs : h*L^3 ≤ 1) :
    ∃ m ≥ (0:ℝ), m*d*√d ≤ √(6*B)+M*R ∧
      ∀ᵐ t : ℝ, t ∈ ScanLongEnvelope.window y h (R*d) → |deriv (curve P) t| ≤ m := by
  have hM := H.pos
  have hp := zero_lt_one.trans_le hd.1
  let m := |curve P.derivative y| + M*(h*(R*d))
  refine ⟨m,by unfold m; positivity,?_,?_⟩
  · have ha : |curve P.derivative y| * d * √d ≤ √(6*B) := by
      apply (le_sqrt (by positivity) (mul_nonneg (by norm_num) H.upper)).mpr
      rw [mul_pow,mul_pow,sq_abs,sq_sqrt hp.le]
      calc
        _ = (P.derivative.eval y)^2*d^3 := by unfold curve; ring
        _ = _ := he
        _ ≤ _ := mul_le_mul_of_nonneg_left (H.range y hy).2 (by norm_num)
    have hr : √d ≤ d := (sqrt_le_left hp.le).mpr (le_self_pow₀ hd.1 (by decide : (2:ℕ) ≠ 0))
    have hv : h*d^3 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hd.2 3) hh.le).trans hs
    unfold m
    rw [add_mul, add_mul]
    refine add_le_add ha ?_
    calc
      _ ≤ M*(h*(R*d))*d*d := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = M*R*(h*d^3) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hv
  refine ae_of_all _ fun t ht => ?_
  obtain ⟨ht',ht''⟩ := ScanLongEnvelope.mem_window.mp ht
  have hder : deriv (curve P) t = curve P.derivative t := (P.hasDerivAt t).deriv
  rw [hder]
  have he' := (H.lip t ht' y hy).trans (mul_le_mul_of_nonneg_left ht'' hM)
  unfold m
  linarith only [(abs_sub_abs_le_abs_sub (curve P.derivative t) (curve P.derivative y)).trans he']

variable {N : ℕ → ℕ} {V W A x : ℕ → ℝ}

/-- The empirical tests at every interior tile of a positive polynomial
density. The error and failure constants do not depend on the centre or the
nominal length d. The event E is for the given tile. -/
theorem empirical (reg : ScanSampleRate.Regime atTop N V W A)
    (hf : H1Density (curve P)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < curve P t)
    (hx : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (ht : τ ∈ Ioc (0:ℝ) 1) (hR : 0 ≤ R) (ha : 0 ≤ α) (hr : 0 < r) :
    ∃ C c J : ℝ, 0 ≤ C ∧ 0 < c ∧ 1 ≤ J ∧ ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ {y σ d : ℝ}, 0 < y → y+W i*τ < 1 →
      |σ| = 1 → σ * curve P.derivative y = |curve P.derivative y| →
      d ∈ Icc (1:ℝ) (V i) → (P.derivative.eval y)^2*d^3 = 6*P.eval y →
      ∃ (s : ScanPooled.Setup (curve P) (curve P.derivative) y (W i) τ σ C c (V i) (N i))
        (E : Set (Fin (N i) → ℝ)), MeasurableSet E ∧
        (data (curve P) (N i)).real E ≤ J/(V i)^6 ∧
        ∀ {F : Finset (Fin (N i))} {μ : Measure (Input F.card)}, Coupled s F μ →
        ∀ᵐ ω ∂joint (curve P) y (W i) τ F μ,
          readout (curve P) y (W i) τ F ω ∉ E → ω ∉ miss s F →
          Tests s F ω α (r*d) (R*d) (x i) (err i) := by
  obtain ⟨b,B,M,H⟩ := bounds hp
  have hM := H.pos
  have hU : 0 ≤ √(6*B)+M*R := by positivity
  obtain ⟨C,c,J,hC,hc,hJ,err,herr,hu⟩ := StationaryEmpirical.uniform reg zero_lt_one
    hx ht.1 H.floor hM hR ha hr H.upper hU
  have hlim : Tendsto (fun i => W i*(V i)^3) atTop (𝓝 0) := by
    simpa only [rpow_one,rpow_natCast] using reg.h_pow zero_lt_one ((3:ℕ):ℝ)
  refine ⟨C,c,J,hC,hc,hJ,err,herr,?_⟩
  filter_upwards [hu,reg.pos,hlim.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hh hsmall y σ d hy hstop hs ho hd he
  have sm := smooth hf H hh ht hy hstop hs ho (R*d)
  have hy' : y ∈ Icc (0:ℝ) 1 :=
    ⟨hy.le,(le_add_of_nonneg_right (mul_nonneg hh.le ht.1.le)).trans hstop.le⟩
  obtain ⟨m,hm,hm',henv⟩ := local_budget H hh hR hy' hd he hsmall.le
  exact hi hf hd.1 hd.2 hm hm' sm henv

end OracleCount.Penalised.Extreme.Fast.StationaryTiles
