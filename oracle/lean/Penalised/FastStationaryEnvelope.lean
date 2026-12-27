module
public import Penalised.FastStationaryRisk
import Mathlib.Tactic

/-! Integrate the common excess budget with polynomial control on the height exception. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryEnvelope
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumUnion SlopeSumLoss StationaryGeometry ShapePacking ShapeSparse ShapeResidual StationaryCost StationaryWindow StationaryRisk
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

variable {k : ℕ} {J G : ℝ} {E : Set (Fin n → ℝ)} {Z : (Fin n → ℝ) → ℝ}

def tail (Z : (Fin n → ℝ) → ℝ) (E : Set (Fin n → ℝ)) (k : ℕ)
    (h L M G : ℝ) (Y : Fin n → ℝ) :=
  M*((G+1)*(h*Z Y)+8/L^2) + E.indicator (fun _ => 3*(n:ℝ)^(k+3)) Y

theorem exception (H : Safe n k f α γ w h L) (hv : v ∈ Icc (0:ℝ) (2*L))
    (hb : NearMax w 1 (criterion α v Y) B) (d : ℝ × ℝ) :
    risk f γ h Y B d ≤ 3*(n:ℝ)^(k+3) := by
  have hL : 0 < L := by linarith [H.level]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (by have := H.sample;omega : 1 ≤ n)
  refine (StationaryRisk.crude H hv hb d).trans
    ((mul_le_of_le_one_left (by positivity) H.small.2).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left H.cap (Nat.cast_nonneg n)
  rw [← pow_succ'] at h₁
  linarith only [h₁,pow_le_pow_right₀ hn (show 2+1 ≤ k+3 by omega)]

theorem integrate (H : Safe n k f α γ w h L) (hf : H1Density f)
    (hM : 0 < M) (hG : 0 < G) (hJ : 0 < J)
    (hZ : Integrable Z (ScanPooled.data f n))
    (h₀ : (∫ Y, Z Y ∂ScanPooled.data f n) ≤ c/(h*L^2))
    (he : MeasurableSet E) (hE : (ScanPooled.data f n).real E ≤ J/(n:ℝ)^(k+7)) :
    Integrable (tail Z E k h L M G) (ScanPooled.data f n) ∧
    (∫ Y, tail Z E k h L M G Y ∂ScanPooled.data f n) ≤
      (M*((G+1)*c+8)+3*J)/L^2 := by
  have := hf.prob
  have hL : 0 < L := by linarith [H.level]
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by have := H.sample;omega : 0 < n)
  have hh := H.small.1
  have h₁ : Integrable (fun Y => M*((G+1)*(h*Z Y)+8/L^2)) (ScanPooled.data f n) :=
    (((hZ.const_mul h).const_mul (G+1)).add (integrable_const (8/L^2))).const_mul M
  have h₂ := (integrable_const (μ := ScanPooled.data f n) (3*(n:ℝ)^(k+3))).indicator he
  refine ⟨h₁.add h₂,?_⟩
  unfold tail
  rw [integral_add h₁ h₂,integral_indicator he,setIntegral_const,smul_eq_mul,add_div]
  apply add_le_add
  · rw [integral_const_mul,integral_add ((hZ.const_mul h).const_mul (G+1)) (integrable_const _),
        integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hh.le)
        (by positivity : 0 ≤ G+1)) le_rfl) hM.le) ?_
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ 3*(n:ℝ)^(k+3))).trans ?_
  have hsq := pow_le_pow_left₀ hL.le H.cap 2
  rw [show k+7=k+3+4 by omega,pow_add _ (k+3) 4]
  field_simp
  nlinarith only [hsq]



/-- One integrable remainder, simultaneous over fits and windows. -/
theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : MarkedCell.Model (ext f) g l U T) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hd : Detect (ext f) D) (hD : 0 < D) :
    ∃ K > (0:ℝ), ∃ B₀ > (0:ℝ), ∀ᶠ i in atTop,
      ∃ J : (Fin (N i) → ℝ) → ℝ, Integrable J (ScanPooled.data f (N i)) ∧
      (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ B₀/(V i)^2 ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), ∀ v ∈ Icc (98/100*V i) (2*V i), ∀ B,
        NearMax (A i) 1 (criterion α v Y) B → ∀ d a s, Window (ext f) d T (V i) a s →
        risk f γ (W i) Y B d ∈ Icc 0 (K*size d (W i) (V i) a+J Y) := by
  have hl := P.pos
  have hU := hl.trans_le P.ordered
  obtain ⟨M,hM,hsel⟩ := StationaryCost.selected P hd hD α hg
  obtain ⟨k,h₀⟩ := SlopeSumSample.safe_of_bounds reg hf P.positive P.upper ha hg
  obtain ⟨J,hJ,hE⟩ := ShapeHeight.eventual_dens reg hl hU (k+7)
  obtain ⟨C,hC,hR⟩ := ShapePairRate.global_bound reg hl hU 1 P.dens P.slopes
  have hk := (ShapeHeight.coeff_pos hl hU (k+7)).le
  let c := ShapePairRate.factor 1 l U
  have hc : 0 ≤ c := by unfold c ShapePairRate.factor ShapePairRate.bound; positivity
  have hlog : Tendsto (fun i => log (V i)/V i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp reg.level)
  have ht := hlog.const_mul c
  rw [mul_zero] at ht
  let G := StationaryWindow.factor l T
  have hG : 0 < G := StationaryWindow.factor_pos hl T
  refine ⟨M*G,by positivity,M*((G+1)*C+8)+3*J,by positivity,?_⟩
  filter_upwards [h₀,hE,hR,ShapeResidual.eventually_ready reg hl hk T α,
    reg.level.eventually (eventually_ge_atTop (1/(l/2)^α)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))]
    with i hsafe he hi hr hu hsmall
  obtain ⟨H,hw,_⟩ := hsafe
  have hL : 1 ≤ V i := by linarith [H.level]
  have hV := zero_lt_one.trans_le hL
  have hh := H.small.1
  change c*(log (V i)/V i) < 1/100 at hsmall
  rw [← mul_div_assoc,div_lt_iff₀ hV] at hsmall
  have ht' : V i+c*log (V i) ∈ Icc 0 (101/100*V i) :=
    ⟨add_nonneg hV.le (mul_nonneg hc (log_nonneg hL)),by linarith⟩
  have hw' : 4*A i ≤ W i := by linarith only [hw,mul_le_mul_of_nonneg_right hL H.width.le]
  have hcut := hw'.trans (le_mul_of_one_le_right hh.le (one_le_pow₀ hL (n := 3)))
  let E := ShapeHeight.exceptional (ext f) (N i) (A i) l U (k+7)
  obtain ⟨hp,hgood⟩ := he P.dens P.slopes
  obtain ⟨Z,hpZ,hI,hint,hpack⟩ := hi
  have heq : ScanPooled.data f (N i) = ScanPooled.data (ext f) (N i) := by
    unfold ScanPooled.data;rw [hf.law_ext]
  have htail := integrate (E := E) (Z := Z) (c := C) H hf hM hG hJ (by rw [heq];exact hI)
    (by rw [heq];exact hint) (ShapeHeight.exceptional_meas ..) (by rw [heq];exact hp)
  refine ⟨_,htail.1,htail.2,?_⟩
  rw [heq]
  filter_upwards [hpack] with Y hY v hv B hb d a s hs
  have hv' : v ∈ Icc 0 (2*V i) := ⟨by linarith [hv.1],hv.2⟩
  refine ⟨StationaryRisk.nonneg P hg H.sample hh hb.valid Y d,?_⟩
  unfold tail
  by_cases h : Y ∈ E
  · rw [indicator_of_mem h]
    have := hpZ Y
    have := StationaryRisk.size_pos hs hh hV
    exact (exception H hv' hb d).trans (le_trans (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_left (by positivity)))
  rw [indicator_of_notMem h,add_zero]
  have H' : Sample (ext f) g l U (A i) (W i) (V i) (ShapeHeight.coeff l U (k+7)) α v Y B :=
    ⟨P.dens,P.slopes,hl,P.ordered,H.width,by linarith [H.width],hL,H.sample,hr.cube,
      hb,ha,hv',hgood Y h⟩
  exact StationaryRisk.bounded H' hr P.nn hu hY ht' hv hcut (hpZ Y) hM
    (fun _ hZ hG' => hsel H' hZ hG') hs

end OracleCount.Penalised.Extreme.Fast.StationaryEnvelope
