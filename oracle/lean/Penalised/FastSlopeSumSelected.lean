module
public import Penalised.FastSlopeSumFlatCost
import Mathlib.Tactic

/-! An aggregate loss budget for each subset of the fitted bins including bins spanning flats. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumSelected
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumLoss
open SlopeSumUnion
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

def Limit (f : ℝ → ℝ) (α γ w L K : ℝ) (Y : Fin n → ℝ) (R : ℝ) :=
  ∀ v ∈ Icc (0:ℝ) (2*L), ∀ B, NearMax w 1 (criterion α v Y) B →
    ∀ C ⊆ B,
      (∑ e ∈ C, (n:ℝ)*MarkedBase.cell γ (ext f) Y e) ≤ K*(C.card*L+R)

theorem good (hw : 0 < w) (hl : 1 ≤ L) (hR : 0 ≤ R) (hM : 0 < M)
    (hu : ∀ e, Bias.Inside e → w ≤ e.2-e.1 →
      (n:ℝ)*MarkedBase.cell γ (ext f) Y e ≤
        M*((n:ℝ)*SlopeSumFlatCost.cubes S e + ShapePacking.square (densLaw (ext f)) Y e + 1))
    (hc : Control f S F w L α Y R) : Limit f α γ w L (M*((∑ d ∈ S, F d)+3)) Y R := by
  intro v hv B hb C hd
  have hs := Finset.sum_le_sum (s := C) fun e he =>
    hu e (hb.valid.1.proper _ (hd he)) (hb.valid.2 _ (hd he))
  rw [← Finset.mul_sum C _ M,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_one] at hs
  rw [mul_assoc]
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  have hx : (∑ e ∈ C, (n:ℝ)*SlopeSumFlatCost.cubes S e) ≤
      (∑ d ∈ S, F d)*(C.card*L + R) := by
    have he := Finset.sum_le_sum (s := S) fun d hd' => hc.2 v hv B hb d hd' C hd
    rw [Finset.sum_comm,← Finset.sum_mul] at he
    simp only [SlopeSumFlatCost.cubes,Finset.mul_sum]
    exact he
  linarith only [hx,squares hc.1 hb.valid hd hw,
    le_mul_of_one_le_right (Nat.cast_nonneg C.card) hl,hR]

theorem always (h : Safe n k f α γ w h L) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (Y : Fin n → ℝ) :
    Limit f α γ w L K Y (R+2*(n:ℝ)^(k+3)) := by
  intro v hv B hb C hd
  have hm := lengths (fun e he => hb.valid.1.proper _ (hd he)) (SlopeSumLoss.inside hb.valid hd h.width)
  have hu := Finset.sum_le_sum (s := C) fun e he =>
    (le_abs_self _).trans (expense h (hb.valid.2 _ (hd he)) (hb.valid.1.proper _ (hd he)) Y)
  rw [← Finset.sum_mul] at hu
  rw [← Finset.mul_sum]
  have hL : 0 ≤ L := by linarith [h.level]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hK)
  have hq := mul_le_mul_of_nonneg_left (hu.trans (mul_le_of_le_one_left (by positivity) hm))
    (Nat.cast_nonneg n)
  rw [pow_succ _ (k+2)]
  linarith only [hq,hR,mul_nonneg (Nat.cast_nonneg (α := ℝ) C.card) hL]

theorem mono (h : Limit f α γ w L K Y R) (hK : 0 ≤ K) (hR : R ≤ T) :
    Limit f α γ w L K Y T :=
  fun v hv B hb C hd => (h v hv B hb C hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hR) hK)

theorem raise (h : Limit f α γ w L K Y R) (hL : 0 ≤ L) (hR : 0 ≤ R) (hk : K ≤ M) :
    Limit f α γ w L M Y R :=
  fun v hv B hb C hd => (h v hv B hb C hd).trans
    (mul_le_mul_of_nonneg_right hk (by positivity))


theorem expected (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∃ K ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∃ J : (Fin (N i) → ℝ) → ℝ,
      Integrable J (ScanPooled.data f (N i)) ∧ (∀ Y, 0 ≤ J Y) ∧
      W i * (∫ Y, J Y ∂ScanPooled.data f (N i)) ≤ C/(V i)^2 ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), Limit f α γ (A i) (V i) K Y (J Y) := by
  have := hf.prob
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨M,hM,hu⟩ := SlopeSumFlatCost.constants hm P hg
  obtain ⟨k,h₀⟩ := SlopeSumSample.safe reg hf P ha hg
  obtain ⟨F,_,C,hC,hR⟩ := SlopeSumCubic.expected reg hf P ha
  obtain ⟨D,hD,hE⟩ := ShapeHeight.eventual_dens reg P.pos (P.pos.trans_le hm.ordered) (k+7)
  let K := max 1 (M*((∑ d ∈ S, F d)+3))
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨K,hK,C+2*D,by positivity,?_⟩
  filter_upwards [h₀,hR,hE] with i hs hi he
  obtain ⟨hs,_,_⟩ := hs
  obtain ⟨Z,hZ,hp,hz,hall⟩ := hi
  let E := ShapeHeight.exceptional (ext f) (N i) (A i) l U (k+7)
  obtain ⟨ht,hgood⟩ := he hm.dens hm.slopes
  have ht' : (ScanPooled.data f (N i)).real E ≤ D/(N i:ℝ)^(k+7) := by
    unfold ScanPooled.data;rw [← hf.law_ext]; exact ht
  let d := 2*(N i:ℝ)^(k+3)
  have hd : 0 ≤ d := by unfold d;positivity
  have hi' := (integrable_const (μ := ScanPooled.data f (N i)) d).indicator
    (show MeasurableSet E from ShapeHeight.exceptional_meas ..)
  have hn : 0 < (N i:ℝ) := by exact_mod_cast (by have := hs.sample;omega : 0 < N i)
  have hL : 1 ≤ V i := by linarith [hs.level]
  have hh := hs.small.1
  have hV := zero_lt_one.trans_le hL
  let G := E.indicator (fun _ => d)
  have hG (Y) : 0 ≤ G Y := indicator_nonneg (fun _ _ => hd) _
  refine ⟨fun Y => Z Y + G Y,hZ.add hi',fun Y => add_nonneg (hp Y) (hG Y),?_,?_⟩
  · unfold G
    rw [integral_add hZ hi',integral_indicator (show MeasurableSet E from
      ShapeHeight.exceptional_meas ..),setIntegral_const,smul_eq_mul,mul_add,add_div]
    refine add_le_add hz ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ht' hd) hh.le).trans ?_)
    have hsq := pow_le_pow_left₀ hV.le hs.cap 2
    unfold d
    rw [show k+7 = k+3+4 by omega,pow_add _ (k+3) 4]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hs.small.2 (sq_nonneg (V i)),hsq]
  filter_upwards [hall] with Y hy
  by_cases h : Y ∈ E
  · unfold G
    rw [indicator_of_mem h]
    exact always hs hK (hp Y) Y
  unfold G
  rw [indicator_of_notMem h,add_zero]
  exact raise (good hs.width hL (hp Y) hM (hu hs.sample (hgood Y h)) hy)
    hV.le (hp Y) (le_max_right ..)

end OracleCount.Penalised.Extreme.Fast.SlopeSumSelected
