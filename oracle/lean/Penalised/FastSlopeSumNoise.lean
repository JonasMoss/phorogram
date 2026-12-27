module
public import Penalised.FastSlopeSumResponse
import Mathlib.Tactic

/-! Second moments for the largest long-bin squared score on a slope tile.
See oracle/notes/response-profile.md, From regular tiles to the proposed price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumNoise
open Real Set MeasureTheory Filter Topology ScanSampleRate MarkedPieces SlopeSumBounds

variable {n : ℕ} {f g : ℝ → ℝ} {D S : Bins} {l U h L x : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}

/-- The minimum long-bin mean controls the mean on the entire tile up to a factor
of order L¹⁰, the ratio between the tile width and the long-bin cutoff. -/
private theorem mean_ratio (hf : Slopes f l U) (hl : 0 < l) (hh : 0 < h)
    (hL : 1 ≤ L) (hx : 0 ≤ x) (hy : x+tileWidth h L ≤ 1)
    (hd : 1 ≤ n*l*(h/L^6)) :
    n*(prim f (x+tileWidth h L) - prim f x)+1 ≤
      (U/l+1)*L^10*(n*l*(h/L^6)) := by
  have hp := zero_lt_one.trans_le hL
  have ht : 0 < tileWidth h L := by unfold tileWidth; positivity
  have hu := (hf _ _ hx (le_add_of_nonneg_right ht.le) hy).2
  rw [add_sub_cancel_left] at hu
  have hk : n*(U*tileWidth h L) = (U/l)*L^10*(n*l*(h/L^6)) := by
    unfold tileWidth
    field_simp
  refine (add_le_add ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)).trans_eq hk)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 10) hL) hd)).trans_eq ?_
  ring

private theorem square_le {Y : Fin n → ℝ} {e : ℝ × ℝ} {K : ℝ}
    (hf : Dens f g) (hs : Slopes f l U) (hl : 0 < l) (hn : 2 ≤ n)
    (hw : 0 < h) (hd : 0 < n*l*h) (ha : 0 ≤ e.1) (hb : e.2 ≤ 1)
    (he : h ≤ e.2-e.1) (hk : (n * massErr f Y e.1 e.2)^4 ≤ K) :
    ShapePacking.square (densLaw f) Y e ≤ √K / (n*l*h) := by
  have hab := (sub_pos.mp (hw.trans_le he)).le
  have hm : n*l*h ≤ mean (densLaw f) n (Ico e.1 e.2) := by
    rw [mass_eq hf hn ha hab hb,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he hl.le).trans
      (hs _ _ ha hab hb).1) (Nat.cast_nonneg _)
  have hc := centered_eq hf (by omega) Y ha hab hb
  rw [centered] at hc
  rw [ShapePacking.square,score,div_pow,sq_sqrt (hd.le.trans hm),hc]
  refine div_le_div₀ (sqrt_nonneg _) (le_sqrt_of_sq_le ?_) hd hm
  simpa only [← pow_mul] using hk

/-- A single integrable majorant works simultaneously for all long intervals,
including intervals chosen from the sample. Its second moment is bounded by C L²⁰. -/
theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x, 0 ≤ x → x+tileWidth (W i) (V i) ≤ 1 →
    ∃ J : (Fin (N i) → ℝ) → ℝ, Integrable J (ScanPooled.data f (N i)) ∧
      (∀ Y, 0 ≤ J Y) ∧ Integrable (fun Y => J Y ^ 2) (ScanPooled.data f (N i)) ∧
      (∫ Y, J Y ^ 2 ∂ScanPooled.data f (N i)) ≤ C*(V i)^20 ∧
      ∀ᵐ Y ∂ScanPooled.data f (N i), ∀ e : ℝ × ℝ, x ≤ e.1 →
        e.2 ≤ x+tileWidth (W i) (V i) → W i / (V i)^6 ≤ e.2-e.1 →
        ShapePacking.square (densLaw (ext f)) Y e ≤ J Y := by
  obtain ⟨M,hM,h⟩ := SharpRisk.window_pairs
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hl := P.pos
  have hu := hl.trans_le hm.ordered
  have hM' := zero_lt_one.trans_le hM
  have ht := SlopeSumBounds.small reg 4
  refine ⟨M*(U/l+1)^2,by positivity,?_⟩
  filter_upwards [reg.size.eventually (eventually_ge_atTop 2),reg.pos,
    reg.level.eventually (eventually_ge_atTop 1),ShapeLongNoise.count_large reg hl,
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1),
    (ht.const_mul U).eventually (gt_mem_nhds (show U*0 < 1/2 by simp))]
    with i hn hw hL hv hv' hs x hx hy
  let d := N i*l*(W i/(V i)^6)
  have hd : 1 ≤ d := by
    change 1 ≤ log (V i) at hv'
    exact le_trans (by linarith : 1 ≤ 18*log (V i)) hv
  have hd' := zero_lt_one.trans_le hd
  have hp := zero_lt_one.trans_le hL
  have hxy : x ≤ x+tileWidth (W i) (V i) :=
    le_add_of_nonneg_right (by unfold tileWidth; positivity)
  have hu' := (hm.slopes _ _ hx hxy hy).2
  rw [add_sub_cancel_left] at hu'
  obtain ⟨K,hK,hk,hi,he,ha⟩ := h _ _ hm.dens _ hn _ _ hx hxy hy (hu'.trans hs.le)
  let J := fun Y => √(K Y) / d
  have hJ : (fun Y => J Y ^ 2) = fun Y => K Y / d^2 := by
    funext Y
    unfold J
    rw [div_pow,sq_sqrt (hk Y)]
  have hJ₂ : Integrable (fun Y => J Y ^ 2) (iidLaw (densLaw (ext f)) (N i)) :=
    hJ.symm ▸ hi.div_const (d^2)
  have := hm.dens.prob
  unfold ScanPooled.data
  rw [← hf.law_ext]
  refine ⟨J,MemLp.integrable (by norm_num : (1:ENNReal) ≤ 2)
    ((memLp_two_iff_integrable_sq (hK.sqrt.div_const d).aestronglyMeasurable).mpr hJ₂),
    fun _ => div_nonneg (sqrt_nonneg _) hd'.le,hJ₂,?_,?_⟩
  · rw [hJ,integral_div]
    have ha' := mean_ratio hm.slopes hl hw hL hx hy hd
    have hp' := sub_nonneg.mpr (hm.dens.mono hxy)
    refine (div_le_div_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ha' 2) hM'.le)) (sq_nonneg d)).trans_eq ?_
    rw [div_eq_iff (by positivity : d^2 ≠ 0)]
    change M*((U/l+1)*(V i)^10*d)^2 = M*(U/l+1)^2*(V i)^20*d^2
    ring
  filter_upwards [ha] with Y hY e he₁ he₂ he₃
  have hw' : 0 < W i / (V i)^6 := by positivity
  exact square_le hm.dens hm.slopes hl hn hw' hd' (hx.trans he₁) (he₂.trans hy) he₃
    (hY _ _ he₁ (sub_pos.mp (hw'.trans_le he₃)).le he₂)

/-- Restrict the majorant to any exceptional set. For a failure probability of
order L⁻⁸⁰, taking m = 30 leaves an expectation of order L⁻³⁰. -/
theorem rare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {J : Ω → ℝ} {E : Set Ω} {C T : ℝ} (m : ℕ) (hL : 0 < L)
    (hi : Integrable J μ) (hi₂ : Integrable (fun Y => J Y ^ 2) μ)
    (he : (∫ Y, J Y ^ 2 ∂μ) ≤ C*L^20) (hE : MeasurableSet E)
    (hp : μ.real E ≤ T/L^(20+2*m)) :
    (∫ Y, E.indicator J Y ∂μ) ≤ (C+T)/L^m := by
  let t := L^20*L^m
  have ht : 0 < t := by unfold t; positivity
  let I := E.indicator (1 : Ω → ℝ)
  have hI : Integrable I μ := (integrable_const _).indicator hE
  have hb (Y : Ω) : E.indicator J Y ≤ J Y ^ 2 / t + t*I Y := by
    by_cases hy : Y ∈ E
    · rw [indicator_of_mem hy,show I Y = 1 from indicator_of_mem hy _,mul_one,
        ← sub_le_iff_le_add,le_div_iff₀ ht]
      nlinarith only [sq_nonneg (J Y-t),sq_nonneg (J Y),sq_nonneg t]
    rw [indicator_of_notMem hy,show I Y = 0 from indicator_of_notMem hy _,mul_zero,add_zero]
    positivity
  refine (integral_mono (hi.indicator hE) ((hi₂.div_const t).add (hI.const_mul t)) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi₂.div_const t) (hI.const_mul t),integral_div,integral_const_mul]
  unfold I
  rw [integral_indicator_one hE]
  refine (add_le_add (div_le_div_of_nonneg_right he ht.le)
    (mul_le_mul_of_nonneg_left hp ht.le)).trans_eq ?_
  unfold t
  rw [pow_add,two_mul,pow_add]
  field_simp

end OracleCount.Penalised.Extreme.Fast.SlopeSumNoise
