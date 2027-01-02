module
public import Penalised.FastSlopeSumResponse
import Mathlib.Tactic

/-! Simultaneous logarithmic control of all long intervals on a tile with high polynomial confidence. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLongScan
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer SlopeSumCap AttainedPrice AttainedInfimum AttainedFamily SlopeSumCapMean SlopeSumSelector SlopeSumKeep SlopeSumSelectorTilt SlopeSumActive SlopeSumResponse SlopeSumTerminalValue SlopeSumPatch
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

variable {E : Set (Fin n → ℝ)} {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}
  {Λ : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins} {ε : ℝ}

theorem count (reg : Regime atTop N V W A) (hb : 0 < l) :
    ∀ᶠ i in atTop, 18 * log ((V i)^16) ≤ N i * l * (W i / ((V i)^16)^6) := by
  have hz := (reg.div_sqrt_count 49).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hz
  filter_upwards [reg.pos,reg.pos_n,reg.level.eventually (eventually_ge_atTop 1),
    hz.eventually (gt_mem_nhds (show 0 < l/288 by positivity))] with i hh hn hL he
  have hp := zero_lt_one.trans_le hL
  rw [show (49:ℝ) = ↑(49:ℕ) by norm_num,rpow_natCast,div_pow,sq_sqrt (by positivity),
    div_lt_div_iff₀ (by positivity) (by norm_num)] at he
  have hlog : log (V i) ≤ (V i)^2 :=
    (log_le_self hp.le).trans (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 2))
  rw [log_pow]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 16)) (by norm_num : (0:ℝ) ≤ 18)) ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he]

def Noise (f : ℝ → ℝ) (Y : Fin n → ℝ) (x h L M : ℝ) :=
  ∀ a b : ℝ, x ≤ a → b ≤ x+tileWidth h L → h/L^6 ≤ b-a →
    score (densLaw (ext f)) (Ico a b) Y ^ 2 ≤ M*log L

theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) :
    ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x, 0 ≤ x → x+tileWidth (W i) (V i) ≤ 1 →
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
       (ScanPooled.data f (N i)).real E ≤ C/(V i)^80 ∧
       ∀ Y ∉ E, Noise f Y x (W i) (V i) M := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨C,hC,h⟩ := ShapeLongNoise.finite
  have hc := zero_lt_one.trans_le hC
  have hb := P.pos
  have hu := hb.trans_le hm.ordered
  refine ⟨ShapeLongNoise.coeff l U*16,by unfold ShapeLongNoise.coeff;positivity,4*C,by positivity,?_⟩
  have hz := ((SlopeSumBounds.small reg 4).const_mul U).eventually
    (gt_mem_nhds (show U*0 < 1/2 by simp))
  filter_upwards [reg.size.eventually (eventually_ge_atTop 2),reg.pos,
    reg.level.eventually (eventually_ge_atTop 1),hz,SlopeSumLongScan.count reg hb,
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1)]
    with i hn hh hL hs hv hx x h₁ h₂
  change 1 ≤ log (V i) at hx
  have hp := zero_lt_one.trans_le hL
  have ht : 0 < tileWidth (W i) (V i) := by unfold tileWidth;positivity
  obtain ⟨E,hE,ht',ha⟩ := h hm.dens hm.slopes hb hm.ordered
    (by positivity : 0 < (V i)^4) hh (one_le_pow₀ hL) hn h₁ (lt_add_of_pos_right _ ht).le h₂
    (by rw [add_sub_cancel_left,tileWidth,mul_comm]) (by rw [mul_comm ((V i)^4)];exact hs.le)
    (by rw [log_pow];push_cast;linarith) hv
  obtain ⟨F,hsub,hF,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  have := hm.dens.prob
  unfold ScanPooled.data
  rw [← hf.law_ext]
  refine ⟨E ∪ F,hE.union hF,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def (s := F),hnull,ENNReal.toReal_zero,add_zero]
    refine ht'.trans ?_
    have hq := pow_le_pow_left₀ (by positivity : 0 ≤ (V i)^4+1)
      (show (V i)^4+1 ≤ 2*(V i)^4 by linarith [one_le_pow₀ hL (n := 4)]) 2
    have hw := pow_le_pow_right₀ hL (by decide : 88 ≤ 96)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ C*(V i)^80),
      mul_le_mul_of_nonneg_right hw hc.le]
  intro Y hy a b hl hr hd
  have hle := pow_le_pow_right₀ hL (by decide : 1 ≤ 16)
  rw [pow_one] at hle
  have hgap := div_le_div_of_nonneg_left hh.le (by positivity) (pow_le_pow_left₀ hp.le hle 6)
  have hgood := not_not.mp (mt (@hsub Y) (not_or.mp hy).2)
  exact (hgood (not_or.mp hy).1 a b hl hr (hgap.trans hd)).trans_eq
    (by rw [log_pow];push_cast;ring)

end OracleCount.Penalised.Extreme.Fast.SlopeSumLongScan
