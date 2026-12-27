module
public import Penalised.FastWienerAffine
import Mathlib.Tactic

/-! Dilation of a measurable partition and an expected cost inequality for narrow rules. See oracle/notes/response-dilation.md, Dilation and the observable. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerStretch
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap WienerAffine RigidityHeight PressureDilation
open scoped Classical

variable {D : Path → Bins} {T s x : ℝ}

def alt (D : Path → Bins) (s t : ℝ) (W : Path) :=
  ∑ e ∈ D W, weighted s t W e

theorem formula (D : Path → Bins) (s t : ℝ) (W : Path) :
    alt D s t W = s^6*WienerRule.tally D B₀ W + WienerRule.tally D N₀ W -
      t*s^3*WienerRule.tally D xterm W - t^2*WienerRule.tally D Local.noise W := by
  simp [alt,weighted,WienerRule.tally,B₀,N₀,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.mul_sum]

theorem integrable (h : Rule T D) (s t : ℝ) : Integrable (alt D s t) wiener :=
  ((((h.integrable cb).const_mul (s^6)).add (h.integrable cn)).sub
    ((h.integrable cx).const_mul (t*s^3)) |>.sub ((h.integrable cq).const_mul (t^2))).congr
    (Eventually.of_forall fun W => (formula D s t W).symm)

theorem identity (h : Rule T D) (t x : ℝ) :
    (∫ W, alt D (1+x) t W ∂wiener) = T*scaled (tuple T D) t x := by
  simp_rw [formula]
  have hb := (h.integrable cb).const_mul ((1+x)^6)
  erw [integral_sub ((hb.add (h.integrable cn)).sub
        ((h.integrable cx).const_mul (t*(1+x)^3))) ((h.integrable cq).const_mul _),
    integral_sub (hb.add (h.integrable cn)) ((h.integrable cx).const_mul _),
    integral_add hb (h.integrable cn),integral_const_mul,integral_const_mul,integral_const_mul]
  have := zero_lt_one.trans_le h.large
  simp only [scaled,B,N,X,Q,tuple,meanTerm]
  field_simp

def dilate (s : ℝ) (D : Path → Bins) (W : Path) :=
  stretch 0 s (D (viewed 0 s W))

theorem legal_rule (h : Rule T D) (hn : ∀ W, narrow (D W)) (hT : 2 ≤ T)
    (hs : s ∈ Icc (9/10:ℝ) (11/10)) : Rule (s^2*T) (dilate s D) := by
  have hpow : s^2 ∈ Icc (4/5:ℝ) (5/4) := by constructor <;> nlinarith [hs.1,hs.2]
  have hl := WienerClock.law (a := 0) le_rfl (by linarith [hpow.1] : 0 < s^2)
  refine ⟨by nlinarith [hpow.1],fun W => ?_,?_,fun P =>
    hl.measurable (h.obs (fun C => P (stretch 0 s C)))⟩
  · let V := viewed 0 s W
    have hw (e) (he : e ∈ D V) :
        atTime 0 s e.2-atTime 0 s e.1 ∈ Icc (1/2:ℝ) 2 := by
      have hh := hn V e he
      unfold atTime
      constructor
      · linarith only [mul_le_mul hpow.1 hh.1 (by norm_num) (sq_nonneg _)]
      linarith only [mul_le_mul hpow.2 hh.2 (by linarith [hh.1]) (by norm_num)]
    simpa only [dilate,stretch,V,atTime,mul_zero,zero_add] using
      mapFits (h.valid V) (WienerAffine.mono 0 s) hw (by linarith)
  obtain ⟨S,hS⟩ := h.finite
  exact ⟨S.image (stretch 0 s),fun W => Finset.mem_image_of_mem _ (hS _)⟩

theorem lower (h : Rule T D) (hn : ∀ W, narrow (D W)) (hT : 2 ≤ T)
    (hs : s ∈ Icc (9/10:ℝ) (11/10)) (t : ℝ) :
    s^2*T*F pool t ≤ ∫ W, alt D s t W ∂wiener := by
  have hs' : 0 < s := by linarith [hs.1]
  refine (WienerPool.below (legal_rule h hn hT hs) t).trans_eq ?_
  refine Eq.trans ?_ (avg (WienerClock.law (a := 0) le_rfl (pow_pos hs' 2)) (integrable h s t))
  exact integral_congr_ae (Eventually.of_forall fun W =>
    WienerAffine.total 0 hs' t W (h.valid (viewed 0 s W)))

end OracleCount.Penalised.Extreme.Fast.WienerStretch
