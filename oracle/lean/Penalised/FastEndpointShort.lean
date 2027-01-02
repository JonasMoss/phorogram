module
public import Penalised.FastEndpointSqueeze
public import Penalised.FastEndpointLimit
import Mathlib.Tactic

/-! Expected short starts on one slope of the empirical fit. The
spacing disappears from the result. The estimate holds throughout
the diverging-offset range and along subsequences. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointShort
open Real Set Filter Topology MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open EventMeas ScanPooled ScanBlocks RawSmooth EndpointSqueeze

variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f F v : ℝ → ℝ}
  {p q α b U s T M β : ℝ}

theorem spacing (piece : Piece f F p q b U s T M β) (hpq : p ≤ q)
    (hb : 0 < b) (hs : 0 < s) :
    ∃ (r : ℝ → ℝ) (R τ : ℝ), 0 < R ∧ τ ∈ Ioc (0:ℝ) 1 ∧ ContinuousOn r (Icc p q) ∧
    ∀ y ∈ Icc p q, 10*τ ≤ r y ∧ r y ≤ R ∧ (F y)^2/ext f y*(r y)^3 = 6 := by
  let g := fun y => 6*ext f y / (F y)^2
  let r := fun y => (g y)^((1:ℝ)/3)
  have h₁ (y) (hy : y ∈ Icc p q) := hb.trans_le (piece.lower y hy)
  have h₂ (y) (hy : y ∈ Icc p q) : 0 < (F y)^2 := by
    rw [← sq_abs]
    exact pow_pos (hs.trans_le (piece.steep y hy)) _
  have hg (y) (hy : y ∈ Icc p q) : 0 < g y := div_pos
    (mul_pos (by norm_num) (h₁ y hy)) (h₂ y hy)
  have hc : ContinuousOn g (Icc p q) := (continuousOn_const.mul piece.cont.continuousOn).div
    (piece.smooth.pow 2) (fun y hy => (h₂ y hy).ne')
  have hr : ContinuousOn r (Icc p q) := hc.rpow_const (fun y hy => Or.inl (hg y hy).ne')
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hpq) hr
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpq) hr
  have hpos (t) (ht : t ∈ Icc p q) : 0 < r t := rpow_pos_of_pos (hg t ht) _
  refine ⟨r,r t,min (r y/10) 1,hpos t ht,⟨lt_min (by have := hpos y hy; positivity)
    zero_lt_one,min_le_right ..⟩,hr,fun u hu => ?_⟩
  refine ⟨le_trans ?_ (hmin hu),hmax hu,?_⟩
  · linarith only [min_le_left (r y/10) 1]
  unfold r
  rw [← rpow_mul_natCast (hg u hu).le]
  norm_num
  have := h₁ u hu
  have hn : F u ≠ 0 := abs_pos.mp (hs.trans_le (piece.steep u hu))
  unfold g
  field_simp

def starts (f : ℝ → ℝ) {n : ℕ} (fit : (Fin n → ℝ) → Bins) (h L p q : ℝ)
    (v : ℝ → ℝ) :=
  RawTransfer.mean (data f n) fit h L true ((Icc p q).indicator v)

theorem mean (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atTop) (hz : Tendsto (fun i => x i/V i) atTop (𝓝 0))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β)
    (piece : Piece f F p q b U s T M β) (hpq : p ≤ q)
    (hv : ContinuousOn v (Icc p q)) (hw : ∀ y ∈ Icc p q, 0 ≤ v y)
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (obs : ∀ᶠ i in atTop, Observable (fit i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i), NearMax (W i) 1
      (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit i X)) :
    Tendsto (fun i => (Y i * starts f (fit i) (Y i) (V i) p q v -
      rare (x i) * intensity v p q)/(rare (x i)+1/V i)) atTop (𝓝 0) := by
  obtain ⟨r,R,τ,hR,ht,hc,hr⟩ := spacing piece hpq hb hs
  have ht' := ht.1
  have ha' : 0 < 10*τ := by positivity
  have hp (y) (hy : y ∈ Icc p q) := ha'.trans_le (hr y hy).1
  obtain ⟨m,hm⟩ := (isCompact_Icc.image_of_continuousOn hv).bddAbove
  have hm' (y) (hy : y ∈ Icc p q) : v y ∈ Icc 0 |m| :=
    ⟨hw y hy,(hm (mem_image_of_mem _ hy)).trans (le_abs_self _)⟩
  refine EndpointSqueeze.squeeze (D := ∫ t in p..q, 1 / r t)
    reg.pos reg.level (fun _ => exp_pos _) ?_
  intro ε he
  obtain ⟨l,u,e,g,hl,hu',he₁,he₂,hpair⟩ := RawLaw.uniform reg hx hz ha hb hu hs hf hfu
    hT hM hβ hR ht piece hc hr hv (abs_nonneg m) hm' he he.1
  have hprice := ScanBlocks.threshold_ratio reg.level hz 0
  have hmin := EndpointLimit.mean reg hprice ha hb hu hs hf hfu hT hM hβ hR ha' piece hpq
    hc hr (EndpointSqueeze.continuous hv hc ε).1 (fun _ _ => le_max_left ..) obs hfit
  have hmax := EndpointLimit.mean reg hprice ha hb hu hs hf hfu hT hM hβ hR ha' piece hpq
    hc hr (EndpointSqueeze.continuous hv hc ε).2
      (fun y hy => add_nonneg (mul_nonneg (hw y hy) (RawBracket.kappa_nonneg (hp y hy).le))
        he.1.le) obs hfit
  obtain ⟨hl',hu''⟩ := cancel hpq hv hc hp ε
  let count := fun i => RawTransfer.mean (data f (N i)) (fit i) (Y i) (V i) false
  refine ⟨l,u,fun i => count i (RawPiece.lower p q v r ε),
    fun i => count i (RawPiece.upper p q v r ε),e,g,_,_,hl',hu''.le,
    hl,hu',hmin,hmax,he₁,he₂,?_⟩
  filter_upwards [hpair,obs,hfit] with i hi ho hd
  exact hi (fit i) ho hd

end OracleCount.Penalised.Extreme.Fast.EndpointShort
