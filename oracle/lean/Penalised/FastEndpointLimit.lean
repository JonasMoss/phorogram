module
public import Penalised.FastEndpointMean
public import Penalised.FastRawLaw
import Mathlib.Tactic

/-! Expected long-endpoint counts on one smooth slope for every
deterministic price sequence with ratio to L tending to one. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointLimit
open Real Set Filter Topology MeasureTheory ScanSampleRate GeneralPilot HaarRisk
open EventMeas ScanPooled RawSmooth EndpointSum EndpointMean

variable {N : ℕ → ℕ} {V Y W z : ℕ → ℝ} {f F r v : ℝ → ℝ}
  {p q α b U s T M β R a H : ℝ}

theorem limit (reg : Regime atTop N V Y W) (b T K B C ε H : ℝ) :
    Tendsto (fun i => err b T (W i) (Y i) (V i)
      (K/(N i:ℝ)^2) (K/(Y i*V i^6)) B C ε H) atTop (𝓝 (ε*unitCost b T)) := by
  have h₁ := (reg.h_zero.const_mul 3).const_add 1
  have h₂ := RawRate.cost_zero reg zero_lt_one b 1 T K (B+1) C
  have h₃ := h₂.div_atTop reg.level
  have h₄ := (h₁.const_mul (ε*unitCost b T)).add (h₃.const_mul (ε+H))
  simp only [mul_zero,add_zero,mul_one] at h₄
  refine h₄.congr' ?_
  filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
  unfold err
  rw [mul_right_comm (Y i) (V i),mul_div_cancel_right₀ _ hi.ne']

theorem weights (hc : ContinuousOn r (Icc p q)) (ha : 0 < a)
    (hr : ∀ y ∈ Icc p q, a ≤ r y)
    (hv : ContinuousOn v (Icc p q)) (hH : 0 ≤ H) (hw : ∀ y ∈ Icc p q, v y ∈ Icc 0 H) :
    ∃ m ≥ (0:ℝ), RawTransfer.Weight p q m ((Icc p q).indicator v) ∧
      RawTransfer.Weight p q m (charged p q v r) := by
  have hnn : 0 ≤ H/a := by positivity
  have hd : ContinuousOn (fun y => v y/r y) (Icc p q) :=
    hv.div hc (fun y hy => (ha.trans_le (hr y hy)).ne')
  refine ⟨H+H/a,by positivity,RawBracket.weight hv (by positivity) ?_,
    RawBracket.weight hd (by positivity) ?_⟩
  · intro y hy
    exact ⟨(hw y hy).1,(hw y hy).2.trans (le_add_of_nonneg_right hnn)⟩
  intro y hy
  exact ⟨div_nonneg (hw y hy).1 (ha.le.trans (hr y hy)),
    (div_le_div₀ hH (hw y hy).2 ha (hr y hy)).trans (le_add_of_nonneg_left hH)⟩

def loss {n : ℕ} (fit : (Fin n → ℝ) → Bins) (p q h L : ℝ) (v r : ℝ → ℝ) (X : Fin n → ℝ) :=
  h*RawWeight.total false (h/L^6) ((Icc p q).indicator v) (fit X) -
    ∫ y in p..q, v y/r y

theorem loss_eq {n : ℕ} (fit : (Fin n → ℝ) → Bins) (hpq : p ≤ q) (h L : ℝ)
    (v r : ℝ → ℝ) :
    loss fit p q h L v r = EndpointMean.error fit h L p q ((Icc p q).indicator v)
      (charged p q v r) := by
  have he : (∫ t in p..q, charged p q v r t) = ∫ t in p..q, v t/r t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hpq]
    exact fun _ hx => indicator_of_mem hx _
  ext X
  rw [loss,EndpointMean.error,he]

/-- The absolute error tends to zero in mean, uniformly over the
choice of the fit. The deterministic price may approach L from below. -/
theorem uniform (reg : Regime atTop N V Y W)
    (hz : Tendsto (fun i => z i / V i) atTop (𝓝 1))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (ha' : 0 < a)
    (piece : Piece f F p q b U s T M β) (hpq : p ≤ q)
    (hc : ContinuousOn r (Icc p q))
    (hr : ∀ y ∈ Icc p q, a ≤ r y ∧ r y ≤ R ∧ (F y)^2/ext f y*(r y)^3 = 6)
    (hv : ContinuousOn v (Icc p q)) (hH : 0 ≤ H) (hw : ∀ y ∈ Icc p q, v y ∈ Icc 0 H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
      (∀ᵐ X ∂data f (N i), NearMax (W i) 1 (criterion α (z i) X) (fit X)) →
      Integrable (loss fit p q (Y i) (V i) v r) (data f (N i)) ∧
      (∫ X, |loss fit p q (Y i) (V i) v r X| ∂data f (N i)) < δ ∧
      |Y i * RawTransfer.mean (data f (N i)) fit (Y i) (V i) false ((Icc p q).indicator v) -
        ∫ t in p..q, v t/r t| < δ := by
  have hk := cost_pos hb T
  let ε := (δ/2)/unitCost b T
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε*unitCost b T < δ := by
    unfold ε
    rw [div_mul_cancel₀ _ hk.ne']
    exact half_lt_self hδ
  obtain ⟨m,hm,hv',hg⟩ := weights hc ha' (fun y hy => (hr y hy).1) hv hH hw
  obtain ⟨η₀,hη₀,h₀,hh₀,hcharge⟩ := EndpointCharge.uniform hv hc ha'
    (fun y hy => (show r y ∈ Icc a R from ⟨(hr y hy).1,(hr y hy).2.1⟩)) hε
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  have hη' : η ∈ Ioc (0:ℝ) 1 := ⟨hη,min_le_right ..⟩
  obtain ⟨B,hB,C,hC,hsite⟩ := EndpointWindow.uniform reg hz ha hb hu hs hf hfu
    hT hM hβ hR hη' piece (fun y hy => ⟨ha'.trans_le (hr y hy).1,(hr y hy).2⟩)
  obtain ⟨K,_,hpack⟩ := RawSparse.uniform_data reg hf hfu hb hu ha 1 T zero_le_one 2 5 ℤ
  have hend := limit reg b T K B C ε m
  have hsm : Tendsto (fun i => m / V i^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp reg.level)
  have := hf.prob
  filter_upwards [reg.pos,reg.h_zero.eventually (gt_mem_nhds hh₀),hsite,hpack,
    hend.eventually (gt_mem_nhds hε'),hsm.eventually (gt_mem_nhds hε),
    ShapeSpacing.price reg.level hz] with i hh hh' hi rd he hsmall hprice fit obs hfit
  have hx := expected rd hprice obs hfit hh hb hB.le hC.le hT hm hε.le piece.left
    piece.right hpq piece.lip hv' hg
  have hgood : Integrable (loss fit p q (Y i) (V i) v r) (data f (N i)) ∧
      (∫ X, |loss fit p q (Y i) (V i) v r X| ∂data f (N i)) < δ := by
    rw [loss_eq fit hpq]
    suffices hg' : ∀ k ∈ RawLattice.eligible (Y i) 1 0 p q B,
        ∃ E : Set (Fin (N i) → ℝ), (data f (N i)).real E ≤ C/(V i)^6 ∧
          ∀ X ∉ E, ∀ D, NearMax (W i) 1 (criterion α (z i) X) D → ∀ e ∈ D,
          ∀ x ∈ Icc e.1 e.2, x ∈ Icc (RawClip.a (Y i) 1 0 p k) (RawClip.b (Y i) 1 0 q k) →
            Close D ((Icc p q).indicator v) (charged p q v r) (Y i) (V i) ε e by
      exact ⟨(hx hg').1,(hx hg').2.trans_lt he⟩
    intro k hk
    obtain ⟨E,hE,hsite'⟩ := hi k hk
    refine ⟨E,hE,fun X hX D hd e he' x hx' ht => ⟨he',?_⟩⟩
    exact accurate hd.valid.1 he' hg piece.right hh hm hsmall.le
      (fun hy => hcharge ⟨hh,hh'.le⟩ ⟨hη,min_le_left ..⟩ hy)
      (hsite' X hX D hd e he' x hx' ht)
  refine ⟨hgood.1,hgood.2,?_⟩
  have hmean := abs_integral_le_integral_abs.trans_lt hgood.2
  have hi' := RawWeight.total_int (RawMeas.single obs) (hfit.mono fun _ hx => hx.valid)
    rd.width hv'.meas hv'.bound false (Y i/V i^6)
  unfold loss at hmean
  rw [integral_sub (hi'.const_mul (Y i)) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hmean
  exact hmean

theorem mean (reg : Regime atTop N V Y W)
    (hz : Tendsto (fun i => z i / V i) atTop (𝓝 1))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (ha' : 0 < a)
    (piece : Piece f F p q b U s T M β) (hpq : p ≤ q)
    (hc : ContinuousOn r (Icc p q))
    (hr : ∀ y ∈ Icc p q, a ≤ r y ∧ r y ≤ R ∧ (F y)^2/ext f y*(r y)^3 = 6)
    (hv : ContinuousOn v (Icc p q)) (hw : ∀ y ∈ Icc p q, 0 ≤ v y)
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (obs : ∀ᶠ i in atTop, Observable (fit i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (z i) X) (fit i X)) :
    Tendsto (fun i => Y i * RawTransfer.mean (data f (N i)) (fit i) (Y i) (V i)
      false ((Icc p q).indicator v)) atTop (𝓝 (∫ t in p..q, v t/r t)) := by
  obtain ⟨m,hm⟩ := (isCompact_Icc.image_of_continuousOn hv).bddAbove
  have hm' (y) (hy : y ∈ Icc p q) : v y ∈ Icc 0 |m| :=
    ⟨hw y hy,(hm (mem_image_of_mem _ hy)).trans (le_abs_self _)⟩
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [uniform reg hz ha hb hu hs hf hfu hT hM hβ hR ha' piece hpq hc hr
    hv (abs_nonneg m) hm' hδ,obs,hfit] with i h ho hx
  rw [Real.dist_eq]
  exact (h (fit i) ho hx).2.2

end OracleCount.Penalised.Extreme.Fast.EndpointLimit
