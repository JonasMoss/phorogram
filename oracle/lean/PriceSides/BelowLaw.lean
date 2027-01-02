module
public import PriceSides.BelowSetup
public import Penalised.FastEndpointShort
import Mathlib.Tactic

/-! **Every cut on a slope gets a short bin.** On one slope the weighted number of short bins and the weighted number of
cuts between long bins have the same limit, when the price is far below L + (5/3) log L. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real Set Filter Topology MeasureTheory Penalised Penalised.Extreme Penalised.Extreme.Fast
open ScanSampleRate GeneralPilot HaarRisk EventMeas ScanPooled ScanBlocks RawTransfer RawSmooth RawLattice EventPhase
variable {N : ℕ → ℕ} {V Y W x : ℕ → ℝ} {f F r v : ℝ → ℝ} {p q α b U s T M β R τ H : ℝ}

/-- The two error terms, for the rates used here. -/
theorem below_errors (reg : Regime atTop N V Y W) (ht : 0 < τ) (b T K B C D M δ : ℝ) :
    let G := fun i => loss (Y i) τ (V i) D M
    let E := fun i => RawRate.cost b τ (T*τ) (W i) (Y i) (V i) (K/(N i:ℝ)^2) (K/(Y i*V i^6)) B τ C
    Tendsto (fun i => Y i*upperError (upperRate (V i) (x i) (x i)) (G i) M 1 δ (E i)) atTop (𝓝 0) ∧
    Tendsto (fun i => Y i*lowerError (lowerRate (V i) (x i) (-(x i))) (G i) M 1 δ (E i)) atTop (𝓝 0) := by
  intro G E
  have hE : Tendsto (fun i => Y i*V i*E i) atTop (𝓝 0) := RawRate.cost_zero reg ht b τ (T*τ) K B C
  have hG : Tendsto (fun i => Y i*V i*G i) atTop (𝓝 0) := RawRate.tile_zero reg ht D M
  have small {e : ℕ → ℝ} (h : Tendsto (fun i => Y i*V i*e i) atTop (𝓝 0)) : Tendsto (fun i => Y i*e i) atTop (𝓝 0) := by
    refine (h.div_atTop reg.level).congr' ?_
    filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
  have hE' := small hE
  have hG' := small hG
  have hs := EventTile.shift_one reg.level
  have hu : Tendsto (fun i => upperRate (V i) (x i) (x i)) atTop (𝓝 1) := by
    simpa [upperRate,rare] using hs.inv₀ one_ne_zero
  have hl : Tendsto (fun i => lowerRate (V i) (x i) (-(x i))) atTop (𝓝 1) := by
    simpa [lowerRate,rare] using hs
  have hp := reg.h_zero.mul_const (M*(2/δ))
  constructor
  · have h := (((hu.mul hG').add hp).add hG').add (hE'.const_mul M)
    simp only [mul_zero,zero_mul,add_zero] at h
    exact h.congr fun i => by unfold upperError; ring
  · have h := ((hl.mul ((hE'.const_mul M).add hG')).add hp).add hG'
    simp only [mul_zero,zero_mul,add_zero] at h
    exact h.congr fun i => by unfold lowerError; ring

/-- The tile inequalities, averaged over the phase. -/
theorem law_pair (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atBot) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (hfl : ∀ᶠ i in atTop, -(5/3)*log (V i) ≤ x i)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (ht : τ ∈ Ioc (0:ℝ) 1)
    (piece : Piece f F p q b U s T M β)
    (hr : ∀ y ∈ Icc p q, 10*τ ≤ r y ∧ r y ≤ R ∧ (F y)^2/ext f y*(r y)^3 = 6)
    (hv : ContinuousOn v (Icc p q)) (hH : 0 ≤ H) (hw : ∀ y ∈ Icc p q, v y ∈ Icc 0 H)
    {ε a : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∃ l u E₁ E₂ : ℕ → ℝ, Tendsto l atTop (𝓝 1) ∧ Tendsto u atTop (𝓝 1) ∧
      Tendsto (fun i => Y i*E₁ i) atTop (𝓝 0) ∧ Tendsto (fun i => Y i*E₂ i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ fit : (Fin (N i) → ℝ) → Bins, Observable fit (data f (N i)) →
        (∀ᵐ X ∂data f (N i), NearMax (W i) 1 (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit X)) →
        let c := RawTransfer.mean (data f (N i)) fit (Y i) (V i)
        l i*c false ((Icc p q).indicator fun y => a*max 0 (v y-2*ε)) ≤ c true ((Icc p q).indicator v) + E₁ i ∧
        c true ((Icc p q).indicator v) ≤ u i*c false ((Icc p q).indicator fun y => v y+2*ε) + E₂ i := by
  obtain ⟨B,_,D,_,C,_,K,_,hz'⟩ := setup_lower reg hx hz hfl ha hb hu hs hf hfu hT hM hβ hR ht ht piece
    (fun y hy => ⟨(hr y hy).1,hr y hy⟩)
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hv) ε hε.1
  let m := H+2
  let θ := fun i => volume.real (EventGrid.grid τ (V i))/τ
  let cost := fun i => RawRate.cost b τ (T*τ) (W i) (Y i) (V i) (K/(N i:ℝ)^2) (K/(Y i*V i^6)) B τ C
  let G := fun i => RawTransfer.loss (Y i) τ (V i) D m
  let E := fun i => lowerError (lowerRate (V i) (x i) (-(x i))) (G i) m 1 (1*b^α) (cost i)
  let E' := fun i => upperError (upperRate (V i) (x i) (x i)) (G i) m 1 (1*b^α) (cost i)
  have hθ : Tendsto θ atTop (𝓝 1) := EventGrid.fraction reg.level ht.1
  have hq := EventTile.shift_one reg.level
  obtain ⟨hE',hE⟩ := below_errors (x := x) reg ht.1 b T K B C D m (1*b^α)
  refine ⟨fun i => EventApply.shift (V i)*θ i,fun i => (EventApply.shift (V i))⁻¹/θ i,E,fun i => E' i/θ i,
    by simpa using hq.mul hθ,by have h := (hq.inv₀ one_ne_zero).div hθ one_ne_zero; rw [inv_one,div_one] at h; exact h,hE,?_,?_⟩
  · have h := hE'.div hθ one_ne_zero
    rw [zero_div] at h
    exact h.congr fun i => by change Y i*E' i/θ i = _; rw [mul_div_assoc]
  have hy : Tendsto (fun i => Y i*τ) atTop (𝓝 0) := by simpa using reg.h_zero.mul_const τ
  have hm : 0 ≤ m := by unfold m; linarith
  have w0 : RawTransfer.Weight p q m ((Icc p q).indicator v) :=
    RawBracket.weight hv hm fun y hy => ⟨(hw y hy).1,by have := (hw y hy).2; unfold m; linarith⟩
  have w1 : RawTransfer.Weight p q m ((Icc p q).indicator fun y => a*max 0 (v y-2*ε)) := by
    refine RawBracket.weight (continuousOn_const.mul (continuousOn_const.sup (hv.sub continuousOn_const))) hm fun y hy => ?_
    have h1 : max 0 (v y-2*ε) ≤ m := max_le hm (by have := (hw y hy).2; have := hε.1; unfold m; linarith)
    exact ⟨mul_nonneg ha0 (le_max_left ..),(mul_le_of_le_one_left (le_max_left ..) ha1.le).trans h1⟩
  have w2 : RawTransfer.Weight p q m ((Icc p q).indicator fun y => v y+2*ε) :=
    RawBracket.weight (hv.add continuousOn_const) hm fun y hy =>
      ⟨by have := (hw y hy).1; have := hε.1; linarith,by have := (hw y hy).2; have := hε.2; unfold m; linarith⟩
  have := hf.prob
  filter_upwards [hz' a ha0 ha1,hy.eventually (gt_mem_nhds hρ),hθ.eventually (lt_mem_nhds zero_lt_one)]
    with i hi hδ' hθ' fit obs hfit
  have Z := hi fit obs hfit
  have loc (s : ℝ) (k : ℤ) (hk : k ∈ eligible (Y i) τ s p q B) :
      origin (Y i) τ s k ∈ Icc p q ∧ ∀ t, (t-origin (Y i) τ s k)/Y i ∈ Ioo 0 τ →
        t ∈ Icc p q ∧ |v t-v (origin (Y i) τ s k)| < ε := by
    have hz := (Z s).1
    have hy := (mem_eligible.mp hk).2.tile hz.pos hz.buffer (left_mem_Icc.mpr
      (le_add_of_nonneg_right (mul_nonneg hz.pos.le hz.time.le)))
    refine ⟨hy,fun t ht => ?_⟩
    have hin := EventPhase.inside hz.pos Subset.rfl ht
    have ht' := (mem_eligible.mp hk).2.tile hz.pos hz.buffer (Ioo_subset_Icc_self hin)
    refine ⟨ht',?_⟩
    rw [← Real.dist_eq]
    refine hρ' _ ht' _ hy ?_
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hin.1,hin.2]
  have hu (s : ℝ) (k : ℤ) (hk : k ∈ eligible (Y i) τ s p q B) :
      max 0 (v (origin (Y i) τ s k)-ε) ∈ Icc 0 m ∧ v (origin (Y i) τ s k)+ε ∈ Icc 0 m := by
    have h := hw _ (loc s k hk).1
    have h1 := hε.1
    have h2 := hε.2
    exact ⟨⟨le_max_left ..,max_le hm (by unfold m; linarith [h.2])⟩,by linarith [h.1],by unfold m; linarith [h.2]⟩
  have hpair (c : ℝ) (hc : c = a ∨ c = 0) (s : ℝ) (k : ℤ) (hk : k ∈ eligible (Y i) τ s p q B) (t : ℝ)
      (ht : (t-origin (Y i) τ s k)/Y i ∈ Ioo 0 τ) :
      (max 0 (v (origin (Y i) τ s k)-ε) ≤ (Icc p q).indicator v t ∧
        (Icc p q).indicator (fun y => a*max 0 (v y-2*ε)) t ≤ max 0 (v (origin (Y i) τ s k)-ε)*a) ∧
      (Icc p q).indicator v t ≤ v (origin (Y i) τ s k)+ε ∧
        (v (origin (Y i) τ s k)+ε)*1 ≤ (Icc p q).indicator (fun y => v y+2*ε) t := by
    obtain ⟨h1,h2⟩ := (loc s k hk).2 t ht
    simp only [indicator_of_mem h1]
    obtain ⟨h3,h4⟩ := abs_lt.mp h2
    refine ⟨⟨max_le (hw t h1).1 (by linarith),?_⟩,by linarith,by linarith⟩
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith)) ha0
  have h1 := (RawTransfer.transfer (a₁ := fun _ _ => a) (a₂ := fun _ _ => 1)
    (u₁ := fun s k => max 0 (v (origin (Y i) τ s k)-ε)) (u₂ := fun s k => v (origin (Y i) τ s k)+ε)
    (fun s => (Z s).1) hm w0 w1 w2 hu fun s k hk t ht => hpair a (.inl rfl) s k hk t ht).2
  have h2 := (RawTransfer.transfer (a₁ := fun _ _ => 0) (a₂ := fun _ _ => 1)
    (u₁ := fun _ _ => 0) (u₂ := fun s k => v (origin (Y i) τ s k)+ε) (r₁ := fun _ => 0)
    (fun s => (Z s).2) hm w0 ⟨measurable_const,fun _ _ => by simpa using hm,fun _ _ => le_rfl,fun _ h => (h rfl).elim⟩ w2
    (fun s k hk => ⟨⟨le_rfl,hm⟩,(hu s k hk).2⟩) fun s k hk t ht => ⟨⟨by
      obtain ⟨h1,_⟩ := (loc s k hk).2 t ht
      rw [indicator_of_mem h1]; exact (hw t h1).1,by simp⟩,(hpair a (.inl rfl) s k hk t ht).2⟩).1
  intro c
  have e1 : lowerRate (V i) (x i) (-(x i)) = EventApply.shift (V i) := by simp [lowerRate,rare]
  have e2 : upperRate (V i) (x i) (x i) = (EventApply.shift (V i))⁻¹ := by simp [upperRate,rare]
  constructor
  · change lowerRate (V i) (x i) (-(x i))*(θ i*_) ≤ _+E i at h1
    rw [e1,← mul_assoc] at h1
    exact h1
  · change θ i*_ ≤ upperRate (V i) (x i) (x i)*_+E' i at h2
    rw [e2] at h2
    have h3 := (le_div_iff₀ hθ').mpr ((mul_comm _ (θ i)).le.trans h2)
    exact h3.trans_eq (by ring)

/-- **One slope.** The short bins carry the same weight as the cuts. -/
theorem starts_limit (reg : Regime atTop N V Y W)
    (hx : Tendsto x atTop atBot) (hz : Tendsto (fun i => x i / V i) atTop (𝓝 0))
    (hfl : ∀ᶠ i in atTop, -(5/3)*log (V i) ≤ x i)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : H1Density f) (hfu : Slopes (ext f) b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β)
    (piece : Piece f F p q b U s T M β) (hpq : p ≤ q)
    (hv : ContinuousOn v (Icc p q)) (hw : ∀ y ∈ Icc p q, 0 ≤ v y)
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    (obs : ∀ᶠ i in atTop, Observable (fit i) (data f (N i)))
    (hfit : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i), NearMax (W i) 1
      (criterion α (ScanBlocks.threshold (V i) (x i) 0) X) (fit i X)) :
    Tendsto (fun i => Y i*RawTransfer.mean (data f (N i)) (fit i) (Y i) (V i) true ((Icc p q).indicator v) -
      Y i*RawTransfer.mean (data f (N i)) (fit i) (Y i) (V i) false ((Icc p q).indicator v)) atTop (𝓝 0) := by
  obtain ⟨r,R,τ,hR,ht,hc,hr⟩ := EndpointShort.spacing piece hpq hb hs
  have ha' : 0 < 10*τ := by have := ht.1; positivity
  have hp (y) (hy : y ∈ Icc p q) := ha'.trans_le (hr y hy).1
  obtain ⟨m,hm⟩ := (isCompact_Icc.image_of_continuousOn hv).bddAbove
  have hm' (y) (hy : y ∈ Icc p q) : v y ∈ Icc 0 |m| :=
    ⟨hw y hy,(hm (mem_image_of_mem _ hy)).trans (le_abs_self _)⟩
  have lim {g : ℝ → ℝ} (hg : ContinuousOn g (Icc p q)) (h0 : ∀ y ∈ Icc p q, 0 ≤ g y) :=
    EndpointLimit.mean reg (ScanBlocks.threshold_ratio reg.level hz 0) ha hb hu hs hf hfu hT hM hβ hR ha' piece hpq hc hr hg h0
      obs hfit
  let A := ∫ y in p..q, v y/r y
  let J := ∫ y in p..q, 1/r y
  have int {g : ℝ → ℝ} (hg : ContinuousOn g (Icc p q)) : IntervalIntegrable (fun y => g y/r y) volume p q :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hpq]; exact hg.div hc fun y hy => (hp y hy).ne')
  have hA := lim hv hw
  suffices h : Tendsto (fun i => Y i*RawTransfer.mean (data f (N i)) (fit i) (Y i) (V i) true ((Icc p q).indicator v))
      atTop (𝓝 A) by
    have h' := h.sub hA
    rw [show (∫ y in p..q, v y/r y) = A from rfl,sub_self] at h'
    exact h'
  refine tendsto_order.mpr ⟨fun k hk => ?_,fun k hk => ?_⟩
  · have hcont : Tendsto (fun e : ℝ => (1-e)*(A-2*e*J)) (𝓝[>] 0) (𝓝 A) := by
      have h : ContinuousWithinAt (fun e : ℝ => (1-e)*(A-2*e*J)) (Ioi 0) 0 := by fun_prop
      simpa using h.tendsto
    obtain ⟨e,he,hke⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc (0:ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and
      (hcont.eventually (lt_mem_nhds hk))).exists
    obtain ⟨l,u,E₁,E₂,h1,h2,h3,h4,h5⟩ := law_pair reg hx hz hfl ha hb hu hs hf hfu hT hM hβ hR ht piece hr hv (abs_nonneg m)
      hm' he (sub_nonneg.mpr he.2) (sub_lt_self 1 he.1)
    have hg : ContinuousOn (fun y => (1-e)*max 0 (v y-2*e)) (Icc p q) :=
      continuousOn_const.mul (continuousOn_const.sup (hv.sub continuousOn_const))
    have hl := lim hg fun y _ => mul_nonneg (sub_nonneg.mpr he.2) (le_max_left ..)
    have hge : (1-e)*(A-2*e*J) ≤ ∫ y in p..q, (1-e)*max 0 (v y-2*e)/r y := by
      have eq : (1-e)*(A-2*e*J) = ∫ y in p..q, (1-e)*(v y/r y-2*e*(1/r y)) := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (int hv)
          ((int continuousOn_const).const_mul _),intervalIntegral.integral_const_mul]
      rw [eq]
      refine intervalIntegral.integral_mono_on hpq (((int hv).sub ((int continuousOn_const).const_mul _)).const_mul _)
        (int hg) fun y hy => ?_
      have := hp y hy
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr he.2)
      rw [mul_one_div,← sub_div]
      exact div_le_div_of_nonneg_right (le_max_right ..) this.le
    have hlim := (h1.mul hl).sub h3
    rw [one_mul,sub_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (hke.trans_le hge)),h5,obs,hfit,reg.pos] with i hi h5 ho hd hh
    have := mul_le_mul_of_nonneg_left (h5 _ ho hd).1 hh.le
    linarith
  · have hcont : Tendsto (fun e : ℝ => A+2*e*J) (𝓝[>] 0) (𝓝 A) := by
      have h : ContinuousWithinAt (fun e : ℝ => A+2*e*J) (Ioi 0) 0 := by fun_prop
      simpa using h.tendsto
    obtain ⟨e,he,hke⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc (0:ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and
      (hcont.eventually (gt_mem_nhds hk))).exists
    obtain ⟨l,u,E₁,E₂,h1,h2,h3,h4,h5⟩ := law_pair reg hx hz hfl ha hb hu hs hf hfu hT hM hβ hR ht piece hr hv (abs_nonneg m)
      hm' he le_rfl zero_lt_one
    have hl := lim (g := fun y => v y+2*e) (hv.add continuousOn_const) fun y hy => add_nonneg (hw y hy) (show 0 ≤ 2*e by linarith [he.1])
    have eq : ∫ y in p..q, (v y+2*e)/r y = A+2*e*J := by
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (int hv)
        ((int continuousOn_const).const_mul _)]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [eq] at hl
    have hlim := (h2.mul hl).add h4
    rw [one_mul,add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hke),h5,obs,hfit,reg.pos] with i hi h5 ho hd hh
    have := mul_le_mul_of_nonneg_left (h5 _ ho hd).2 hh.le
    linarith

end OracleCount.PriceSides
