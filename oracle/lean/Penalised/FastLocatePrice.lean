module
public import Penalised.FastLocateGap
import Mathlib.Tactic

/-! Reduction of the near-critical optimal price to two statements exclusively about long-bin risk. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocatePrice
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks MarkedResponse MarkedSplit CurveAudit
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {ref : (i : ℕ) → (Fin (N i) → ℝ) → Bins}

theorem positive (P : Conditions f D S b U) (hS : S.Nonempty) (γ : ℝ) :
    0 < LocateLong.target f γ S := by
  refine Finset.sum_pos ?_ hS
  intro e he
  obtain ⟨F,s,_,_,_,hs,_,_,_,hp⟩ := P.slope e he
  have ht := (P.partition.proper e (P.subset he)).2.1
  have hf (x) (hx : x ∈ Icc e.1 e.2) := P.pos.trans_le (hp.lower x hx)
  have hv (x) (hx : x ∈ Icc e.1 e.2) : 0 < (F x)^2 :=
    sq_pos_of_ne_zero (abs_pos.mp (hs.trans_le (hp.steep x hx)))
  let a := fun x => (6*ext f x/(F x)^2)^((1:ℝ)/3)
  have ha (x) (hx : x ∈ Icc e.1 e.2) : 0 < a x :=
    rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (hf x hx)) (hv x hx)) _
  have eq : allocationOn f γ e = ∫ x in e.1..e.2, (ext f x)^γ/a x := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le ht.le]
    intro x hx
    simp only [a,(hp.deriv x hx).deriv]
  rw [eq]
  have hpos (x) (hx : x ∈ Icc e.1 e.2) := div_pos (rpow_pos_of_pos (hf x hx) γ) (ha x hx)
  refine intervalIntegral.integral_pos ht ?_ (fun x hx => (hpos x (Ioc_subset_Icc_self hx)).le)
    ⟨e.1,left_mem_Icc.mpr ht.le,hpos _ (left_mem_Icc.mpr ht.le)⟩
  refine (hp.cont.continuousOn.rpow_const fun x hx => Or.inl (hf x hx).ne').div ?_
    (fun x hx => (ha x hx).ne')
  exact ((continuousOn_const.mul hp.cont.continuousOn).div (hp.smooth.pow 2)
    (fun x hx => (hv x hx).ne')).rpow_const fun x hx =>
      Or.inl (div_pos (mul_pos (by norm_num) (hf x hx)) (hv x hx)).ne'

def correction (z L : ℕ → ℝ) (i : ℕ) := z i - EndpointPrice.price (L i) 0

theorem ratio (r : Row N L h W z f α fit) :
    Tendsto (fun i => correction z L i/L i) atTop (𝓝 0) := by
  have hl : Tendsto (fun i => log (L i)/L i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp r.reg.level
  have ht := (LocateProbe.shift r.reg.level r.price).sub (hl.const_mul 2)
  rw [mul_zero,sub_zero] at ht
  refine ht.congr fun i => ?_
  unfold correction EndpointPrice.price LocateProbe.offset LossProbe.center
  ring

/-- Compare against one fit at the predicted price. The upper bound and the
response hypothesis both concern long bins alone. The response is needed only
after the offset has been shown to diverge. -/
theorem forced (r : Row N L h W z f α fit) (hf : H1Density f)
    (P : Conditions f D S b U) (hS : S.Nonempty) (hg : 0 ≤ γ)
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (ref i) (data f (N i))) :
    let A := MarkedRisk.amplitude γ f S
    let c := LocateLong.target f γ S/3
    let star := offsetStar A c
    let t := correction z L
    let H := difference (MarkedSplit.long γ f) h L fit ref
    let R := difference (fun F y _ => full γ f F y) h L fit ref
    (∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (EndpointPrice.price (L i) star) X) (ref i X)) →
    (∀ y > LocateLong.target f γ S/2, ∀ᶠ i in atTop, MarkedSplit.long γ f (ref i) (h i) (L i) < y) →
    (Tendsto (LocateProbe.offset z L) atTop atTop →
      Tendsto (fun i => (H i-c*(t i-star))/scale A c (t i)) atTop (𝓝 0)) →
    (∀ ε > (0:ℝ), ∀ᶠ i in atTop, R i < ε) →
    Tendsto t atTop (𝓝 star) ∧ Tendsto R atTop (𝓝 0) := by
  intro A c star t H R href upper response near
  have hs := MarkedRisk.fixed r.reg hf P hg r.power obs star href
  have hd := MarkedSplit.split r.reg hf P hg obs
    (href.mono fun _ hi => hi.mono fun _ hx => hx.valid)
  have ht : Tendsto (fun i => (A*exp (-star/2)+2)/L i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r.reg.level
  have hu : ∀ y > LocateLong.target f γ S/2, ∀ᶠ i in atTop, full γ f (fit i) (h i) < y := by
    intro y hy
    obtain ⟨a,ha,hay⟩ := exists_between hy
    filter_upwards [upper a ha,hd,near 1 zero_lt_one,
      hs.eventually (gt_mem_nhds (lt_add_one _)),ht.eventually (gt_mem_nhds (sub_pos.mpr hay)),
      r.reg.level.eventually (eventually_gt_atTop 0)] with i hi he h₁ h₂ h₃ hp
    rw [div_lt_iff₀ hp] at h₃
    dsimp only [R,difference] at h₁
    unfold A at h₃
    rw [he] at h₁
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_left hi hp]
  have hx := (LocateFloor.attainment r hf P hg hS hu).1
  have ho : Tendsto (fun i => EndpointPrice.offset (L i) (t i)) atTop atTop := by
    refine hx.congr fun i => ?_
    unfold t correction EndpointPrice.price EndpointPrice.offset LocateProbe.offset LossProbe.center
    ring
  have eq (i) : EndpointPrice.price (L i) (t i) = z i := by
    unfold t correction EndpointPrice.price
    ring
  have hE : PriceExpansion A c t R :=
    (expansion_iff r.reg hf P hS hg r.power c ho (ratio r) r.obs obs
      (by simpa only [eq] using r.near) href).mpr (response hx)
  have ha : 0 < A := MarkedRisk.positive hf P hS γ
  have hc : 0 < c := div_pos (positive P hS γ) (by norm_num)
  have hstar := hE.forced ha hc near
  exact ⟨hstar,(hE.iff_limit ha hc).mpr hstar⟩

end OracleCount.Penalised.Extreme.Fast.LocatePrice
