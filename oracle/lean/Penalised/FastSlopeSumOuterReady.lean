module
public import Penalised.FastSlopeSumOuterApply
public import Penalised.FastSlopeSumRunCore
import Mathlib.Tactic

/-! Uniform tilted exterior comparisons on the same retained events as the count tests. See oracle/notes/rare-exterior.md, A proxy for all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterReady
open Real Set Filter Topology ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumFit SlopeSumRunKeep SlopeSumTrial SlopeSumMarked SlopeSumOffer SlopeSumOuterApply SlopeSumOuterLaw SlopeSumCapMean OuterCompare OracleCount.Penalised.Local
open scoped Classical

variable {n : ℕ} {f : ℝ → ℝ} {D S : Bins} {d : ℝ × ℝ}
  {l U α γ K v T c δ R M J η ε ε' : ℝ} {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}
  {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}

theorem vary (reg : Regime atTop N V W A) (P : Conditions f D S l U)
    (hd : d ∈ S) (he : 0 < η) :
    ∀ᶠ i in atTop, ∀ x, d.1 < x → x+tileWidth (W i) (V i) < d.2 →
      ∀ y ∈ Icc x (x+tileWidth (W i) (V i)), ∀ z ∈ Icc x (x+tileWidth (W i) (V i)),
      |PressureIntegral.radius f z - PressureIntegral.radius f y| < η := by
  obtain ⟨F,s,_,_,_,hs,_,_,_,Q⟩ := P.slope _ hd
  let E := Icc d.1 d.2
  let r := fun x => (6*ext f x/(F x)^2)^((1:ℝ)/3)
  have hf (x) (hx : x ∈ E) : 0 < ext f x := P.pos.trans_le (Q.lower _ hx)
  have hF (x) (hx : x ∈ E) : 0 < (F x)^2 :=
    sq_pos_of_ne_zero (abs_pos.mp (hs.trans_le (Q.steep _ hx)))
  have hc : ContinuousOn r E :=
    ((continuousOn_const.mul Q.cont.continuousOn).div (Q.smooth.pow 2)
      (fun x hx => (hF x hx).ne')).rpow_const fun x hx =>
        Or.inl (div_pos (mul_pos (by norm_num) (hf x hx)) (hF x hx)).ne'
  obtain ⟨b,hb,hc'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ he
  filter_upwards [(SlopeSumBounds.small reg 4).eventually (gt_mem_nhds hb)]
    with i h x hl hr y hy z hz
  have heq (u) (hu : u ∈ Icc x (x+tileWidth (W i) (V i))) :
      PressureIntegral.radius f u = r u := by
    rw [PressureIntegral.radius,(Q.deriv _ ⟨hl.trans_le hu.1,hu.2.trans_lt hr⟩).deriv]
  rw [heq z hz,heq y hy,← Real.dist_eq]
  apply hc' z (Icc_subset_Icc hl.le hr.le hz) y (Icc_subset_Icc hl.le hr.le hy)
  rw [Real.dist_eq,abs_lt]
  change tileWidth (W i) (V i) < b at h
  constructor <;> linarith only [h,hz.1,hz.2,hy.1,hy.2]

theorem enlarge {F : Bins} {t y h : ℝ} {tab : ScanWinShift.Table} {B : Path}
    (H : OuterCompare.Compared F t y h tab B ε) (he : ε ≤ ε') : OuterCompare.Compared F t y h tab B ε' := by
  refine ⟨fun hn x hx => (H.skip hn x hx).trans (add_le_add le_rfl he),?_⟩
  intro a ha h
  obtain ⟨e,he',hgood⟩ := H.cut a ha h
  exact ⟨e,he',fun x hx => (hgood x hx).trans (add_le_add le_rfl he)⟩


theorem enlargeDetailed {Y : Fin n → ℝ} {F : Bins} {y h τ ρ p σ a L : ℝ}
    {tab : ScanWinShift.Table} {B : Path} (H : Detailed Y F y h τ ρ η α p v σ a L tab B ε)
    (he : ε ≤ ε') : Detailed Y F y h τ ρ η α p v σ a L tab B ε' := by
  refine ⟨enlarge H.compared he,?_⟩
  intro t ht l u r hc
  obtain ⟨hg,z,ha,hb⟩ := H.selected t ht l u r hc
  exact ⟨hg,z,ha,fun x hx => (hb x hx).trans (add_le_add le_rfl he)⟩

def Ready (f : ℝ → ℝ) (Y : Fin n → ℝ) (α γ w h L K p x l R c η H : ℝ) :=
  ∀ v, |v| ≤ 1 → ∀ q ∈ Icc 0 (c*log L), ∀ F,
    Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K v q Y)) F →
    ∀ y τ, 0 ≤ τ → x ≤ y-3*(R*h) → y+h*τ+3*(R*h) ≤ x+tileWidth h L →
    let ρ := PressureIntegral.radius f y
    10*η ≤ ρ → 10*τ ≤ ρ → ∀ b B a σ r ξ ε, b ≤ ρ/2 → 3*ρ ≤ B → l ≤ r →
    ε ∈ Icc (0:ℝ) 1 → ∀ P : Path, OuterEmpty.Closed Y P y h τ b B α p r σ a L ξ ε →
    Detailed Y F y h τ ρ η α p r σ a L
      (SlopeSumOuterLaw.full Y (reward γ f h L K v q Y)
        w x (x+tileWidth h L) y h τ ρ α p r σ a L ξ) P (H*log L)

/-- No event is spent for changing the scan window, the Brownian path, the
surcharge, the tilt, or the actual one-unit fit. The proxy approximation
itself is still required at the chosen window. -/
theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hg : 0 ≤ γ) (hk : 0 ≤ K) (hc : 0 < c) (hR : 0 < R)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (H : Retained f S α γ U N A W V K I T c δ R M J)
    (O : Observed f S l U N A W V I) :
    ∃ C > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
      ∀ Y ∈ I i x, Ready f Y α γ (A i) (W i) (V i) K (Z i) x l R (c*U^α) η C := by
  obtain ⟨B,hB,b,hb,he⟩ := O
  obtain ⟨C,hC,hdel⟩ := SlopeSumOuterDelete.uniform reg hf P ha hR hb.le
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hl := P.pos
  have hu := hl.trans_le hm.ordered
  obtain ⟨k,h₀⟩ := SlopeSumSample.safe reg hf P ha hg
  refine ⟨factor α l K (c*U^α) C,by unfold factor; positivity,?_⟩
  intro η hη
  have hhalf : 0 < η/2 := by positivity
  have hvar := (eventually_all_finset S).mpr fun d hd => vary reg P hd hhalf
  filter_upwards [he,hdel,H.shape,H.spacing Z hp ho _ hhalf,hvar,
    ShapeAnchor.tiny reg.level reg.pos hη,h₀,SlopeSumBounds.bounded reg P ha hg,
    SlopeSumCriterion.near reg.level hp,SlopeSumKeep.prices reg.level hp ho,
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1),
    reg.level.eventually (eventually_ge_atTop (1/η))]
    with i he' hdel' hshape hspace hvar' htiny hsafe hbnd hz hprice hlog hlarge
      x hx Y hY v hv q hq F hfit y τ ht hy hy' ρ hρ hτ b₀ B₀ a σ r ξ ε hb₀ hB₀ hr hε W₀ hclosed
  have hg' := (hshape x hx Y hY).1
  have hs := hg'.2 _ hprice _ hq _ hv _ hfit
  have hwid := hspace x hx Y hY _ hq _ hv _ hfit
  obtain ⟨d,hd,hx₁,hx₂⟩ := hx
  have site := site_at hsafe.1 hsafe.2.1 hsafe.2.2 P hbnd hd hx₁ hx₂ hz hv
  have hh := site.safe.small.1
  have hw : A i ≤ W i*(ρ/2) := by
    have hV : 0 < V i := (by positivity : 0 < 1/η).trans_le hlarge
    have h₁ : 1 ≤ V i*η := (div_le_iff₀ hη).mp hlarge
    have h₂ : 1 ≤ 4*(V i)*(ρ/2) := by
      linarith only [h₁,mul_le_mul_of_nonneg_left hρ hV.le]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*V i)
    exact hsafe.2.1.trans (by linarith only [mul_le_mul_of_nonneg_left h₂ hh.le])
  have hb' := hdel' x site.left site.right Y B (he' x ⟨d,hd,hx₁,hx₂⟩ Y hY)
    _ hprice F hfit.feasible δ M hs
  refine enlargeDetailed (SlopeSumOuterApply.detailed (η := η) site hfit hs hclosed hb' hg'.1
    hR ht hy hy' hb₀ hB₀ hw (hl.trans_le hr) hε.1 hk hq.1 ?_)
    (cost_le ha hl hr hlog hk hq.1 hq.2 hε.2 hC.le)
  intro A₀ t u B₁ h₁ hcut
  refine anchors hfit.feasible ?_ hh hη hρ hτ htiny h₁ hcut
  intro e he'' hlong
  obtain ⟨hl',hmid,hr'⟩ := hfit.feasible.1.proper _ he''
  have hin : y ∈ Icc x (x+tileWidth (W i) (V i)) := by
    constructor <;> linarith only [hy,hy',mul_pos hR hh,mul_nonneg hh.le ht]
  have hdiff := hvar' d hd x hx₁ hx₂ y hin e.1 ⟨hl',hmid.le.trans hr'⟩
  exact (abs_sub_le _ (PressureIntegral.radius f e.1) _).trans_lt
    (by linarith only [hwid e he'' hlong,hdiff])

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterReady
