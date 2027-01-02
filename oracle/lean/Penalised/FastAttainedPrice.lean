module
public import Penalised.FastAttainedGlobal
import Mathlib.Tactic

/-! Second-order price comparison from the remaining long-bin response alone. Localisation is a conclusion of the proof. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedPrice
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit AttainedTrial AttainedRisk AttainedGlobal MarkedResponse CurveAudit
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {ref : (i : ℕ) → (Fin (N i) → ℝ) → Bins}

def star (γ : ℝ) (f : ℝ → ℝ) (S : Bins) :=
  offsetStar (MarkedRisk.amplitude γ f S) (LocateLong.target f γ S/3)

/-- The open stochastic input. Only compare along sequences in the first-order
optimal region, and only against the predicted minimiser. -/
def Response (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (z h L : ℕ → ℝ)
    (fit ref : (i : ℕ) → (Fin (N i) → ℝ) → Bins) : Prop :=
  let A := MarkedRisk.amplitude γ f S
  let c := LocateLong.target f γ S/3
  let t := LocatePrice.correction z L
  let H := difference (MarkedSplit.long γ f) h L fit ref
  Tendsto (fun i => z i/L i) atTop (𝓝 1) →
  Tendsto (LocateProbe.offset z L) atTop atTop →
  Tendsto (fun i => (H i-c*(t i-star γ f S))/scale A c (t i)) atTop (𝓝 0)

def excess (γ : ℝ) (f : ℝ → ℝ) (h L : ℕ → ℝ)
    (fit ref : (i : ℕ) → (Fin (N i) → ℝ) → Bins) :=
  difference (fun F y _ => full γ f F y) h L fit ref

theorem shift (hl : Tendsto L atTop atTop) {a : ℝ}
    (ht : Tendsto (LocatePrice.correction z L) atTop (𝓝 a)) :
    Tendsto (fun i => z i/L i) atTop (𝓝 1) ∧ Tendsto (LocateProbe.offset z L) atTop atTop := by
  constructor
  · have hx := (price_ratio hl 0).add (ht.div_atTop hl)
    rw [add_zero] at hx
    refine hx.congr fun i => ?_
    unfold LocatePrice.correction
    ring
  refine tendsto_atTop_mono' atTop ?_ (tendsto_log_atTop.comp hl)
  filter_upwards [ht.eventually (lt_mem_nhds (sub_one_lt a)),
    (tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop (1-a))] with i hi hj
  simp only [LocatePrice.correction,EndpointPrice.price,LocateProbe.offset,LossProbe.center,
    Function.comp_apply] at *
  linarith


variable (r : Trial N L h W z f α fit) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (hg : 0 ≤ γ)
include r hf P hs hg

variable (obs : ∀ᶠ i in atTop, EventMeas.Observable (ref i) (data f (N i)))
    (href : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (EndpointPrice.price (L i) (star γ f S)) X) (ref i X))
    (resp : Response γ f S z h L fit ref)
include obs href resp

theorem expansion (hp : Tendsto (fun i => z i/L i) atTop (𝓝 1))
    (hx : Tendsto (LocateProbe.offset z L) atTop atTop) :
    PriceExpansion (MarkedRisk.amplitude γ f S) (LocateLong.target f γ S/3)
      (LocatePrice.correction z L) (excess γ f h L fit ref) := by
  let t := LocatePrice.correction z L
  have ho : Tendsto (fun i => EndpointPrice.offset (L i) (t i)) atTop atTop := by
    refine hx.congr fun i => ?_
    unfold t LocatePrice.correction EndpointPrice.price EndpointPrice.offset
      LocateProbe.offset LossProbe.center
    ring
  have eq (i) : EndpointPrice.price (L i) (t i) = z i := by
    unfold t LocatePrice.correction EndpointPrice.price
    ring
  exact (expansion_iff r.reg hf P hs hg r.power _ ho (LocatePrice.ratio (r.row hp)) r.obs obs
    (by simpa only [eq] using r.near) href).mpr (resp hp hx)

theorem forced (near : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, excess γ f h L fit ref i < ε) :
    Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) ∧
    Tendsto (excess γ f h L fit ref) atTop (𝓝 0) := by
  have hr := fixed r.reg hf P hs r.power hg (star γ f S) obs href
  have hd : Tendsto (fun i => 1/L i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop r.reg.level
  have hu : ∀ y > LocateLong.target f γ S/2, ∀ᶠ i in atTop, full γ f (fit i) (h i) < y := by
    intro y hy
    filter_upwards [near 1 zero_lt_one,r.reg.level.eventually (eventually_gt_atTop 0),
      (hr.add hd).eventually (gt_mem_nhds (by simpa using hy : LocateLong.target f γ S/2+0 < y))]
      with i hi hl he
    unfold excess difference at hi
    rw [mul_comm,← lt_div_iff₀ hl] at hi
    linarith
  obtain ⟨hp,hx,_⟩ := attainment r hf P hs hg hu
  have hE := expansion r hf P hs hg obs href resp hp hx
  have ha := MarkedRisk.positive hf P hs γ
  have hc := div_pos (LocatePrice.positive P hs γ) (by norm_num : (0:ℝ) < 3)
  have ht := hE.forced ha hc near
  exact ⟨ht,(hE.iff_limit ha hc).mpr ht⟩

theorem iff_star :
    Tendsto (excess γ f h L fit ref) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) := by
  constructor
  · intro ht
    exact (forced r hf P hs hg obs href resp (fun _ he => ht.eventually (gt_mem_nhds he))).1
  intro ht
  obtain ⟨hp,hx⟩ := shift r.reg.level ht
  exact ((expansion r hf P hs hg obs href resp hp hx).iff_limit
    (MarkedRisk.positive hf P hs γ) (div_pos (LocatePrice.positive P hs γ) (by norm_num))).mpr ht

end OracleCount.Penalised.Extreme.Fast.AttainedPrice
