module
public import Penalised.FastAttainedFamily
import Mathlib.Tactic

/-! The first-order infimum and the exact condition for attaining it. Conditional second-order optimality at the level of the actual infimum over prices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedInfimum
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit AttainedTrial AttainedRisk AttainedGlobal MarkedResponse CurveAudit AttainedPrice AttainedFamily
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

def atStar (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (L : ℕ → ℝ) := prices L (star γ f S)

def Responses (γ : ℝ) (f : ℝ → ℝ) (S : Bins) (h L : ℕ → ℝ)
    (E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins) : Prop :=
  ∀ z : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ z i) →
    Response γ f S z h L (usePrice E z) (usePrice E (atStar γ f S L))

variable (r : Family N L h W f α E) (hf : H1Density f) (P : Conditions f D S b U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
include r hf P hs hg


theorem best_limit :
    Tendsto (best γ f h E) atTop (𝓝 (LocateLong.target f γ S/2)) := by
  obtain ⟨v,hv,hv'⟩ := approx γ f h L E r.reg.level
  have ht := trial r (prices_nn r.reg.level 0)
  have hn := r.reg.level.eventually (eventually_ge_atTop 1)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hx'⟩ := exists_between hy
    have ha := AttainedGlobal.floor (trial r hv) hf P hs hg hx'
    have hd : Tendsto (fun i => 1/L i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop r.reg.level
    filter_upwards [ha,hv',hn,hd.eventually (gt_mem_nhds (sub_pos.mpr hx))] with i hi hu hl hv
    change x < riskAt γ f h E i (v i) at hi
    by_contra! bad
    have hh := le_mul_of_one_le_left (sub_nonneg.mpr (bad.trans (hx.trans hi).le)) hl
    unfold scaledGap at hu
    linarith
  intro y hy
  have ha := fixed r.reg hf P hs r.power hg 0 ht.obs ht.near
  filter_upwards [lower r hf P hg,ht.price,ha.eventually (gt_mem_nhds hy)] with i hb hp hu
  exact (hb _ hp).trans_lt hu

theorem first_order_iff (hz : ∀ᶠ i in atTop, 0 ≤ z i) :
    Tendsto (fun i => riskAt γ f h E i (z i) - best γ f h E i) atTop (𝓝 0) ↔
    Tendsto (fun i => z i/L i) atTop (𝓝 1) ∧ Tendsto (LocateProbe.offset z L) atTop atTop := by
  rw [← optimal_iff (trial r hz) hf P hs hg]
  have hbest := best_limit r hf P hs hg
  constructor
  · intro ht
    simpa only [zero_add,sub_add_cancel,riskAt,usePrice] using ht.add hbest
  intro ht
  simpa only [sub_self,riskAt,usePrice] using ht.sub hbest

theorem star_of_near (resp : ∀ v : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ v i) →
    (∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      AttainedPrice.excess γ f h L (usePrice E v) (usePrice E (atStar γ f S L)) i < ε) →
    Response γ f S v h L (usePrice E v) (usePrice E (atStar γ f S L))) :
    Tendsto (scaledGap γ f h L E (atStar γ f S L)) atTop (𝓝 0) := by
  let s := atStar γ f S L
  have ht := trial r (prices_nn r.reg.level (star γ f S))
  obtain ⟨v,hv,hv'⟩ := approx γ f h L E r.reg.level
  have hr := trial r hv
  have hlo := lower r hf P hg
  have hp := r.reg.level.eventually (eventually_gt_atTop 0)
  have hd : Tendsto (fun i => 1/L i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop r.reg.level
  have hnear : ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      AttainedPrice.excess γ f h L (usePrice E v) (usePrice E s) i < ε := by
    intro ε he
    filter_upwards [hlo,ht.price,hp,hv',hd.eventually (gt_mem_nhds he)] with i hi hn hl hu hx
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hi (s i) hn) _) hl.le).trans_lt
      (hu.trans hx)
  have ht' := (AttainedPrice.forced hr hf P hs hg ht.obs ht.near (resp v hv hnear) hnear).2
  have hz := hd.sub ht'
  rw [sub_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [hlo,ht.price,hp] with i hi hn hl
    exact mul_nonneg hl.le (sub_nonneg.mpr (hi _ hn))
  filter_upwards [hv'] with i hi
  change L i * (riskAt γ f h E i (s i) - best γ f h E i) ≤
    1/L i - L i * (riskAt γ f h E i (v i) - riskAt γ f h E i (s i))
  unfold scaledGap at hi
  linarith only [hi]

omit r hf P hs hg in
theorem gap_iff (hb : Tendsto (scaledGap γ f h L E (atStar γ f S L)) atTop (𝓝 0)) :
    Tendsto (scaledGap γ f h L E z) atTop (𝓝 0) ↔
    Tendsto (AttainedPrice.excess γ f h L (usePrice E z) (usePrice E (atStar γ f S L)))
      atTop (𝓝 0) := by
  let s := atStar γ f S L
  have he : AttainedPrice.excess γ f h L (usePrice E z) (usePrice E s) =
      fun i => scaledGap γ f h L E z i - scaledGap γ f h L E s i := by
    funext i
    unfold scaledGap AttainedPrice.excess difference riskAt usePrice
    ring
  change _ ↔ Tendsto (AttainedPrice.excess γ f h L (usePrice E z) (usePrice E s)) _ _
  rw [he]
  constructor
  · intro hy
    simpa only [sub_zero] using hy.sub hb
  intro ht'
  simpa only [s,sub_add_cancel,zero_add] using ht'.add hb

variable (resp : Responses γ f S h L E)
include resp

theorem star_optimal :
    Tendsto (scaledGap γ f h L E (atStar γ f S L)) atTop (𝓝 0) :=
  star_of_near r hf P hs hg fun _ hz _ => resp _ hz

/-- Equivalence at precision o(1/L), conditional solely on the long-bin response
along first-order optimal sequences. -/
theorem optimal (hz : ∀ᶠ i in atTop, 0 ≤ z i) :
    Tendsto (scaledGap γ f h L E z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) := by
  have ht := trial r (prices_nn r.reg.level (star γ f S))
  rw [gap_iff (star_optimal r hf P hs hg resp)]
  exact iff_star (trial r hz) hf P hs hg ht.obs ht.near (resp z hz)

theorem fixed_gap (t : ℝ) :
    let A := MarkedRisk.amplitude γ f S
    let c := LocateLong.target f γ S/3
    Tendsto (scaledGap γ f h L E (prices L t)) atTop
      (𝓝 (offsetRisk A c t - offsetRisk A c (star γ f S))) := by
  intro A c
  let s := atStar γ f S L
  let G := offsetRisk A c t - offsetRisk A c (star γ f S)
  let D₀ := scale A c t
  have ha : 0 < A := MarkedRisk.positive hf P hs γ
  have hD : 0 < D₀ := by unfold D₀ scale; positivity
  have heq : LocatePrice.correction (prices L t) L = fun _ => t := by
    funext i
    unfold LocatePrice.correction prices EndpointPrice.price
    ring
  have hx := (AttainedPrice.shift r.reg.level (z := prices L t) (a := t) (by
    rw [heq]
    exact tendsto_const_nhds)).2
  have ht := trial r (prices_nn r.reg.level (star γ f S))
  have hz := prices_nn r.reg.level t
  have he := AttainedPrice.expansion (trial r hz) hf P hs hg ht.obs ht.near
    (resp _ hz) (price_ratio r.reg.level t) hx
  rw [heq] at he
  change Tendsto (fun i => (G - AttainedPrice.excess γ f h L
    (usePrice E (prices L t)) (usePrice E s) i)/D₀) atTop (𝓝 0) at he
  have hb := star_optimal r hf P hs hg resp
  have hh := ((tendsto_const_nhds (x := G)).sub (he.mul_const D₀)).add hb
  rw [zero_mul,sub_zero,add_zero] at hh
  refine hh.congr fun i => ?_
  rw [div_mul_cancel₀ _ hD.ne',sub_sub_cancel]
  unfold s scaledGap AttainedPrice.excess difference riskAt usePrice
  ring

theorem infimum_shift :
    let A := MarkedRisk.amplitude γ f S
    let c := LocateLong.target f γ S/3
    Tendsto (fun i => L i * (best γ f h E i - riskAt γ f h E i (prices L 0 i)))
      atTop (𝓝 (offsetRisk A c (star γ f S))) := by
  intro A c
  have ht := (fixed_gap r hf P hs hg resp 0).neg
  have eq : offsetRisk A c 0 = 0 := by simp [offsetRisk]
  change Tendsto _ _ (𝓝 (-(offsetRisk A c 0 - offsetRisk A c (star γ f S)))) at ht
  rw [eq,zero_sub,neg_neg] at ht
  refine ht.congr fun i => ?_
  unfold scaledGap
  ring

end OracleCount.Penalised.Extreme.Fast.AttainedInfimum
