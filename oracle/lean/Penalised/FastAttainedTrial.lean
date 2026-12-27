module
public import Penalised.FastAttainedRisk
public import Penalised.FastAttainedSeparation
import Mathlib.Tactic

/-! Observable fits at arbitrary deterministic nonnegative prices, without a ratio assumption. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedTrial
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit
open scoped Classical

structure Trial (N : ℕ → ℕ) (L h W z : ℕ → ℝ) (f : ℝ → ℝ) (α : ℝ)
    (fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins) : Prop where
  reg : Regime atTop N L h W
  power : 0 ≤ α
  price : ∀ᶠ i in atTop, 0 ≤ z i
  obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i))
  near : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
    NearMax (W i) 1 (criterion α (z i) X) (fit i X)

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}


theorem Trial.reindex (r : Trial N L h W z f α fit) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Trial (N ∘ k) (L ∘ k) (h ∘ k) (W ∘ k) (z ∘ k) f α (fun i => fit (k i)) :=
  ⟨LocateGap.reindex r.reg hk,r.power,hk.eventually r.price,hk.eventually r.obs,hk.eventually r.near⟩

theorem Trial.row (r : Trial N L h W z f α fit) (hp : Tendsto (fun i => z i/L i) atTop (𝓝 1)) :
    Row N L h W z f α fit := ⟨r.reg,r.power,hp,r.obs,r.near⟩

theorem Trial.ratio_nn (r : Trial N L h W z f α fit) : ∀ᶠ i in atTop, 0 ≤ z i/L i :=
  (r.price.and (r.reg.level.eventually (eventually_ge_atTop 0))).mono fun _ h =>
    div_nonneg h.1 h.2


variable (hf : H1Density f) (P : Conditions f D S b U) (hs : S.Nonempty) (hg : 0 ≤ γ)

include hf P hs hg

theorem separate {w : ℕ → ℝ} {E : Fit}
    (r : Trial id (Fast.gap w) (fun n => (countScale (Fast.gap w) n)⁻¹) w z f α E)
    (hp : Tendsto (fun n => z n/Fast.gap w n) atTop atTop ∨
      ∃ q ≠ (1:ℝ), Tendsto (fun n => z n/Fast.gap w n) atTop (𝓝 q)) :
    ∃ c > LocateLong.target f γ S/2, ∀ᶠ n in atTop,
      c < full γ f (E n) (countScale (Fast.gap w) n)⁻¹ := by
  obtain ⟨m⟩ := AttainedModel.build hf P hs r.power
  obtain ⟨_,H⟩ := model hf P
  have hw := AttainedCanonical.dense r.reg
  have ha := LocatePrice.positive P hs γ
  rw [← AttainedModel.allocation_eq hf P hg] at ha
  have he : PriceRows (ext f) α w (fun n => z n/Fast.gap w n) E := by
    filter_upwards [r.near,hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn hl
    rw [div_mul_cancel₀ _ hl.ne',hf.law_ext]
    exact hn
  have hv : ∀ᶠ n in atTop, 0 < γ ∨ 0 < mix γ n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rcases hg.eq_or_lt with h|h
    · right
      rw [mix,ite_eq_left h.symm]
      positivity
    exact Or.inl h
  have := hf.prob
  obtain ⟨_,_,_,hb⟩ := MarkedCrude.polynomial r.reg H.dens H.positive hg
  have hi : ∀ᶠ n in atTop, Integrable
      (fun X => powerLoss γ (mix γ n) (ext f) X (E n X)) (iidLaw (densLaw (ext f)) n) := by
    rw [hf.law_ext]
    filter_upwards [hb,r.obs,r.near,eventually_ge_atTop 2] with n hn ho hd h₂
    have hD := hd.mono fun _ hx => hx.valid
    refine (MarkedCrude.integrable H.dens.cont hg MeasurableSet.univ ho hD
      (fun X B => hn X B 1 univ)).congr ?_
    filter_upwards [hD] with X hx
    exact (AttainedMean.bounds H hg h₂ hx X 1).2.2.symm
  have ht := AttainedSeparation.separated m hw hg ha he (AttainedMean.light hw γ)
    hv hi r.ratio_nn hp
  simpa only [full,inv_inv,data,hf.law_ext,AttainedModel.allocation_eq hf P hg] using ht


theorem strict_gap (r : Trial N L h W z f α fit) (hN : StrictMono N)
    (hp : Tendsto (fun i => z i/L i) atTop atTop ∨
      ∃ q ≠ (1:ℝ), Tendsto (fun i => z i/L i) atTop (𝓝 q)) :
    ∃ c > LocateLong.target f γ S/2, ∀ᶠ i in atTop, c < full γ f (fit i) (h i) := by
  obtain ⟨l,hl,hd⟩ : ∃ l, Tendsto (fun i => z i/L i) atTop l ∧
      (l = atTop ∨ ∃ q ≠ (1:ℝ), l = 𝓝 q) := by
    rcases hp with ha|⟨q,hq,ha⟩
    · exact ⟨_,ha,Or.inl rfl⟩
    exact ⟨_,ha,Or.inr ⟨q,hq,rfl⟩⟩
  obtain ⟨w,v,E,reg,hv,hnn,obs,near,he⟩ :=
    AttainedExtension.complete r.reg hN r.power r.obs r.near hl hl r.ratio_nn
  have rw' : Trial id (Fast.gap w) (fun n => (countScale (Fast.gap w) n)⁻¹) w v f α E :=
    ⟨reg,r.power,hnn r.price,obs,near⟩
  obtain ⟨c,hc,hc'⟩ := separate hf P hs hg rw' (by
    rcases hd with rfl|⟨q,hq,rfl⟩
    · exact Or.inl hv
    exact Or.inr ⟨q,hq,hv⟩)
  refine ⟨c,hc,?_⟩
  filter_upwards [he,hN.tendsto_atTop.eventually hc'] with i hi hi'
  rwa [hi.2.1,hi.2.2] at hi'

end OracleCount.Penalised.Extreme.Fast.AttainedTrial
