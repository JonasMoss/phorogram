module
public import Penalised.FastAttainedInfimum
import Mathlib.Tactic

/-! The 11/3 threshold for the short-bin loss itself. Its scaled limit identifies every finite price correction without a long-bin response hypothesis. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedShort
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit AttainedTrial AttainedRisk AttainedGlobal MarkedResponse CurveAudit AttainedPrice AttainedFamily ScanBlocks
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}


theorem rare_zero {x : ℕ → ℝ} :
    Tendsto (fun i => rare (x i)) atTop (𝓝 0) ↔ Tendsto x atTop atTop := by
  refine ⟨fun ht => tendsto_atTop.2 fun y => ?_,rare_limit⟩
  filter_upwards [ht.eventually (gt_mem_nhds (exp_pos (-y/2)))] with i hi
  rw [rare,exp_lt_exp] at hi
  linarith

theorem rare_finite {x : ℕ → ℝ} {a : ℝ} :
    Tendsto (fun i => rare (x i)) atTop (𝓝 (rare a)) ↔ Tendsto x atTop (𝓝 a) := by
  constructor
  · intro ht
    have h' := (ht.log (exp_pos _).ne').const_mul (-2)
    simp only [rare,log_exp,show ∀ x : ℝ, -2*(-x/2) = x from fun x => by ring] at h'
    exact h'
  intro ht
  exact (Real.continuous_exp.tendsto _).comp (ht.neg.div_const 2)

private theorem compare {X Y : ℕ → ℝ} {A a : ℝ} (ha : 0 < A)
    (hy : ∀ i, 0 < Y i)
    (he : Tendsto (fun i => (X i-Y i*A)/(1+Y i)) atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 (a*A)) ↔ Tendsto Y atTop (𝓝 a) := by
  let e := fun i => (X i-Y i*A)/(1+Y i)
  have eq (i) : X i = e i + Y i*(A+e i) := by
    have hh := hy i
    unfold e
    field_simp
    ring
  constructor
  · intro ht
    have h := (ht.sub he).div (he.const_add A) (by positivity)
    rw [sub_zero,add_zero,mul_div_cancel_right₀ _ ha.ne'] at h
    refine h.congr' ?_
    filter_upwards [(he.const_add A).eventually (lt_mem_nhds
      (show 0 < A+(0:ℝ) by positivity))] with i hi
    change (X i-e i)/(A+e i) = _
    rw [eq,add_sub_cancel_left,mul_div_cancel_right₀ _ hi.ne']
  intro ht
  have h := he.add (ht.mul (he.const_add A))
  rw [add_zero,zero_add] at h
  exact h.congr fun i => (eq i).symm

def scaled (γ : ℝ) (f : ℝ → ℝ) (h L : ℕ → ℝ)
    (fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins) (i : ℕ) :=
  L i * MarkedRisk.risk γ f (fit i) (h i) (L i)

variable (r : Row N L h W z f α fit) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (hg : 0 ≤ γ)
include r hf P hs hg

theorem finite (a : ℝ) :
    Tendsto (scaled γ f h L fit) atTop (𝓝 (a*MarkedRisk.amplitude γ f S)) ↔
      Tendsto (fun i => rare (LocatePrice.correction z L i)) atTop (𝓝 a) := by
  let t := LocatePrice.correction z L
  have eq (i) : EndpointPrice.price (L i) (t i) = z i := by
    unfold t LocatePrice.correction EndpointPrice.price
    ring
  have ho (i) : EndpointPrice.offset (L i) (t i) = LocateProbe.offset z L i := by
    unfold t LocatePrice.correction EndpointPrice.price EndpointPrice.offset
      LocateProbe.offset LossProbe.center
    ring
  have equiv (hx : Tendsto (fun i => EndpointPrice.offset (L i) (t i)) atTop atTop) :=
    compare (a := a) (MarkedRisk.positive hf P hs γ) (Y := fun i => rare (t i))
      (fun _ => exp_pos _) (MarkedRisk.price r.reg hf P hg r.power r.obs hx
        (LocatePrice.ratio r) (by simpa only [eq] using r.near))
  constructor
  · intro ht
    have h₀ := ht.div_atTop r.reg.level
    have hx : Tendsto (fun i => MarkedRisk.risk γ f (fit i) (h i) (L i)) atTop (𝓝 0) := by
      refine h₀.congr' ?_
      filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
      rw [scaled,mul_div_cancel_left₀ _ hi.ne']
    have hb := (LocatePower.iff_offset r hf P hg hs).mp hx
    exact (equiv (hb.congr fun i => (ho i).symm)).mp ht
  intro ht
  apply (equiv ?_).mpr ht
  apply rare_zero.mp
  refine (ht.div_atTop r.reg.level).congr' ?_
  filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
  exact (EndpointPrice.rare_eq hi (t i)).symm


theorem negligible :
    Tendsto (scaled γ f h L fit) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction z L) atTop atTop := by
  simpa only [zero_mul,rare_zero] using finite r hf P hs hg 0

theorem profile (s : ℝ) :
    Tendsto (scaled γ f h L fit) atTop (𝓝 (MarkedRisk.amplitude γ f S*exp (-s/2))) ↔
      Tendsto (LocatePrice.correction z L) atTop (𝓝 s) := by
  rw [mul_comm]
  exact (finite r hf P hs hg (rare s)).trans rare_finite

/-- The conjectured optimal price is exactly the one balancing scaled short loss
with twice the predicted long-risk slope. This equivalence is unconditional. -/
theorem balance :
    Tendsto (scaled γ f h L fit) atTop (𝓝 (2*(LocateLong.target f γ S/3))) ↔
      Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) := by
  have hx := profile r hf P hs hg (star γ f S)
  unfold AttainedPrice.star at hx
  rw [offset_balance (MarkedRisk.positive hf P hs γ)
    (div_pos (LocatePrice.positive P hs γ) (by norm_num))] at hx
  exact hx


omit r hf P hs hg in
private theorem diverge {X Y : ℕ → ℝ}
    (hx : ∀ᶠ i in atTop, 0 ≤ X i)
    (he : ∀ k : ℕ → ℕ, StrictMono k → ∀ a, Tendsto (X ∘ k) atTop (𝓝 a) →
      ∃ b, Tendsto (Y ∘ k) atTop (𝓝 b)) (hy : Tendsto Y atTop atTop) :
    Tendsto X atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  by_contra h
  have hfreq : ∃ᶠ i in atTop, X i ∈ Icc 0 b :=
    ((not_eventually.mp h).and_eventually hx).mono fun _ hi => ⟨hi.2,(lt_of_not_ge hi.1).le⟩
  obtain ⟨a,_,k,hk,ha⟩ := isCompact_Icc.tendsto_subseq' hfreq
  obtain ⟨c,hc⟩ := he k hk a ha
  obtain ⟨i,hi,hi'⟩ := ((hc.eventually (gt_mem_nhds (lt_add_one c))).and
    ((hy.comp hk.tendsto_atTop).eventually (eventually_ge_atTop (c+1)))).exists
  exact hi.not_ge hi'

theorem divergent :
    Tendsto (scaled γ f h L fit) atTop atTop ↔
      Tendsto (LocatePrice.correction z L) atTop atBot := by
  let Y := fun i => rare (LocatePrice.correction z L i)
  let X := scaled γ f h L fit
  let A := MarkedRisk.amplitude γ f S
  have hA : 0 < A := MarkedRisk.positive hf P hs γ
  have he (k : ℕ → ℕ) (hk : StrictMono k) (a : ℝ) :
      Tendsto (X ∘ k) atTop (𝓝 (a*A)) ↔ Tendsto (Y ∘ k) atTop (𝓝 a) := by
    have ht := hk.tendsto_atTop
    have rs : Row (N ∘ k) (L ∘ k) (h ∘ k) (W ∘ k) (z ∘ k) f α (fun i => fit (k i)) :=
      ⟨LocateGap.reindex r.reg ht,r.power,r.price.comp ht,ht.eventually r.obs,ht.eventually r.near⟩
    exact finite rs hf P hs hg a
  constructor
  · intro hx
    have hy : Tendsto Y atTop atTop := diverge
      (Eventually.of_forall fun i => (exp_pos _).le)
      (fun k hk a ha => ⟨_,(he k hk a).mpr ha⟩) hx
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hy.eventually (eventually_ge_atTop (exp (-b/2)))] with i hi
    unfold Y at hi
    rw [rare,exp_le_exp] at hi
    linarith
  intro ht
  have hy : Tendsto Y atTop atTop := by
    have hh := tendsto_neg_atBot_atTop.comp (ht.atBot_div_const (by norm_num : (0:ℝ)<2))
    simpa only [Function.comp_def,Y,rare,neg_div] using tendsto_exp_atTop.comp hh
  apply diverge (Y := Y) _ _ hy
  · filter_upwards [r.reg.level.eventually (eventually_ge_atTop 0),LocateFloor.short_nonneg r hf P hg]
      with i hl hr
    exact mul_nonneg hl hr
  intro k hk a ha
  exact ⟨a/A,(he k hk (a/A)).mp (by rwa [div_mul_cancel₀ _ hA.ne'])⟩

end OracleCount.Penalised.Extreme.Fast.AttainedShort
