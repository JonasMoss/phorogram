module
public import Penalised.FastAttainedExtension
import Mathlib.Tactic

/-! Long-bin and total expected losses on every sample-size sequence. At price ratio one, attainment is equivalent to escaping the transition window on its upper side. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedRisk
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability MarkedSplit
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}


theorem long_limit (r : Row N L h W z f α fit) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (hg : 0 ≤ γ) :
    Tendsto (fun i => MarkedSplit.long γ f (fit i) (h i) (L i)) atTop
      (𝓝 (LocateLong.target f γ S/2)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,hms,hn⟩ := strictMono_subseq_of_tendsto_atTop (r.reg.size.comp hns)
  let k := ns ∘ ms
  have hk := hns.comp hms.tendsto_atTop
  have rs : Row (N ∘ k) (L ∘ k) (h ∘ k) (W ∘ k) (z ∘ k) f α (fun i => fit (k i)) :=
    ⟨LocateGap.reindex r.reg hk,r.power,r.price.comp hk,hk.eventually r.obs,hk.eventually r.near⟩
  exact ⟨ms,AttainedExtension.strict rs hf P hs hg hn⟩

theorem iff_offset (r : Row N L h W z f α fit) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (hg : 0 ≤ γ) :
    Tendsto (fun i => full γ f (fit i) (h i)) atTop (𝓝 (LocateLong.target f γ S/2)) ↔
      Tendsto (LocateProbe.offset z L) atTop atTop := by
  rw [← LocatePower.iff_offset r hf P hg hs]
  have hl := long_limit r hf P hs hg
  have he := MarkedSplit.split r.reg hf P hg r.obs r.valid
  constructor
  · intro ht
    have hz := ht.sub hl
    rw [sub_self] at hz
    exact hz.congr' (he.mono fun _ h => by rw [h,add_sub_cancel_right])
  intro hz
  have ht := hz.add hl
  rw [zero_add] at ht
  exact ht.congr' (he.mono fun _ h => h.symm)

theorem price_ratio (hl : Tendsto L atTop atTop) (t : ℝ) :
    Tendsto (fun i => EndpointPrice.price (L i) t/L i) atTop (𝓝 1) := by
  have hs : Tendsto (fun i => log (L i)/L i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have ht := ((hs.const_mul (11/3:ℝ)).const_add 1).add
    ((tendsto_const_nhds (x := t)).div_atTop hl)
  rw [mul_zero,add_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
  rw [EndpointPrice.price,add_div,add_div,div_self hi.ne',mul_div_assoc]

/-- Every fixed additive correction at the proposed logarithmic price attains the
optimal first-order risk. This leaves the second-order comparison open. -/
theorem fixed (reg : Regime atTop N L h W) (hf : H1Density f) (P : Conditions f D S b U)
    (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) (t : ℝ)
    (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
    (near : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (EndpointPrice.price (L i) t) X) (fit i X)) :
    Tendsto (fun i => full γ f (fit i) (h i)) atTop (𝓝 (LocateLong.target f γ S/2)) := by
  have r : Row N L h W (fun i => EndpointPrice.price (L i) t) f α fit :=
    ⟨reg,ha,price_ratio reg.level t,obs,near⟩
  apply (iff_offset r hf P hs hg).mpr
  refine tendsto_atTop_mono' atTop ?_ (tendsto_log_atTop.comp reg.level)
  filter_upwards [(tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop (-t))]
    with i hi
  unfold LocateProbe.offset EndpointPrice.price LossProbe.center
  simp only [Function.comp_apply] at *
  linarith

end OracleCount.Penalised.Extreme.Fast.AttainedRisk
