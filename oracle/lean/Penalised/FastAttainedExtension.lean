module
public import Penalised.FastAttainedPadding
public import Penalised.FastEstimator
public import Penalised.FastLocatePrice
import Mathlib.Tactic

/-! Complete any strictly increasing sample-size sequence to a sequence of iid histogram fits. The added rows use an arbitrary fallback price ratio with the requested limit. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedExtension
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability AttainedPadding
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}


theorem complete (reg : Regime atTop N L h W) (hN : StrictMono N)
    (ha : 0 ≤ α) (obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i)))
    (near : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
      NearMax (W i) 1 (criterion α (z i) X) (fit i X))
    {l : Filter ℝ} (hz : Tendsto (fun i => z i/L i) atTop l)
    {u : ℕ → ℝ} (hu : Tendsto u atTop l) (hu' : ∀ᶠ n in atTop, 0 ≤ u n) :
    ∃ (w v : ℕ → ℝ) (E : Fit),
      Regime atTop id (Fast.gap w) (fun n => (countScale (Fast.gap w) n)⁻¹) w ∧
      Tendsto (fun n => v n/Fast.gap w n) atTop l ∧
      ((∀ᶠ i in atTop, 0 ≤ z i) → ∀ᶠ n in atTop, 0 ≤ v n) ∧
      (∀ᶠ n in atTop, EventMeas.Observable (E n) (data f n)) ∧
      (∀ᶠ n in atTop, ∀ᵐ X ∂data f n, NearMax (w n) 1 (criterion α (v n) X) (E n X)) ∧
      ∀ᶠ i in atTop, Fast.gap w (N i) = L i ∧
        (countScale (Fast.gap w) (N i))⁻¹ = h i ∧ E (N i) = fit i := by
  obtain ⟨w,hw,hr⟩ := padded reg hN
  let v := Function.extend N z (fun n => u n*Fast.gap w n)
  let embed (i m : ℕ) : (Fin m → ℝ) → Bins :=
    if e : N i = m then e ▸ fit i else fun _ => ∅
  let E : Fit := fun n => Function.extend N embed (fun _ => powerEstimator α w v) n n
  have vi (i) : v (N i) = z i := hN.injective.extend_apply _ _ i
  have vo (n) (hn : n ∉ range N) : v n = u n*Fast.gap w n := Function.extend_apply' _ _ _ hn
  have ei (i) : E (N i) = fit i := by simp [E,hN.injective.extend_apply,embed]
  have eo (n) (hn : n ∉ range N) : E n = powerEstimator α w v n := by
    unfold E
    rw [Function.extend_apply' _ _ _ hn]
  have hs := scale_eq reg hw
  have hL := hr.level.eventually (eventually_gt_atTop 0)
  have both : ∀ᶠ n in atTop, EventMeas.Observable (E n) (data f n) ∧
      ∀ᵐ X ∂data f n, NearMax (w n) 1 (criterion α (v n) X) (E n X) := by
    refine merge hN ?_ ?_
    · filter_upwards [obs,near] with i ho he
      rw [ei,hw,vi]
      exact ⟨ho,he⟩
    filter_upwards [(AttainedCanonical.dense hr).scales.identity,hu',hL] with n hn hp hl
    intro ho
    obtain ⟨hc,he⟩ := powerEstimator_spec (price := v) ha hn.1 hn.2.1
      (show 0 ≤ v n by rw [vo n ho]; exact mul_nonneg hp hl.le)
    rw [eo n ho]
    exact ⟨EventMeas.of_coded hc _,Eventually.of_forall he⟩
  refine ⟨w,v,E,hr,?_,?_,both.mono fun _ a => a.1,both.mono fun _ a => a.2,
    hs.mono fun i he => ⟨he.1,he.2,ei i⟩⟩
  case refine_2 =>
    intro hn
    refine merge hN ?_ ?_
    · simpa only [vi] using hn
    filter_upwards [hL,hu'] with n hl hu
    intro ho
    rw [vo n ho]
    exact mul_nonneg hu hl.le
  refine tendsto_def.2 fun s h => merge hN (P := fun n => v n/Fast.gap w n ∈ s) ?_ ?_
  · filter_upwards [hs,hz.eventually h] with i he hi
    rw [vi,he.1]
    exact hi
  filter_upwards [hL,hu.eventually h] with n hl hn
  intro ho
  rw [vo n ho,mul_div_cancel_right₀ _ hl.ne']
  exact hn


theorem strict (r : Row N L h W z f α fit) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (hg : 0 ≤ γ) (hN : StrictMono N) :
    Tendsto (fun i => MarkedSplit.long γ f (fit i) (h i) (L i)) atTop
      (𝓝 (LocateLong.target f γ S/2)) := by
  obtain ⟨w,v,E,reg,hv,_,obs,near,he⟩ := complete r.reg hN r.power r.obs r.near r.price
    tendsto_const_nhds (Eventually.of_forall fun _ => zero_le_one)
  have rw' : Row id (Fast.gap w) (fun n => (countScale (Fast.gap w) n)⁻¹) w v f α E :=
    ⟨reg,r.power,hv,obs,near⟩
  refine ((AttainedCanonical.long_limit rw' hf P hs hg).comp hN.tendsto_atTop).congr' ?_
  filter_upwards [he] with i hi
  simp only [Function.comp_apply,hi.1,hi.2.1,hi.2.2]

end OracleCount.Penalised.Extreme.Fast.AttainedExtension
