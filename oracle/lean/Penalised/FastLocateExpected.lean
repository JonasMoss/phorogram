module
public import Penalised.FastLocateTangent
import Mathlib.Tactic

/-! Integrate the projection inequality with the error controlled by the expected count. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateExpected
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks LocateProfile
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

variable {γ : ℝ} {D S : Bins}

variable (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hg : 0 ≤ γ)
include r hf P hg

theorem integrable :
    ∀ᶠ i in atTop, ∀ d, Integrable (fun X => powerLoss γ (mix γ (N i)) (ext f) X
      (longs (fit i X) d)) (data f (N i)) := by
  obtain ⟨_,H⟩ := model hf P
  obtain ⟨_,_,_,hb⟩ := MarkedCrude.polynomial r.reg H.dens H.positive hg
  have := hf.prob
  filter_upwards [hb,r.obs,r.valid] with i hi ho hd d
  have h₁ (t : ℝ) := MarkedCrude.integrable H.dens.cont hg MeasurableSet.univ ho hd
    (fun X E => hi X E t univ)
  refine ((h₁ 1).sub (h₁ d)).congr ?_
  filter_upwards [hd] with X hx
  have he : bins (fit i X) 1 univ = fit i X := by
    ext e
    rw [MarkedBase.mem_bins]
    refine ⟨And.left,fun he => ?_⟩
    obtain ⟨hl,_,hr⟩ := hx.1.proper e he
    exact ⟨he,by linarith,trivial⟩
  have hfull : loss γ (ext f) X (fit i X) 1 univ =
      powerLoss γ (mix γ (N i)) (ext f) X (fit i X) := by rw [loss,he]; rfl
  rw [Pi.sub_apply,hfull,MarkedSplit.pointwise _ _ _ _ d,add_sub_cancel_left]

theorem estimate {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) {Z : Finset ℝ}
    (hZ : Bias.Pieces (ext f) (LocateProfile.slope f) γ v Z) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (LocateLong.target f γ S)) ∧
      ∀ᶠ i in atTop, 3/2*v^2*LocateLong.target f γ S ≤
        MarkedSplit.long γ f (fit i) (h i) (L i) + u i := by
  obtain ⟨_,H⟩ := model hf P
  obtain ⟨A,B,hb,hineq⟩ := LocateTangent.pathwise hf P hg hv hv' hZ
  obtain ⟨C,_,hc⟩ := LocateBudget.bounded (r.extend hf) H
  have hd (n) : data (ext f) n = data f n := by rw [data,data,hf.law_ext]
  simp only [LocateBudget.size,hd] at hc
  let vγ := value (ext f) γ
  let u := fun i => LocateRaw.mass false f (fit i) (h i) (L i) vγ + A*h i + B/L i*C
  refine ⟨u,?_,?_⟩
  · simpa only [mul_zero,zero_mul,add_zero] using
      ((LocateLong.limit r hf P hg).add (r.reg.h_zero.const_mul A)).add
        (((tendsto_const_nhds (x := B)).div_atTop r.reg.level).mul_const C)
  have := hf.prob
  filter_upwards [hc,integrable r hf P hg,r.obs,r.valid,r.reg.pos_w,r.reg.pos,r.reg.cube,
    r.reg.level.eventually (eventually_ge_atTop 1),r.reg.size.eventually (eventually_ge_atTop 2)]
    with i hcount hint ho hv hw hh hcube hl hn
  let d := h i/L i^6
  let F := fun X => powerLoss γ (mix γ (N i)) (ext f) X (longs (fit i X) d)
  let G := fun X => RawWeight.total false d vγ (fit i X)
  let K := fun X => number (fit i X) 0 1
  let μ := data f (N i)
  have hF : Integrable (fun X => (h i)⁻¹^2 * F X) μ := (hint d).const_mul _
  have hG : Integrable (fun X => h i * G X) μ :=
    ((LocateLong.weight H hg).int ho hv hw false d).const_mul _
  have hK : Integrable (fun X => B/L i * (h i*K X)) μ :=
    ((LocateCount.integrable ho hv hw 0 1).const_mul _).const_mul _
  have hA : Integrable (fun _ => A*h i) μ := integrable_const _
  have hi := integral_mono_ae (integrable_const (3/2*v^2*LocateLong.target f γ S))
    (((hF.add hG).add hA).add hK)
    (hv.mono fun X hx => hineq hn hh hl hcube hx.1 X)
  rw [integral_add' ((hF.add hG).add hA) hK,integral_add' (hF.add hG) hA,integral_add' hF hG,
    integral_const,integral_const,probReal_univ,one_smul,one_smul,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at hi
  have hp := zero_lt_one.trans_le hl
  have hle := mul_le_mul_of_nonneg_left hcount (show 0 ≤ B/L i by positivity)
  unfold u LocateRaw.mass RawTransfer.mean MarkedSplit.long
  dsimp only [F,G,K,d,μ] at hi
  dsimp only [vγ]
  linarith only [hi,hle]

end OracleCount.Penalised.Extreme.Fast.LocateExpected
