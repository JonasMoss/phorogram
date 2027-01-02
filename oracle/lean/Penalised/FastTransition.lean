module
public import Penalised.FastAssembly
import Mathlib.Tactic

/-! The upper transition for actual near maximizers, on the iid row laws. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Asymptotics

abbrev Fit := ∀ n : ℕ, (Fin n → ℝ) → Bins

def FittedRows (f : ℝ → ℝ) (γ : ℝ) (w b : ℕ → ℝ) (D : Fit) :=
  ∀ᶠ n in atTop, ∀ᵐ X ∂iidLaw (densLaw f) n,
    NearMax (w n) 1 (criterion γ ((1+b n)*gap w n) X) (D n X)

structure Margin (w b : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < b n
  zero : Tendsto b atTop (𝓝 0)
  dominates : Bias.draftRate w =o[atTop] b

variable {f g : ℝ → ℝ} {γ M : ℝ} {w b : ℕ → ℝ} {D : Fit}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "err" => Bias.draftRate w
local notation "μ" => iidLaw (densLaw f)

def target (M : ℝ) := Price.root (M^3/12) 1

theorem target_eq (hm : 0 < M) : target M = (6:ℝ)^(-(1/3:ℝ))*M := by
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  dsimp only
  rw [target,Price.root_cube (by positivity : 0 < M^3/12) one_pos,mul_pow,
    ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]
  norm_num
  ring

theorem Model.transition (h : Model f g γ M) (hw : Dense w) (hb : Margin w b)
    (hD : FittedRows f γ w b D) :
    ConvergesProb μ (fun n X => Bias.priceCount f γ (Λ n) (scale n) (D n X)) (target M) ∧
    ConvergesProb μ (fun n X => shortCount f γ (Λ n) (scale n) (D n X)) 0 ∧
    ConvergesProb μ (fun n X => Bias.scaledBias f γ (scale n) (D n X)) (target M/2) ∧
    ConvergesProb μ (fun n X => fluctuation γ f X (scale n) (Λ n) (D n X)) 0 ∧
    ConvergesProb μ (fun n X => tally γ f (scale n) (D n X)) (target M) := by
  have := h.dens.prob
  obtain ⟨C,B,G,_,_,_,hcert⟩ := h.certification hw
  have hprob : ∀ᶠ z in probFilter μ,
      Selected M γ f (w z.1) (Λ z.1) (scale z.1) (C*err z.1) z.2 := by
    change Tendsto (fun n => (μ n).real
      {X | ¬ Selected M γ f (w n) (Λ n) (scale n) (C*err n) X}) atTop (𝓝 0)
    have h1 := (tendsto_const_nhds (x := B)).div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 := (tendsto_const_nhds (x := G)).div_atTop hw.gap_top
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hcert ?_
    simpa only [zero_add,Function.comp_apply] using h1.add h2
  let p := fun n => 1 + b n
  have hp : Tendsto p atTop (𝓝 1) := by simpa using hb.zero.const_add 1
  have hs : ∀ᶠ n in atTop, 1 < p n ∧ p n ≤ 2 := by
    filter_upwards [hb.pos,hp.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
      with n hn ht
    exact ⟨by unfold p; linarith,ht.le⟩
  have ht := probFilter_fst μ
  have hfit : ∀ᶠ z in probFilter μ, Certified M (p z.1) (C*err z.1)
      f γ (Λ z.1) (scale z.1) z.2 (D z.1 z.2) := by
    filter_upwards [hprob,ht.eventually hs,probFilter_ae μ hD] with z hsel hz hnear
    exact (hsel _ ⟨hz.1.le,hz.2⟩ _ hnear).2
  have he : ConvergesProb μ (fun n _ => C*err n) 0 := by
    rw [convergesProb_iff]
    simpa only [mul_zero,Function.comp_def] using (hw.draft_zero.const_mul C).comp ht
  have hratio : Tendsto (fun n => C*err n / |p n-1|) atTop (𝓝 0) := by
    have hlim := hb.dominates.tendsto_div_nhds_zero.const_mul C
    rw [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [hb.pos] with n hn
    simp [p,abs_of_pos hn,mul_div_assoc]
  have hm : ConvergesProb μ (fun n _ => C*err n/|p n-1|) 0 :=
    (convergesProb_iff μ _ _).mpr (hratio.comp ht)
  have hm' := h.positive
  have hres := Price.transition_prob μ (A := M^3/12) (c := 0)
    (u := fun n X => Bias.priceCount f γ (Λ n) (scale n) (D n X))
    (y := fun n X => shortCount f γ (Λ n) (scale n) (D n X))
    (B := fun n X => Bias.scaledBias f γ (scale n) (D n X))
    (N := fun n X => fluctuation γ f X (scale n) (Λ n) (D n X))
    (by positivity) hp he hm (hs.mono fun _ hx => Or.inl ⟨hx.1,rfl⟩) hfit
  simp only [zero_mul,add_zero,one_mul] at hres
  refine ⟨hres.1,hres.2.1,hres.2.2.1,hres.2.2.2.1,?_⟩
  have eq : (fun n X => tally γ f (scale n) (D n X)) =
      (fun n X => Bias.priceCount f γ (Λ n) (scale n) (D n X) + shortCount f γ (Λ n) (scale n) (D n X)) :=
    funext fun n => funext fun X => tally_eq _ _ _ _ _
  rw [eq]
  exact hres.2.2.2.2.1

end OracleCount.Penalised.Extreme.Fast
