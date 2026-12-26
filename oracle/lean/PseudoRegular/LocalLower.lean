module

public import PseudoRegular.LocalPatch
public import PseudoRegular.LocalSum
public import PseudoRegular.LocalAverage
public import PseudoRegular.LocalConcentrate
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk AlmostSure

open Budget

private theorem local_arithmetic {G ζ ε T V W L p D : ℝ} (ht : 0 < T) (he : 0 < ε)
    (hp : 0 ≤ p) (hm : G - ζ ≤ W / T) (hc : |V - W| ≤ ζ * T)
    (hb : V ≤ (1+3*ε) * L + p + D) :
    G - 2*ζ ≤ (1+3*ε) * (L/T+p/T) + D/T := by
  rw [le_div_iff₀ ht] at hm
  rw [← add_div,← mul_div_assoc,← add_div,le_div_iff₀ ht]
  linarith [(abs_le.mp hc).1,mul_nonneg he.le hp]

/-- Uniform comparison for a price perturbation on a half-open interval.
The two grids may have different resolutions. -/
theorem local_lower {f : ℝ → ℝ} (h : H1Density f) (u v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    LocalLower f u v t := by
  intro s hs ε he
  have := h.prob
  let G := runG f t + (localG f u v s - localG f u v t)
  let ζ := ε/27
  have hz : 0 < ζ := by unfold ζ; positivity
  let e := min (1/3) (ζ/(3*(|G|+1)))
  have hε : 0 < e := by unfold e; positivity
  have hc : 3*e*|G| ≤ ζ := by
    have h1 : e ≤ ζ/(3*(|G|+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  let σ := placePrice u v s t
  let θ := localPrice u v s t
  have hP := placePrice_fn hs.le ht u v
  have hD : Dens (ext f) (runSlope f) := h.dens
  obtain ⟨M,_,hM⟩ := mixed_errors hs.le ht hD (run_errors hD (local_good ht hD))
    (run_errors hD (local_good hs.le hD)) σ hP.nonneg θ (localPrice_mem u v s t)
    (fun _ _ _ _ h1 h2 => lowPrice_le hP ⟨h1,h2.le⟩)
  obtain ⟨δ,hd,hδ⟩ := hM hz
  obtain ⟨T,η,hT,hd',hη,hη1,hlim⟩ :=
    local_parameters (runSlope f) M (add_nonneg hs.le ht) hd hε hz
  have ht0 : 0 < T := by omega
  obtain ⟨k,hk,hcomp⟩ := hδ T e η hT hd' hε (min_le_left _ _) hη hη1
  simp only [h.law_ext,histLoss_ext] at hcomp
  have hav := local_average hD u v hs.le ht ht0 k hk hz
  rw [start_integral h hs.le ht] at hav
  simp only [h.law_ext] at hav
  let p := fun n J => θ (blocks T n) J
  have hp (n J) : 0 ≤ p n J := lowPrice_nonneg hP _ _
  have hk' (n J) : 0 < T*k (p n J) ∧ T*k (p n J) ≤ T*max (k s) (k t) := by
    refine ⟨Nat.mul_pos ht0 (hk _),Nat.mul_le_mul_left _ ?_⟩
    rcases localPrice_mem u v s t (blocks T n) J with h1|h1
    · exact (congrArg k h1).trans_le (le_max_left _ _)
    · exact (congrArg k h1).trans_le (le_max_right _ _)
  obtain ⟨C,hsure⟩ := mixed_sure h ht0 p (fun n J => T*k (p n J)) hp hk' hz
  have hzero : Tendsto (fun n : ℕ => C/(n:ℝ)^2 * |G|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)).mul_const |G|
  filter_upwards [hlim,hcomp,hav,hsure,hzero.eventually_le_const hz,eventually_gt_atTop 0]
    with n hlim' hcomp' hav' hsure' hzero' hn
  obtain ⟨E,hE,hpr,hevent⟩ := hsure'
  obtain ⟨D,hi,hpos,hmean,hbound⟩ := hcomp'
  have hTn := scale_pos hn
  let V (X : Fin n → ℝ) (B : {b : Bins // FreePartition b}) :=
    (n * histLoss f X B.val)/scale n + (∑ a ∈ runStarts B.val, σ a.1)/scale n
  have hsum (b : Bins) : 0 ≤ ∑ a ∈ runStarts b, σ a.1 :=
    Finset.sum_nonneg fun _ _ => hP.nonneg _
  have hv (X b) : 0 ≤ V X b := add_nonneg
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (histLoss_nonneg _ _ _)) hTn.le)
    (div_nonneg (hsum _) hTn.le)
  have hm : (∫ X, D X / scale n ∂sampleLaw f n) ≤ 23*ζ := by
    rw [integral_div]
    exact (div_le_div_of_nonneg_right hmean hTn.le).trans hlim'
  have hh : ∀ᵐ X ∂sampleLaw f n, X ∈ E → ∀ b, G - 2*ζ ≤ (1+3*e)*V X b + D X/scale n := by
    filter_upwards [hbound] with X hx hx' b
    exact local_arithmetic hTn hε (hsum _) hav' (hevent X hx') (hx _ b.property)
  obtain ⟨R,hR,hr,hm',hb⟩ := local_patch hv (hi.div_const _) (fun X => div_nonneg (hpos X) hTn.le)
    hm hε hz hc hE ((mul_le_mul_of_nonneg_right hpr (abs_nonneg _)).trans hzero') hh
  refine ⟨R,hR,hr,hm'.trans (by unfold ζ; linarith),fun X b hB => ?_⟩
  have h1 := hb X ⟨b,hB⟩
  have heq : (n * histLoss f X b)/scale n = (n:ℝ)^(2/3:ℝ)*histLoss f X b := by
    nth_rw 1 [← scale_cube n]
    rw [pow_succ,mul_right_comm,mul_div_cancel_right₀ _ hTn.ne',scale_sq]
  simp only [V,σ,heq,place_total,add_div] at h1
  simp only [mul_div_assoc] at h1
  unfold startsIn runs
  unfold G at h1
  linarith only [h1]

end OracleCount.PseudoRegular
